
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::omega_engine::omega_engine_curator::{Curator, CuratorVerdict};
use crate::omega_engine::omega_engine_fitness::{update_crowding_distances, FitnessVector};
use crate::omega_engine::omega_engine_genealogy::{MorphismOutcome, PromptGenealogy};
use crate::omega_engine::omega_engine_hamiltonian_antibody::HamiltonianAntibodyEngine;
use crate::omega_engine::omega_engine_mcts::MCTSForgeState;
use crate::omega_engine::omega_engine_morphism::PromptMorphism;
use crate::omega_engine::omega_engine_obstruction_map::ObstructionMap;
use crate::omega_engine::omega_engine_physics::PhysicsDomain;
use crate::omega_engine::omega_engine_proof_mcts::{
    L1ValueEstimator, ProofMCTSTree, UniformPolicyEstimator,
};
use crate::omega_engine::proof_state::{ProofState, ReasoningMove};

pub const MAX_POOL_SIZE: usize = 2048;

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ConvergenceState {
    pub edit_distances: Vec<f64>,
    pub sbe_variance_history: Vec<f64>,
    pub converged: bool,
    pub frozen_at_generation: Option<u32>,
    #[serde(default)]
    pub metastability_confirmations: u8,
    #[serde(default)]
    pub pending_convergence: bool,
}

impl ConvergenceState {
    pub fn new() -> Self {
        Self {
            edit_distances: Vec::new(),
            sbe_variance_history: Vec::new(),
            converged: false,
            frozen_at_generation: None,
            metastability_confirmations: 0,
            pending_convergence: false,
        }
    }

    pub fn record_edit_distance(&mut self, distance: f64) {
        self.edit_distances.push(distance);
        self.check_convergence();
    }

    pub fn record_sbe_variance(&mut self, variance: f64) {
        self.sbe_variance_history.push(variance);
        self.check_convergence();
    }

    fn check_convergence(&mut self) {
        if self.converged {
            return;
        }

        let edit_stable = self.edit_distances.len() >= 5 && {
            let last5 = &self.edit_distances[self.edit_distances.len() - 5..];
            last5.iter().all(|&d| d < 0.05)
        };

        let sbe_stable = self.sbe_variance_history.len() >= 5 && {
            let last5 = &self.sbe_variance_history[self.sbe_variance_history.len() - 5..];
            last5.iter().all(|&v| v < 0.01)
        };

        if edit_stable && sbe_stable {
            if self.pending_convergence {
                self.metastability_confirmations += 1;
                if self.metastability_confirmations >= 2 {
                    self.converged = true;
                }
            } else {
                self.pending_convergence = true;
                self.metastability_confirmations = 0;
            }
        } else {
            self.pending_convergence = false;
            self.metastability_confirmations = 0;
        }
    }

    pub fn freeze(&mut self, generation: u32) {
        self.converged = true;
        self.frozen_at_generation = Some(generation);
    }
}

pub struct PromptForge {
    pub morphisms: HashMap<String, PromptMorphism>,
    pub convergence: HashMap<String, ConvergenceState>,
    pub genealogy: PromptGenealogy,
    pub curator: Curator,
    pub consecutive_rejections: HashMap<String, u32>,
    pub consecutive_superpositions: HashMap<String, u32>,
    pub anti_morphisms: HashMap<String, crate::omega_engine::AntiMorphism>,
    pub mcts: MCTSForgeState,
    pub antibody_counter: u32,
    pub last_realization:
        HashMap<String, crate::omega_engine::omega_engine_quip::PromptRealization>,
    pub registry: crate::omega_engine::registry::LambdaRegistry,
    pub proof_mcts: Option<ProofMCTSTree>,
}

impl PromptForge {
    pub fn new(genealogy: PromptGenealogy) -> Self {
        let mut registry = crate::omega_engine::registry::LambdaRegistry::new();

        let kb_root = genealogy.store_path.clone();

        let _ = registry.load_all(&kb_root);

        Self {
            morphisms: HashMap::new(),
            convergence: HashMap::new(),
            genealogy,
            curator: Curator::default(),
            consecutive_rejections: HashMap::new(),
            consecutive_superpositions: HashMap::new(),
            anti_morphisms: HashMap::new(),
            mcts: MCTSForgeState::new(),
            antibody_counter: 0,
            last_realization: HashMap::new(),
            registry,
            proof_mcts: None,
        }
    }

    pub fn add_seed(&mut self, morphism: PromptMorphism) {
        let id = morphism.meta.id.clone();
        self.genealogy.register_seed(&id);
        self.convergence.insert(id.clone(), ConvergenceState::new());
        self.consecutive_rejections.insert(id.clone(), 0);
        self.morphisms.insert(id, morphism);

        self.enforce_pool_cap();
    }

    fn enforce_pool_cap(&mut self) {
        if self.morphisms.len() <= MAX_POOL_SIZE {
            return;
        }

        let mut fitness_data: Vec<(String, FitnessVector)> = self
            .morphisms
            .iter()
            .map(|(id, m)| (id.clone(), m.fitness.clone().unwrap_or_default()))
            .collect();

        let mut fitness_vecs: Vec<FitnessVector> =
            fitness_data.iter().map(|(_, f)| f.clone()).collect();
        update_crowding_distances(&mut fitness_vecs);

        for ((id, _), updated) in fitness_data.iter_mut().zip(fitness_vecs) {
            if let Some(m) = self.morphisms.get_mut(id) {
                if let Some(ref mut f) = m.fitness {
                    f.crowding_distance = updated.crowding_distance;
                }
            }
        }

        let mut ranked: Vec<(String, bool, f64, f64)> = self
            .morphisms
            .iter()
            .map(|(id, m)| {
                let fitness = m.fitness.as_ref();
                let is_alive = fitness.map(|f| f.is_alive()).unwrap_or(true);
                let crowding = fitness.map(|f| f.crowding_distance).unwrap_or(0.0);
                let composite = fitness.map(|f| f.composite_score()).unwrap_or(0.0);
                (id.clone(), is_alive, crowding, composite)
            })
            .collect();

        ranked.sort_by(|a, b| {
            match (a.1, b.1) {
                (true, false) => std::cmp::Ordering::Less,
                (false, true) => std::cmp::Ordering::Greater,
                _ => {
                    let crowd_cmp = if a.2.is_infinite() && b.2.is_infinite() {
                        std::cmp::Ordering::Equal
                    } else if a.2.is_infinite() {
                        std::cmp::Ordering::Less
                    } else if b.2.is_infinite() {
                        std::cmp::Ordering::Greater
                    } else {
                        b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal)
                    };

                    if crowd_cmp != std::cmp::Ordering::Equal {
                        crowd_cmp
                    } else {
                        b.3.partial_cmp(&a.3).unwrap_or(std::cmp::Ordering::Equal)
                    }
                }
            }
        });

        let to_evict: Vec<String> = ranked
            .into_iter()
            .skip(MAX_POOL_SIZE)
            .map(|(id, _, _, _)| id)
            .collect();

        for id in to_evict {
            self.morphisms.remove(&id);
        }
    }

    pub fn select_morphism(&self, domain: &PhysicsDomain) -> Option<&PromptMorphism> {
        self.morphisms
            .values()
            .filter(|m| {
                let domain_match = m.domain == *domain
                    || m.domain == PhysicsDomain::Unknown
                    || *domain == PhysicsDomain::Unknown;

                let immune_system_allows = !self.violates_anti_morphism_constraints(m);

                let not_frozen = self
                    .convergence
                    .get(&m.meta.id)
                    .map(|c| !c.converged)
                    .unwrap_or(true);

                let alive = m.fitness.as_ref().map(|f| f.is_alive()).unwrap_or(true);

                domain_match && immune_system_allows && not_frozen && alive
            })
            .max_by(|a, b| match (a.fitness.as_ref(), b.fitness.as_ref()) {
                (Some(fa), Some(fb)) => fa.pareto_cmp(fb),
                (Some(_), None) => std::cmp::Ordering::Greater,
                (None, Some(_)) => std::cmp::Ordering::Less,
                (None, None) => std::cmp::Ordering::Equal,
            })
    }

    pub fn prepare_quip_measurement(&mut self, morphism_id: &str) {
        if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
            if morphism.quip_state.is_none() {
                if let Some(basis) =
                    crate::omega_engine::omega_engine_quip::fragment_basis_from_morphism(morphism)
                {
                    morphism.quip_state = Some(
                        crate::omega_engine::omega_engine_quip::QuipState::maximally_mixed(basis),
                    );
                }
            }
            if let Some(ref mut qs) = morphism.quip_state {
                qs.distill(1.1);

                let realization = qs.stochastic_fragment_activation();
                self.last_realization
                    .insert(morphism_id.to_string(), realization);
            }
        }
    }

    pub fn render_prompt(&self, morphism_id: &str) -> Option<String> {
        let morphism = self.morphisms.get(morphism_id)?;
        if let Some(realization) = self.last_realization.get(morphism_id) {
            if let Some(ref qs) = morphism.quip_state {
                return Some(realization.render(&qs.basis));
            }
        }
        morphism.canonical_content.clone()
    }

    fn violates_anti_morphism_constraints(&self, morphism: &PromptMorphism) -> bool {
        use crate::omega_engine::omega_engine_sieve::TrapDetector;

        let morphism_trap_profile: Vec<&TrapDetector> = morphism
            .active_antibodies
            .iter()
            .flat_map(|c| c.additional_detectors.iter())
            .collect();

        let recent_outcomes = self.genealogy.get_recent_outcomes(&morphism.meta.id, 5);
        let recent_traps: Vec<TrapDetector> = recent_outcomes
            .iter()
            .flat_map(|o| o.alerts.iter().map(|a| a.detector.clone()))
            .collect();

        for anti_morphism in self.anti_morphisms.values() {
            for target_detector in &anti_morphism.trap_signature {
                let is_fsp_blocked_trap = matches!(
                    target_detector,
                    TrapDetector::FixedNodeApproximation
                        | TrapDetector::ConstrainedPathMonteCarlo
                        | TrapDetector::ClassicalSignAnsatz
                        | TrapDetector::SignSmoothingRegression
                        | TrapDetector::CanonicalMCRegression
                        | TrapDetector::ExactDiagSaturationRegression
                        | TrapDetector::TopologicalBerryPhaseOmission
                        | TrapDetector::QuantumInterferenceErased
                );

                if is_fsp_blocked_trap {
                    if recent_traps.contains(target_detector) {
                        return true;
                    }
                    if morphism_trap_profile.contains(&target_detector)
                        && anti_morphism.immune_strength > 0.5
                    {
                        return true;
                    }
                }
            }
        }

        for antibody in &morphism.active_antibodies {
            let target_trap = &antibody.target_signature.dominant_trap;
            let is_fsp_blocked = matches!(
                target_trap,
                TrapDetector::FixedNodeApproximation
                    | TrapDetector::ConstrainedPathMonteCarlo
                    | TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::SignSmoothingRegression
                    | TrapDetector::CanonicalMCRegression
                    | TrapDetector::ExactDiagSaturationRegression
                    | TrapDetector::TopologicalBerryPhaseOmission
                    | TrapDetector::QuantumInterferenceErased
            );

            if is_fsp_blocked
                && recent_traps.contains(target_trap)
                && antibody.target_signature.frequency > 0.5
            {
                return true;
            }

            for forbidden in &antibody.forbidden_topology {
                if self.morphism_uses_forbidden_topology(morphism, forbidden) {
                    return true;
                }
            }

            for invariant in &antibody.enforced_invariants {
                if !self.morphism_satisfies_invariant(morphism, invariant) {
                    return true;
                }
            }

            if let Some(max_rounds) = antibody.round_protocol_override {
                let outcome_count = self
                    .genealogy
                    .get_recent_outcomes(&morphism.meta.id, max_rounds as usize + 10)
                    .len();
                if outcome_count >= max_rounds as usize {
                    return true;
                }
            }
        }

        if let Some(content) = &morphism.canonical_content {
            let antigen_embedding: Vec<f64> = content
                .bytes()
                .take(64)
                .map(|b| (b as f64) / 255.0)
                .collect();
            for anti_morphism in self.anti_morphisms.values() {
                if anti_morphism.immune_strength > 0.3 {
                    let affinity = anti_morphism.polyreactive_affinity(&antigen_embedding);
                    if affinity > 0.92 {
                        return true;
                    }
                }
            }
        }

        false
    }

    fn morphism_uses_forbidden_topology(
        &self,
        morphism: &PromptMorphism,
        forbidden: &crate::omega_engine::omega_engine_topos::CohomologicalObstruction,
    ) -> bool {
        use crate::omega_engine::omega_engine_topos::CohomologicalObstruction;

        match forbidden {
            CohomologicalObstruction::SignSmoothingForbidden => {
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains("smooth") && name_lower.contains("sign")
                    || name_lower.contains("average") && name_lower.contains("sign")
                    || name_lower.contains("sign") && name_lower.contains("regression")
            }
            CohomologicalObstruction::NonTrivialHolonomy => {
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains("trivial") && name_lower.contains("bundle")
            }
            CohomologicalObstruction::Custom(desc) => {
                let desc_lower = desc.to_lowercase();
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains(&desc_lower)
            }
            CohomologicalObstruction::FundamentalGroupNontrivial
            | CohomologicalObstruction::NonZeroChernClass(_)
            | CohomologicalObstruction::NonPerturbativeVacuum
            | CohomologicalObstruction::Z2AnomalyPresent
            | CohomologicalObstruction::FloerWallCrossingViolation
            | CohomologicalObstruction::NonTrivialStiefelWhitney(_)
            | CohomologicalObstruction::HigherGerbeObstruction(_)
            | CohomologicalObstruction::FragileTopology => {
                if let Some(content) = &morphism.canonical_content {
                    let content_lower = content.to_lowercase();
                    match forbidden {
                        CohomologicalObstruction::FundamentalGroupNontrivial => {
                            content_lower.contains("simply connected")
                                && !content_lower.contains("not simply")
                        }
                        CohomologicalObstruction::NonZeroChernClass(_) => {
                            content_lower.contains("chern = 0")
                                || content_lower.contains("trivial chern")
                        }
                        CohomologicalObstruction::NonPerturbativeVacuum => {
                            content_lower.contains("perturbative vacuum")
                                && !content_lower.contains("non-perturbative")
                        }
                        CohomologicalObstruction::Z2AnomalyPresent => {
                            content_lower.contains("ignore") && content_lower.contains("z2")
                        }
                        CohomologicalObstruction::FloerWallCrossingViolation => {
                            content_lower.contains("smooth continuation")
                                || (content_lower.contains("wall")
                                    && content_lower.contains("crossing")
                                    && content_lower.contains("ignore"))
                        }
                        CohomologicalObstruction::NonTrivialStiefelWhitney(_) => {
                            content_lower.contains("orientable assumption")
                                || (content_lower.contains("stiefel")
                                    && content_lower.contains("trivial"))
                        }
                        CohomologicalObstruction::HigherGerbeObstruction(_) => {
                            content_lower.contains("trivial gerbe")
                                || (content_lower.contains("gerbe")
                                    && content_lower.contains("ignore"))
                        }
                        CohomologicalObstruction::FragileTopology => {
                            content_lower.contains("robust topolog")
                                && !content_lower.contains("fragile")
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
        }
    }

    fn morphism_satisfies_invariant(
        &self,
        morphism: &PromptMorphism,
        invariant: &crate::omega_engine::omega_engine_physics::PhysicalInvariant,
    ) -> bool {
        let name_lower = invariant.name.to_lowercase();

        if name_lower.contains("hermit") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("hermit"))
            });
        }

        if name_lower.contains("unitar") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("unitar"))
            });
        }

        if name_lower.contains("fermi")
            || name_lower.contains("anticommut")
            || name_lower.contains("car")
        {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs.iter().any(|o| {
                    let o_lower = o.to_lowercase();
                    o_lower.contains("fermi")
                        || o_lower.contains("anticommut")
                        || o_lower.contains("car")
                })
            });
        }

        if name_lower.contains("topolog")
            || name_lower.contains("berry")
            || name_lower.contains("phase")
        {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs.iter().any(|o| {
                    let o_lower = o.to_lowercase();
                    o_lower.contains("topolog")
                        || o_lower.contains("berry")
                        || o_lower.contains("phase")
                })
            });
        }

        if name_lower.contains("conservation") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("conservation"))
            });
        }

        morphism.active_antibodies.iter().any(|c| {
            c.mandatory_outputs
                .iter()
                .any(|o| o.to_lowercase().contains(&name_lower))
        })
    }

    pub fn register_anti_morphism(&mut self, anti_morphism: crate::omega_engine::AntiMorphism) {
        self.anti_morphisms
            .insert(anti_morphism.id.clone(), anti_morphism);
    }

    pub fn boost_anti_morphism(
        &mut self,
        anti_morphism_id: &str,
        severity: f64,
        current_time: f64,
    ) {
        if let Some(am) = self.anti_morphisms.get_mut(anti_morphism_id) {
            am.boost(severity, current_time);
        }
    }

    pub fn synthesize_fsp_antibody(
        &mut self,
        morphism_id: &str,
        trap: crate::omega_engine::omega_engine_sieve::TrapDetector,
        attractor_label: &str,
    ) -> String {
        use crate::omega_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};

        let antibody_id = format!(
            "antibody-{}-{}",
            morphism_id,
            attractor_label.replace(' ', "_")
        );

        let current_time = self.run_counter() as f64;
        if let Some(existing) = self.anti_morphisms.get_mut(&antibody_id) {
            existing.boost(0.8, current_time);
            return antibody_id;
        }

        let strategy = match trap {
            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation
            | crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo => {
                EscapeStrategy::FormalismShift
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
            | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission => {
                EscapeStrategy::DimensionalGrounding
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
            | crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression => {
                EscapeStrategy::AntiTextbookMode
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ExactDiagSaturationRegression => {
                EscapeStrategy::ConstraintInjection
            }
            _ => EscapeStrategy::OrthonormalRotation { orthogonal_vector: vec![] },
        };

        let mut anti_morphism = AntiMorphism::new(
            antibody_id.clone(),
            morphism_id.to_string(),
            vec![trap.clone()],
            attractor_label.to_string(),
            strategy,
            0.0,
        );

        match trap {
            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation => {
                anti_morphism.forbid("nodal surface");
                anti_morphism.forbid("fixed node");
                anti_morphism.forbid("Ceperley");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo => {
                anti_morphism.forbid("constrained path");
                anti_morphism.forbid("Zhang");
                anti_morphism.forbid("auxiliary field");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz => {
                anti_morphism.forbid("Berry phase = 0");
                anti_morphism.forbid("classical limit");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression => {
                anti_morphism.forbid("smooth sign");
                anti_morphism.forbid("average sign");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression => {
                anti_morphism.forbid("sign reweighting");
                anti_morphism.forbid("exponential variance");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ExactDiagSaturationRegression => {
                anti_morphism.forbid("N=4 extrapolation");
                anti_morphism.forbid("small system");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission => {
                anti_morphism.forbid("ignore Berry phase");
                anti_morphism.forbid("trivial topology");
            }
            _ => {}
        }

        const MAX_ANTI_MORPHISMS: usize = 512;
        if self.anti_morphisms.len() >= MAX_ANTI_MORPHISMS {
            if let Some(weakest_id) = self
                .anti_morphisms
                .iter()
                .min_by(|a, b| {
                    a.1.immune_strength
                        .partial_cmp(&b.1.immune_strength)
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .map(|(id, _)| id.clone())
            {
                self.anti_morphisms.remove(&weakest_id);
            }
        }

        self.anti_morphisms
            .insert(antibody_id.clone(), anti_morphism);
        antibody_id
    }

    pub fn observe_outcome(&mut self, morphism_id: &str, outcome: MorphismOutcome) -> ForgeAction {
        self.genealogy.record_outcome(morphism_id, outcome.clone());

        let mut observation = outcome.to_fitness_observation();
        self.genealogy
            .enrich_observation(morphism_id, &mut observation);

        if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
            morphism.sbe_history.push(outcome.sbe_score);

            let fitness = morphism.fitness.get_or_insert_with(FitnessVector::default);
            fitness.update(&observation);
        }

        {
            let morphism_domain = self
                .morphisms
                .get(morphism_id)
                .map(|m| m.domain.clone())
                .unwrap_or(PhysicsDomain::Unknown);
            let sign_detected = outcome.alerts.iter().any(|a| {
                matches!(
                    a.detector,
                    crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
                )
            });
            let reward = outcome.sbe_score * 0.6 + outcome.purity * 0.4;
            self.mcts
                .record_outcome(&morphism_domain, morphism_id, reward, sign_detected);
        }

        let quip_data = self
            .last_realization
            .remove(morphism_id)
            .and_then(|realization| {
                self.morphisms
                    .get(morphism_id)
                    .and_then(|m| m.quip_state.as_ref().map(|qs| (realization, qs.phase)))
            });

        let fitness = self
            .morphisms
            .get(morphism_id)
            .and_then(|m| m.fitness.as_ref())
            .cloned()
            .unwrap_or_default();
        let consecutive = *self.consecutive_rejections.get(morphism_id).unwrap_or(&0);
        let verdict = self.curator.judge(&outcome, &fitness, consecutive);

        if let Some((realization, _)) = &quip_data {
            if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
                if let Some(ref mut qs) = morphism.quip_state {
                    match &verdict {
                        CuratorVerdict::Accept { .. } => {
                            crate::omega_engine::omega_engine_quip::apply_verdict_evolution(
                                qs,
                                &realization.included_fragments,
                                0.1,
                                0.02,
                            );
                        }
                        CuratorVerdict::Reject { .. } => {
                            crate::omega_engine::omega_engine_quip::apply_verdict_penalization(
                                qs,
                                &realization.included_fragments,
                                std::f64::consts::FRAC_PI_4,
                                0.05,
                            );
                        }
                        CuratorVerdict::Superposition { sign_severity, .. } => {
                            crate::omega_engine::omega_engine_quip::apply_decoherence(
                                qs,
                                sign_severity * 0.5,
                            );
                        }
                        CuratorVerdict::TopologicallyIrreducible { .. } => {
                        }
                        CuratorVerdict::Deferred { .. } => {
                        }
                        _ => {} // Crystallized, Composted
                    }
                    qs.update_phase();
                }
            }
        }

        match &verdict {
            CuratorVerdict::Accept {
                promote_to_registry,
                ..
            } => {
                self.consecutive_rejections
                    .insert(morphism_id.to_string(), 0);
                self.consecutive_superpositions
                    .insert(morphism_id.to_string(), 0);

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.survival_count += 1;
                }

                if let Some(conv) = self.convergence.get(morphism_id) {
                    if conv.converged {
                        return ForgeAction::Graduate {
                            morphism_id: morphism_id.to_string(),
                        };
                    }
                }

                if let Some((_, phase)) = &quip_data {
                    if *phase == crate::omega_engine::omega_engine_quip::QuipPhase::Crystallizing {
                        return ForgeAction::Graduate {
                            morphism_id: morphism_id.to_string(),
                        };
                    }
                }

                if *promote_to_registry {
                    ForgeAction::Graduate {
                        morphism_id: morphism_id.to_string(),
                    }
                } else {
                    ForgeAction::Continue
                }
            }
            CuratorVerdict::Superposition {
                accept_evidence,
                reject_evidence,
                sign_severity,
                ref obstruction,
                rationale: _,
            } => {

                let sup_count = self
                    .consecutive_superpositions
                    .entry(morphism_id.to_string())
                    .or_insert(0);
                *sup_count += 1;
                if *sup_count >= 10 {
                    return ForgeAction::Kill {
                        morphism_id: morphism_id.to_string(),
                    };
                }

                let mut constraints = Vec::new();
                if let Some(_obs) = obstruction {
                    let constraint = crate::omega_engine::AntiMorphismConstraint {
                        target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                            dominant_trap:
                                crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            frequency: 1.0,
                            average_round_of_failure: 1.0,
                            lineage_span: 1,
                            cost_burden: 100.0,
                            detector_profile: vec![
                                crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            ],
                            evidence_samples: vec!["SignObstruction detected".into()],
                        },
                        forbidden_topology: vec![crate::omega_engine::omega_engine_topos::CohomologicalObstruction::SignSmoothingForbidden],
                        enforced_invariants: vec![],
                        round_protocol_override: None,
                        intent_override: None,
                        solution_shape_override: None,
                        mandatory_outputs: vec![
                            "SignCoherenceProof".into(),
                            "TopologicalInvariantCheck".into(),
                        ],
                        minimum_resource_burn: None,
                        additional_detectors: vec![
                            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased,
                        ],
                        target_dimension: None,
                        constraint_type: None,
                        strength: None,
                    };
                    constraints.push(constraint);
                }

                let strategy = if let Some((_, phase)) = &quip_data {
                    match phase {
                        crate::omega_engine::omega_engine_quip::QuipPhase::SignOscillating => {
                            EvolutionStrategy::OrthonormalRotation
                        }
                        _ if *sign_severity > 0.5 => EvolutionStrategy::OrthonormalRotation,
                        _ if *reject_evidence > *accept_evidence => {
                            EvolutionStrategy::ConstraintInjection
                        }
                        _ => EvolutionStrategy::Refinement,
                    }
                } else if *sign_severity > 0.5 {
                    EvolutionStrategy::OrthonormalRotation
                } else if *reject_evidence > *accept_evidence {
                    EvolutionStrategy::ConstraintInjection
                } else {
                    EvolutionStrategy::Refinement
                };

                ForgeAction::Evolve {
                    morphism_id: morphism_id.to_string(),
                    strategy,
                    constraints,
                }
            }
            CuratorVerdict::Reject { kill_morphism, .. } => {
                let count = self
                    .consecutive_rejections
                    .entry(morphism_id.to_string())
                    .or_insert(0);
                *count += 1;

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.rejection_count += 1;
                }

                let to_boost: Vec<(String, f64)> = outcome
                    .alerts
                    .iter()
                    .filter_map(|alert| {
                        self.anti_morphisms
                            .iter()
                            .find(|(_, am)| am.trap_signature.contains(&alert.detector))
                            .map(|(id, _)| (id.clone(), alert.severity))
                    })
                    .collect();
                let current_time = self.run_counter() as f64;
                for (anti_id, severity) in to_boost {
                    self.boost_anti_morphism(&anti_id, severity, current_time);
                }

                if *kill_morphism {
                    ForgeAction::Kill {
                        morphism_id: morphism_id.to_string(),
                    }
                } else {
                    let morphism_domain = self
                        .morphisms
                        .get(morphism_id)
                        .map(|m| m.domain.clone())
                        .unwrap_or(PhysicsDomain::Unknown);

                    let quip_override = quip_data.as_ref().and_then(|(_, phase)| match phase {
                        crate::omega_engine::omega_engine_quip::QuipPhase::SignOscillating => {
                            Some(EvolutionStrategy::OrthonormalRotation)
                        }
                        _ => None,
                    });

                    let strategy = if let Some(override_strategy) = quip_override {
                        override_strategy
                    } else if let Some((mcts_strategy, mcts_constraints)) =
                        self.mcts.select_strategy(&morphism_domain, morphism_id)
                    {
                        let _ = mcts_constraints; // constraints handled in step 2
                        mcts_strategy
                    } else {
                        let effective_purity = outcome
                            .hilbert_bridge
                            .as_ref()
                            .map(|b| b.projected_purity)
                            .unwrap_or(outcome.purity);
                        if effective_purity < 0.3 {
                            EvolutionStrategy::ConstraintInjection
                        } else if matches!(outcome.verdict, crate::omega_engine::omega_engine_sieve::EpistemicVerdict::Falsified { ref reason, .. } if reason.contains("Loop"))
                        {
                            EvolutionStrategy::OrthonormalRotation
                        } else if outcome.sbe_score > 0.8 {
                            EvolutionStrategy::Refinement
                        } else {
                            EvolutionStrategy::Standard
                        }
                    };

                    let mut constraints = Vec::new();

                    if let Some(&count) = self.consecutive_rejections.get(morphism_id) {
                        if count >= 2 {
                            let recent_outcomes =
                                self.genealogy.get_recent_outcomes(morphism_id, 3);
                            if let Some(signature) =
                                crate::omega_engine::TrapSignature::extract(&recent_outcomes)
                            {
                                let constraint =
                                    crate::omega_engine::AntiMorphismConstraint::synthesize(
                                        &signature,
                                    );
                                constraints.push(constraint);
                            }
                        }
                    }

                    if !outcome.alerts.is_empty() {
                        let has_fsp_trap = outcome.alerts.iter().any(|a| {
                            matches!(
                            a.detector,
                            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased
                        )
                        });

                        if has_fsp_trap {
                            let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
                                &outcome.alerts,
                                None, // H¹ dim from bridge (optional)
                                None, // frustrated cycles from bridge (optional)
                            );
                            let antibodies =
                                HamiltonianAntibodyEngine::synthesize_batch(morphism_id, &failures);
                            for antibody in antibodies {
                                self.anti_morphisms.insert(
                                    antibody.anti_morphism.id.clone(),
                                    antibody.anti_morphism,
                                );
                                constraints.push(antibody.constraint);
                            }
                        }
                    }

                    ForgeAction::Evolve {
                        morphism_id: morphism_id.to_string(),
                        strategy,
                        constraints,
                    }
                }
            }
            CuratorVerdict::TopologicallyIrreducible {
                obstruction_result: _,
                ref suggested_approaches,
                ref rationale,
            } => {

                let _ = rationale; // Used for logging in production
                let _ = suggested_approaches; // Surfaced to user

                self.consecutive_rejections
                    .insert(morphism_id.to_string(), 0);

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.survival_count += 1;
                }

                let blueprint = crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::AblationBlueprint {
                    target_nodes: std::iter::once(morphism_id.to_string())
                        .chain(self.morphisms.get(morphism_id).map(|m| m.lineage.clone()).unwrap_or_default().into_iter())
                        .collect(),
                    ablation_reason: format!("Topologically Irreducible Sign Problem: {}", rationale),
                    stable_norm: 1.0, 
                };
                ForgeAction::Ablate {
                    morphism_id: morphism_id.to_string(),
                    blueprint,
                }
            }
            CuratorVerdict::Deferred { ref would_be, .. } => {
                let _ = would_be; // Available for inspection by caller
                ForgeAction::Continue
            }
            _ => ForgeAction::Continue, // Crystallized, Composted
        }
    }

    pub fn init_proof_mcts(&mut self, state: &ProofState, obstruction_map: ObstructionMap) {
        self.proof_mcts = Some(ProofMCTSTree::new(state, obstruction_map));
    }

    pub fn mcts_guided_reasoning(
        &mut self,
        state: &ProofState,
        n_sims: u32,
    ) -> Option<ReasoningMove> {
        let tree = self.proof_mcts.as_mut()?;
        let value_fn = L1ValueEstimator;
        let policy_fn = UniformPolicyEstimator;
        tree.search(state, n_sims, &value_fn, &policy_fn)
    }

    fn run_counter(&self) -> usize {
        self.genealogy.total_outcomes() // Simple proxy for unique ID generation
    }

    pub fn evolve(
        &mut self,
        morphism_id: &str,
        constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    ) -> Option<String> {
        let parent = self.morphisms.get(morphism_id)?.clone();
        let child_id = format!("{}-g{}", morphism_id, parent.generation + 1);
        let child = parent.evolve(
            &child_id,
            &format!("{} (evolved)", parent.meta.name),
            constraints,
        );

        self.genealogy
            .register_child(&child_id, morphism_id, child.generation);
        self.convergence
            .insert(child_id.clone(), ConvergenceState::new());
        self.consecutive_rejections.insert(child_id.clone(), 0);
        self.morphisms.insert(child_id.clone(), child);

        self.enforce_pool_cap();

        Some(child_id)
    }

    pub fn kill(&mut self, morphism_id: &str) {
        self.morphisms.remove(morphism_id);
    }

    pub fn active_count(&self) -> usize {
        self.morphisms.len()
    }

    pub fn recompute_rankings(&mut self) {
        self.genealogy.compute_pagerank();
    }

    pub fn anti_morphism_constraint_prompt_text(&self, morphism: &PromptMorphism) -> String {
        use crate::omega_engine::omega_engine_topos::CohomologicalObstruction;

        let mut lines: Vec<String> = Vec::new();

        for antibody in &morphism.active_antibodies {
            if !antibody.mandatory_outputs.is_empty() {
                for output in &antibody.mandatory_outputs {
                    lines.push(format!("REQUIRED: {}", output));
                }
            }

            if let Some(ref cost) = antibody.minimum_resource_burn {
                lines.push(format!(
                    "MINIMUM RESOURCE BURN: cycles={}, complexity={}, derivations={}",
                    cost.computation_cycles,
                    cost.cohomological_complexity,
                    cost.standard_derivations_burned,
                ));
            }

            for forbidden in &antibody.forbidden_topology {
                let desc = match forbidden {
                    CohomologicalObstruction::SignSmoothingForbidden => {
                        "Sign smoothing is forbidden".to_string()
                    }
                    CohomologicalObstruction::NonTrivialHolonomy => {
                        "Non-trivial holonomy required (do not assume trivial Berry phase)"
                            .to_string()
                    }
                    CohomologicalObstruction::FundamentalGroupNontrivial => {
                        "Fundamental group is non-trivial (do not assume simply connected)"
                            .to_string()
                    }
                    CohomologicalObstruction::NonZeroChernClass(n) => format!(
                        "Non-zero Chern class c_{} (topological protection required)",
                        n
                    ),
                    CohomologicalObstruction::NonPerturbativeVacuum => {
                        "Non-perturbative vacuum (do not assume perturbative expansion)".to_string()
                    }
                    CohomologicalObstruction::Z2AnomalyPresent => {
                        "Z2 anomaly present (do not ignore parity anomaly)".to_string()
                    }
                    CohomologicalObstruction::Custom(s) => format!("Custom obstruction: {}", s),
                    CohomologicalObstruction::FloerWallCrossingViolation => {
                        "Floer wall-crossing violation (do not assume smooth continuation across stability walls)".to_string()
                    }
                    CohomologicalObstruction::NonTrivialStiefelWhitney(n) => format!(
                        "Non-trivial Stiefel-Whitney class w_{} (orientability/spin structure obstruction)",
                        n
                    ),
                    CohomologicalObstruction::HigherGerbeObstruction(n) => format!(
                        "Higher gerbe obstruction at H^{} (do not assume trivial gerbe structure)",
                        n + 1
                    ),
                    CohomologicalObstruction::FragileTopology => {
                        "Fragile topology (do not treat as stable/robust topological invariant)".to_string()
                    }
                };
                lines.push(format!("FORBIDDEN: {}", desc));
            }
        }

        for am in self.anti_morphisms.values() {
            for pattern in &am.forbidden_patterns {
                lines.push(format!("FORBIDDEN: {}", pattern));
            }
        }

        lines.join("\n")
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ForgeAction {
    Continue,
    Graduate { morphism_id: String },
    Evolve {
        morphism_id: String,
        strategy: EvolutionStrategy,
        constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    },
    Kill { morphism_id: String },
    Ablate {
        morphism_id: String,
        blueprint: crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::AblationBlueprint,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EvolutionStrategy {
    Standard,
    ConstraintInjection,
    OrthonormalRotation,
    Refinement,
    Crossover(String),
    MCTS { node_id: String },
}

pub fn synthesize_b_field(
    anomaly: &crate::omega_engine::omega_engine_sieve::GravitationalAnomaly,
) -> Vec<crate::omega_engine::omega_engine_trace::AntiMorphismConstraint> {
    let mut constraints = Vec::new();
    for i in 0..anomaly.excess_dimensions {
        let sig = crate::omega_engine::omega_engine_trace::TrapSignature {
            dominant_trap:
                crate::omega_engine::omega_engine_sieve::TrapDetector::GravitationalAnomaly,
            frequency: 1.0,
            average_round_of_failure: 1.0,
            lineage_span: 1,
            cost_burden: 1.0,
            detector_profile: vec![
                crate::omega_engine::omega_engine_sieve::TrapDetector::GravitationalAnomaly,
            ],
            evidence_samples: vec!["Dimensionality mismatch".into()],
        };

        constraints.push(
            crate::omega_engine::omega_engine_trace::AntiMorphismConstraint {
                target_signature: sig,
                forbidden_topology: Vec::new(),
                minimum_resource_burn: None,
                enforced_invariants: Vec::new(),
                round_protocol_override: None,
                additional_detectors: Vec::new(),
                mandatory_outputs: Vec::new(),
                solution_shape_override: None,
                intent_override: None,
                target_dimension: Some(anomaly.problem_dim + i),
                constraint_type: Some(
                    crate::omega_engine::omega_engine_trace::ConstraintType::ProjectOut,
                ),
                strength: Some(1.0),
            },
        );
    }
    constraints
}

#[cfg(test)]
mod tests {}
