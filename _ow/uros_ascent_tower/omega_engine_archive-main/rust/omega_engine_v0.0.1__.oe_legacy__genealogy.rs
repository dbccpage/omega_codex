
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::PathBuf;

use crate::omega_engine::omega_engine_fitness::{FitnessObservation, FitnessVector};
use crate::omega_engine::omega_engine_sieve::{EpistemicVerdict, TrapAlert};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismOutcome {
    pub morphism_id: String,
    pub problem_id: String,
    pub sbe_score: f64,
    pub verdict: EpistemicVerdict,
    pub alerts: Vec<TrapAlert>,
    pub rounds_used: u8,
    pub human_validated: bool,
    pub timestamp: String,
    pub epistemic_cost: f64,
    pub purity: f64,
    pub fidelity: f64,
    #[serde(default)]
    pub hilbert_bridge: Option<crate::omega_engine::omega_engine_sieve::HilbertBridge>,
    #[serde(default)]
    pub geometry_vector:
        Option<crate::omega_engine::oe_domain::epistemic_trace::PromptGeometryVector>,
}

impl MorphismOutcome {
    pub fn to_fitness_observation(&self) -> FitnessObservation {
        let curator_approved = matches!(self.verdict, EpistemicVerdict::Constructed { .. });
        let conceptual_loop = self
            .alerts
            .iter()
            .any(|a| a.detector == crate::omega_engine::omega_engine_sieve::TrapDetector::ConceptualAttractorLoop);
        let textbook_regression = self.alerts.iter().any(|a| {
            a.detector == crate::omega_engine::omega_engine_sieve::TrapDetector::TextbookRegression
        });

        let epistemic_value_estimate = match &self.verdict {
            EpistemicVerdict::Constructed { confidence, .. } => match confidence {
                crate::omega_engine::omega_engine_sieve::EpistemicConfidence::High => 0.9,
                crate::omega_engine::omega_engine_sieve::EpistemicConfidence::Medium => 0.6,
                crate::omega_engine::omega_engine_sieve::EpistemicConfidence::Low => 0.3,
                crate::omega_engine::omega_engine_sieve::EpistemicConfidence::Conditional(_) => 0.4,
            },
            EpistemicVerdict::SovereignMirror { .. } => 0.9,
            EpistemicVerdict::GreenSchwarzCancellation { .. } => 0.7,
            EpistemicVerdict::Plausible { .. } => 0.2,
            EpistemicVerdict::Falsified { .. } => 0.0,
            EpistemicVerdict::SignObstruction { .. } => 0.0,
            EpistemicVerdict::TopologicallyIrreducible { .. } => 1.0,
        };

        let exploration_novelty = if textbook_regression {
            0.0
        } else if curator_approved && self.alerts.is_empty() {
            let depth_signal = (self.rounds_used as f64 / 5.0).min(1.0);
            (depth_signal * 0.7).min(1.0)
        } else if !self.alerts.is_empty() {
            let unique_detectors: std::collections::HashSet<_> = self
                .alerts
                .iter()
                .map(|a| std::mem::discriminant(&a.detector))
                .collect();
            let diversity = (unique_detectors.len() as f64 - 1.0).max(0.0) / 3.0;
            diversity.min(0.5) // Capped: trapped exploration is half-credit
        } else {
            0.05
        };

        let phase_coherence = self
            .hilbert_bridge
            .as_ref()
            .map(|b| b.projected_fidelity)
            .unwrap_or(self.fidelity);

        FitnessObservation {
            sbe_score: self.sbe_score,
            curator_approved,
            trap_alerts: self.alerts.len() as u32,
            textbook_regression,
            conceptual_loop,
            epistemic_value_estimate,
            exploration_novelty,
            epistemic_cost: self.epistemic_cost,
            phase_coherence,
            morphism_reuse_count: 0.0,
            domain_tag_diversity: 0.0,
            descendant_survival_rate: 0.0,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptLineage {
    pub morphism_id: String,
    pub generation: u32,
    pub parent_id: Option<String>,
    pub children: Vec<String>,
    pub outcomes: Vec<MorphismOutcome>,
    pub fitness: FitnessVector,
    pub pagerank_score: f64,
    pub convergence_metric: f64,
    pub graduated: bool,
    pub frozen: bool,
    #[serde(default)]
    pub structural_mutation:
        Option<crate::omega_engine::oe_domain::epistemic_trace::StructuralMutation>,
}

impl PromptLineage {
    pub fn new_seed(morphism_id: &str) -> Self {
        Self {
            morphism_id: morphism_id.to_string(),
            generation: 0,
            parent_id: None,
            children: Vec::new(),
            outcomes: Vec::new(),
            fitness: FitnessVector::default(),
            pagerank_score: 0.0,
            convergence_metric: 1.0, // Maximum instability initially
            graduated: false,
            frozen: false,
            structural_mutation: None,
        }
    }

    pub fn record_outcome(&mut self, outcome: MorphismOutcome) {
        let observation = outcome.to_fitness_observation();
        self.fitness.update(&observation);
        self.outcomes.push(outcome);
    }

    pub fn success_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Constructed { .. }))
            .count()
    }

    pub fn termination_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Falsified { .. }))
            .count()
    }
}

pub struct PromptGenealogy {
    entries: HashMap<String, PromptLineage>,
    pub store_path: PathBuf,
}

impl PromptGenealogy {
    pub fn new(store_path: PathBuf) -> Self {
        Self {
            entries: HashMap::new(),
            store_path,
        }
    }

    pub fn register_seed(&mut self, morphism_id: &str) {
        self.entries.insert(
            morphism_id.to_string(),
            PromptLineage::new_seed(morphism_id),
        );
    }

    pub fn register_child(&mut self, child_id: &str, parent_id: &str, generation: u32) {
        if let Some(parent) = self.entries.get_mut(parent_id) {
            parent.children.push(child_id.to_string());
        }

        let lineage = PromptLineage {
            morphism_id: child_id.to_string(),
            generation,
            parent_id: Some(parent_id.to_string()),
            children: Vec::new(),
            outcomes: Vec::new(),
            fitness: FitnessVector::default(),
            pagerank_score: 0.0,
            convergence_metric: 1.0,
            graduated: false,
            frozen: false,
            structural_mutation: None,
        };
        self.entries.insert(child_id.to_string(), lineage);
    }

    pub fn record_outcome(&mut self, morphism_id: &str, outcome: MorphismOutcome) {
        let mut mutation_to_apply = None;
        if let Some(lineage) = self.entries.get(morphism_id) {
            if lineage.structural_mutation.is_none() && lineage.outcomes.is_empty() {
                if let Some(parent_id) = &lineage.parent_id {
                    if let Some(parent) = self.entries.get(parent_id) {
                        if let Some(parent_outcome) = parent.outcomes.last() {
                            if let (Some(child_v), Some(parent_v)) =
                                (&outcome.geometry_vector, &parent_outcome.geometry_vector)
                            {
                                mutation_to_apply = Some(child_v.delta(parent_v));
                            }
                        }
                    }
                }
            }
        }

        if let Some(lineage) = self.entries.get_mut(morphism_id) {
            if let Some(mutation) = mutation_to_apply {
                lineage.structural_mutation = Some(mutation);
            }
            lineage.record_outcome(outcome);
        }
    }

    pub fn get(&self, morphism_id: &str) -> Option<&PromptLineage> {
        self.entries.get(morphism_id)
    }

    pub fn ranked_by_fitness(&self) -> Vec<&PromptLineage> {
        let mut entries: Vec<&PromptLineage> = self.entries.values().collect();
        entries.sort_by(|a, b| b.fitness.pareto_cmp(&a.fitness));
        entries
    }

    pub fn alive(&self) -> Vec<&PromptLineage> {
        self.entries
            .values()
            .filter(|l| l.fitness.is_alive() && !l.frozen)
            .collect()
    }

    pub fn compute_pagerank(&mut self) {
        let n = self.entries.len();
        if n == 0 {
            return;
        }

        let damping = 0.85;
        let initial_rank = 1.0 / n as f64;

        let mut ranks: HashMap<String, f64> = self
            .entries
            .keys()
            .map(|k| (k.clone(), initial_rank))
            .collect();

        for _ in 0..20 {
            let mut new_ranks: HashMap<String, f64> = self
                .entries
                .keys()
                .map(|k| (k.clone(), (1.0 - damping) / n as f64))
                .collect();

            for (id, lineage) in &self.entries {
                let rank = ranks[id];

                if let Some(ref parent) = lineage.parent_id {
                    if let Some(parent_rank) = new_ranks.get_mut(parent) {
                        *parent_rank += damping * rank;
                    }
                } else {
                    let share = damping * rank / n as f64;
                    for r in new_ranks.values_mut() {
                        *r += share;
                    }
                }
            }

            ranks = new_ranks;
        }

        for (id, lineage) in &mut self.entries {
            lineage.pagerank_score = *ranks.get(id).unwrap_or(&0.0);
            lineage.fitness.pagerank_centrality = lineage.pagerank_score;
        }
    }

    pub fn get_recent_outcomes(&self, morphism_id: &str, n: usize) -> Vec<MorphismOutcome> {
        self.entries
            .get(morphism_id)
            .map(|lineage| {
                let start = lineage.outcomes.len().saturating_sub(n);
                lineage.outcomes[start..].to_vec()
            })
            .unwrap_or_default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn total_outcomes(&self) -> usize {
        self.entries.values().map(|l| l.outcomes.len()).sum()
    }

    pub fn enrich_observation(&self, morphism_id: &str, observation: &mut FitnessObservation) {
        if let Some(lineage) = self.entries.get(morphism_id) {
            let reuse_count = lineage.outcomes.len();
            observation.morphism_reuse_count = (reuse_count as f64).ln_1p() / 10_f64.ln_1p();
            observation.morphism_reuse_count = observation.morphism_reuse_count.min(1.0);

            let unique_domains: std::collections::HashSet<&str> = lineage
                .outcomes
                .iter()
                .map(|o| {
                    o.problem_id.split('-').next().unwrap_or(&o.problem_id)
                })
                .collect();
            observation.domain_tag_diversity = (unique_domains.len() as f64 / 5.0).min(1.0);

            if lineage.children.is_empty() {
                observation.descendant_survival_rate = 0.0;
            } else {
                let alive_children = lineage
                    .children
                    .iter()
                    .filter(|child_id| {
                        self.entries
                            .get(*child_id)
                            .map(|c| c.fitness.is_alive())
                            .unwrap_or(false)
                    })
                    .count();
                observation.descendant_survival_rate =
                    alive_children as f64 / lineage.children.len() as f64;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sieve::{EpistemicConfidence, EpistemicVerdict};
    use std::path::PathBuf;

    fn make_crystal_outcome(morphism_id: &str, problem_id: &str) -> MorphismOutcome {
        MorphismOutcome {
            morphism_id: morphism_id.into(),
            problem_id: problem_id.into(),
            sbe_score: 0.9,
            purity: 1.0,
            verdict: EpistemicVerdict::Constructed {
                confidence: EpistemicConfidence::High,
                invariant_summary: "Test invariant".into(),
                tests: vec!["test1".into()],
            },
            alerts: vec![],
            rounds_used: 3,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
            geometry_vector: None,
        }
    }

    #[test]
    fn test_genealogy_basic() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("seed-001");
        assert_eq!(gen.len(), 1);
        assert!(!gen.is_empty());
    }

    #[test]
    fn test_parent_child() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("parent");
        gen.register_child("child", "parent", 1);

        let parent = gen.get("parent").unwrap();
        assert_eq!(parent.children, vec!["child"]);

        let child = gen.get("child").unwrap();
        assert_eq!(child.parent_id.as_deref(), Some("parent"));
        assert_eq!(child.generation, 1);
    }

    #[test]
    fn test_record_outcome() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("m1");

        let outcome = make_crystal_outcome("m1", "prob-001");
        gen.record_outcome("m1", outcome);

        let lineage = gen.get("m1").unwrap();
        assert_eq!(lineage.outcomes.len(), 1);
        assert_eq!(lineage.success_count(), 1);
    }

    #[test]
    fn test_pagerank() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("root");
        gen.register_child("child1", "root", 1);
        gen.register_child("child2", "root", 1);

        gen.compute_pagerank();

        let root = gen.get("root").unwrap();
        let child1 = gen.get("child1").unwrap();
        assert!(root.pagerank_score > 0.0);
        assert!(child1.pagerank_score > 0.0);
    }

    #[test]
    fn test_outcome_to_fitness_observation() {
        let outcome = make_crystal_outcome("m1", "p1");
        let obs = outcome.to_fitness_observation();
        assert!(obs.curator_approved);
        assert!(!obs.conceptual_loop);
        assert!((obs.epistemic_value_estimate - 0.9).abs() < 1e-10);
    }

    #[test]
    fn test_lineage_new_seed_defaults() {
        let lineage = PromptLineage::new_seed("seed-test");
        assert_eq!(lineage.morphism_id, "seed-test");
        assert_eq!(lineage.generation, 0);
        assert!(lineage.parent_id.is_none());
        assert!(lineage.children.is_empty());
        assert!(lineage.outcomes.is_empty());
        assert!(!lineage.graduated);
        assert!(!lineage.frozen);
        assert!((lineage.pagerank_score - 0.0).abs() < 1e-10);
        assert!((lineage.convergence_metric - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_lineage_record_outcome_updates_fitness() {
        let mut lineage = PromptLineage::new_seed("fit-test");

        let outcome = make_crystal_outcome("fit-test", "prob-001");
        lineage.record_outcome(outcome);

        assert_eq!(lineage.outcomes.len(), 1);
        assert!(lineage.fitness.sbe_yield > 0.0);
        assert!(lineage.fitness.quality > 0.0);
    }

    #[test]
    fn test_lineage_success_and_termination_count() {
        let mut lineage = PromptLineage::new_seed("count-test");

        lineage.record_outcome(make_crystal_outcome("count-test", "p1"));
        assert_eq!(lineage.success_count(), 1);
        assert_eq!(lineage.termination_count(), 0);

        let falsified = MorphismOutcome {
            morphism_id: "count-test".into(),
            problem_id: "p2".into(),
            sbe_score: 0.3,
            purity: 0.5,
            verdict: EpistemicVerdict::Falsified {
                reason: "Dead end".into(),
                primary_trap: None,
                known_dead_ends: vec![],
                uncertainty_statement: "Unknown".into(),
            },
            alerts: vec![],
            rounds_used: 5,
            human_validated: false,
            timestamp: "2026-02-19T13:00:00Z".into(),
            epistemic_cost: 0.5,
            fidelity: 0.0,
            hilbert_bridge: None,
            geometry_vector: None,
        };
        lineage.record_outcome(falsified);

        assert_eq!(lineage.success_count(), 1);
        assert_eq!(lineage.termination_count(), 1);
    }

    #[test]
    fn test_genealogy_empty_operations() {
        let gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        assert!(gen.is_empty());
        assert_eq!(gen.len(), 0);
        assert_eq!(gen.total_outcomes(), 0);
        assert!(gen.ranked_by_fitness().is_empty());
        assert!(gen.alive().is_empty());
    }

    #[test]
    fn test_genealogy_total_outcomes() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("m1");
        gen.register_seed("m2");

        gen.record_outcome("m1", make_crystal_outcome("m1", "p1"));
        gen.record_outcome("m1", make_crystal_outcome("m1", "p2"));
        gen.record_outcome("m2", make_crystal_outcome("m2", "p3"));

        assert_eq!(gen.total_outcomes(), 3);
    }

    #[test]
    fn test_genealogy_get_recent_outcomes() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("m1");

        for i in 0..10 {
            gen.record_outcome("m1", make_crystal_outcome("m1", &format!("p{}", i)));
        }

        let recent = gen.get_recent_outcomes("m1", 3);
        assert_eq!(recent.len(), 3);
        assert_eq!(recent[0].problem_id, "p7");
        assert_eq!(recent[1].problem_id, "p8");
        assert_eq!(recent[2].problem_id, "p9");

        let all = gen.get_recent_outcomes("m1", 100);
        assert_eq!(all.len(), 10);
    }

    #[test]
    fn test_genealogy_get_recent_outcomes_nonexistent() {
        let gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        let recent = gen.get_recent_outcomes("nonexistent", 5);
        assert!(recent.is_empty());
    }

    #[test]
    fn test_genealogy_record_outcome_nonexistent_morphism() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.record_outcome("nonexistent", make_crystal_outcome("nonexistent", "p1"));
        assert_eq!(gen.total_outcomes(), 0);
    }

    #[test]
    fn test_genealogy_ranked_by_fitness() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("strong");
        gen.register_seed("weak");

        for i in 0..5 {
            gen.record_outcome("strong", make_crystal_outcome("strong", &format!("p{}", i)));
        }
        gen.record_outcome("weak", make_crystal_outcome("weak", "p0"));

        let ranked = gen.ranked_by_fitness();
        assert_eq!(ranked.len(), 2);
        assert_eq!(ranked[0].morphism_id, "strong");
    }

    #[test]
    fn test_genealogy_register_child_with_nonexistent_parent() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_child("orphan", "ghost_parent", 1);
        assert_eq!(gen.len(), 1);
        let orphan = gen.get("orphan").unwrap();
        assert_eq!(orphan.parent_id.as_deref(), Some("ghost_parent"));
    }

    #[test]
    fn test_genealogy_pagerank_single_node() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("solo");
        gen.compute_pagerank();

        let solo = gen.get("solo").unwrap();
        assert!(
            solo.pagerank_score > 0.0,
            "Single node should have positive rank"
        );
    }

    #[test]
    fn test_genealogy_pagerank_empty() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.compute_pagerank(); // Should not panic
    }

    #[test]
    fn test_enrich_observation_with_outcomes() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("m1");

        for domain in ["qft-001", "cond-mat-001", "qg-001"] {
            gen.record_outcome("m1", make_crystal_outcome("m1", domain));
        }

        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("m1", &mut obs);

        assert!(obs.morphism_reuse_count > 0.0);
        assert!(obs.domain_tag_diversity > 0.0);
        assert!((obs.descendant_survival_rate - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_enrich_observation_with_descendants() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("parent");
        gen.register_child("child1", "parent", 1);
        gen.register_child("child2", "parent", 1);

        for i in 0..3 {
            gen.record_outcome("child1", make_crystal_outcome("child1", &format!("p{}", i)));
        }

        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("parent", &mut obs);

        assert!(obs.descendant_survival_rate >= 0.0 && obs.descendant_survival_rate <= 1.0);
    }

    #[test]
    fn test_enrich_observation_nonexistent_morphism() {
        let gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("ghost", &mut obs);

        assert!((obs.morphism_reuse_count - 0.0).abs() < 1e-10);
        assert!((obs.domain_tag_diversity - 0.0).abs() < 1e-10);
        assert!((obs.descendant_survival_rate - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_outcome_to_fitness_observation_with_traps() {
        use crate::omega_engine::omega_engine_sieve::TrapAlert;
        use crate::omega_engine::omega_engine_sieve::TrapDetector;

        let outcome = MorphismOutcome {
            morphism_id: "trap-test".into(),
            problem_id: "p1".into(),
            geometry_vector: None,
            sbe_score: 0.5,
            purity: 0.5,
            verdict: EpistemicVerdict::Falsified {
                reason: "Trapped".into(),
                primary_trap: Some(TrapDetector::ConceptualAttractorLoop),
                known_dead_ends: vec![],
                uncertainty_statement: "Unknown".into(),
            },
            alerts: vec![
                TrapAlert {
                    detector: TrapDetector::ConceptualAttractorLoop,
                    severity: 0.9,
                    evidence: "Loop".into(),
                    historical_context: "".into(),
                    round: 3,
                    lambda_subgraph: None,
                },
                TrapAlert {
                    detector: TrapDetector::TextbookRegression,
                    severity: 0.7,
                    evidence: "Textbook".into(),
                    historical_context: "".into(),
                    round: 2,
                    lambda_subgraph: None,
                },
            ],
            rounds_used: 4,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.3,
            fidelity: 0.0,
            hilbert_bridge: None,
        };

        let obs = outcome.to_fitness_observation();

        assert!(!obs.curator_approved);
        assert!(obs.conceptual_loop);
        assert!(obs.textbook_regression);
        assert!((obs.epistemic_value_estimate - 0.0).abs() < 1e-10); // Falsified = 0.0
        assert_eq!(obs.trap_alerts, 2);
    }

    #[test]
    fn test_outcome_exploration_novelty_textbook_regression() {
        use crate::omega_engine::omega_engine_sieve::TrapAlert;
        use crate::omega_engine::omega_engine_sieve::TrapDetector;

        let outcome = MorphismOutcome {
            morphism_id: "regression".into(),
            problem_id: "p1".into(),
            sbe_score: 0.8,
            purity: 0.8,
            verdict: EpistemicVerdict::Constructed {
                confidence: EpistemicConfidence::High,
                invariant_summary: "Textbook result".into(),
                tests: vec!["t1".into()],
            },
            alerts: vec![TrapAlert {
                detector: TrapDetector::TextbookRegression,
                severity: 0.7,
                evidence: "Textbook".into(),
                historical_context: "".into(),
                round: 1,
                lambda_subgraph: None,
            }],
            rounds_used: 2,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.1,
            fidelity: 0.0,
            hilbert_bridge: None,
            geometry_vector: None,
        };

        let obs = outcome.to_fitness_observation();
        assert!((obs.exploration_novelty - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_outcome_exploration_novelty_clean_approval() {
        let outcome = make_crystal_outcome("clean", "p1");
        let obs = outcome.to_fitness_observation();
        assert!(obs.exploration_novelty > 0.0);
        assert!(obs.exploration_novelty <= 0.7);
    }

    #[test]
    fn test_outcome_plausible_verdict_value() {
        let outcome = MorphismOutcome {
            morphism_id: "plausible".into(),
            problem_id: "p1".into(),
            geometry_vector: None,
            sbe_score: 0.5,
            purity: 0.5,
            verdict: EpistemicVerdict::Plausible {
                reason: "Promising".into(),
                suggested_reframe: None,
                remaining_budget: 2,
            },
            alerts: vec![],
            rounds_used: 3,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.2,
            fidelity: 0.0,
            hilbert_bridge: None,
        };

        let obs = outcome.to_fitness_observation();
        assert!((obs.epistemic_value_estimate - 0.2).abs() < 1e-10); // Plausible = 0.2
    }
}
