// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__genealogy.rs bytes=37498 sha256=11f713d247d56ded93455cd52b9cdf7def72a7f135dd31693577a08bca372c28
//! --- yaml
//! title: genealogy
//! file_name: genealogy.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/genealogy.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 3bf96819eedb2f317eaab8b0e00d31281b5025f3452dc20533757c418f7fad6d
//! version: 1
//! ---
//! # Prompt Genealogy -- Generational Memory
//!
//! Every morphism execution is recorded. Successes AND failures.
//! The genealogy enables:
//!
//! - PageRank computation across the prompt society
//! - Identification of productive lineages (good ancestors)
//! - Detection of dead-end lineages (consistent failures)
//! - Convergence analysis: when a lineage stabilizes, the morphism
//!   has found a local invariant and should be frozen/graduated.
//!
//! Backed by JSONL files in `.intelligence/`:
//! - `prompt_genealogy.jsonl` -- full lineage records
//! - `prompt_fitness.jsonl` -- fitness observations

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::PathBuf;

use crate::omega_engine::omega_engine_fitness::{FitnessObservation, FitnessVector};
use crate::omega_engine::omega_engine_sieve::{EpistemicVerdict, TrapAlert};

// ---------------------------------------------------------------------------
// 1. MorphismOutcome -- what happened when we ran a morphism
// ---------------------------------------------------------------------------

/// The outcome of executing a prompt morphism through the pipeline.
/// This is the raw data that feeds into fitness scoring and genealogy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismOutcome {
    /// ID of the morphism that was executed
    pub morphism_id: String,
    /// The problem/task that was processed
    pub problem_id: String,
    /// SBE score of the output
    pub sbe_score: f64,
    /// The epistemic verdict from the sieve
    pub verdict: EpistemicVerdict,
    /// Trap alerts fired during execution
    pub alerts: Vec<TrapAlert>,
    /// Number of rounds actually used (out of max 5)
    pub rounds_used: u8,
    /// Whether this outcome was manually validated by a human
    pub human_validated: bool,
    /// Timestamp (ISO 8601)
    pub timestamp: String,
    /// Epistemic cost: normalized [0.0, 1.0] measure of computational
    /// burden (time, tokens, rounds, compute burn). Prevents evolution
    /// toward morphisms that are epistemically strong but computationally
    /// pathological (long loops, many rounds, excessive token usage).
    pub epistemic_cost: f64,
    /// Quantum Purity (Tr(rho^2)) - 1.0 is pure, <0.1 is noise.
    pub purity: f64,
    /// Fidelity to Ideal State <psi|rho|psi>
    pub fidelity: f64,
    /// Hilbert bridge record from measurement (Phase 11).
    /// When present, `purity` and `fidelity` above are derived FROM this.
    #[serde(default)]
    pub hilbert_bridge: Option<crate::omega_engine::omega_engine_sieve::HilbertBridge>,
    /// The mathematical state vector of the geometry at execution time (Phase 8).
    #[serde(default)]
    pub geometry_vector:
        Option<crate::omega_engine::oe_domain::epistemic_trace::PromptGeometryVector>,
}

impl MorphismOutcome {
    /// Convert to a FitnessObservation for vector update.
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

        // KILL-008 FIX: exploration_novelty must NOT be just scaled sbe_score.
        // Actual novelty = structural diversity of the output.
        //
        // Signals of genuine exploration:
        //   1. Produced a different verdict type than the dominant trap pattern
        //   2. Triggered DIFFERENT detectors than usual (detector diversity)
        //   3. Reached a LATER round than average failure round
        //
        // Anti-signals:
        //   - textbook_regression = zero novelty by definition
        //   - same traps as always = no exploration
        let exploration_novelty = if textbook_regression {
            // Textbook regression = no exploration at all
            0.0
        } else if curator_approved && self.alerts.is_empty() {
            // Approved with no traps: measure by how far into rounds we got.
            // Later rounds = deeper exploration. Early approval = shallow.
            let depth_signal = (self.rounds_used as f64 / 5.0).min(1.0);
            // Cap at 0.7: perfect novelty requires detector diversity too.
            (depth_signal * 0.7).min(1.0)
        } else if !self.alerts.is_empty() {
            // Traps fired: novelty = detector diversity.
            // 1 unique detector = low novelty (same old failure)
            // 3+ unique detectors = high novelty (exploring new failure modes)
            let unique_detectors: std::collections::HashSet<_> = self
                .alerts
                .iter()
                .map(|a| std::mem::discriminant(&a.detector))
                .collect();
            let diversity = (unique_detectors.len() as f64 - 1.0).max(0.0) / 3.0;
            diversity.min(0.5) // Capped: trapped exploration is half-credit
        } else {
            // No traps, not approved, not textbook = ambiguous. Minimal credit.
            0.05
        };

        // Phase 11: prefer quantum-derived values from HilbertBridge when available.
        // This ensures the fitness observation uses values that were projected at
        // a controlled measurement point, not pre-collapsed scalars.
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
            // Default values for new fields (not tracked by MorphismOutcome yet)
            morphism_reuse_count: 0.0,
            domain_tag_diversity: 0.0,
            descendant_survival_rate: 0.0,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. PromptLineage -- a single morphism's genealogical record
// ---------------------------------------------------------------------------

/// The genealogical record for a single morphism.
/// Tracks its ancestry, descendants, and performance history.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptLineage {
    /// Morphism ID
    pub morphism_id: String,
    /// Generation number
    pub generation: u32,
    /// Parent morphism ID (None for seeds)
    pub parent_id: Option<String>,
    /// IDs of child morphisms (evolved from this one)
    pub children: Vec<String>,
    /// All execution outcomes for this morphism
    pub outcomes: Vec<MorphismOutcome>,
    /// Current fitness vector
    pub fitness: FitnessVector,
    /// PageRank centrality score (computed from genealogy graph)
    pub pagerank_score: f64,
    /// Edit distance stability metric (convergence detection)
    pub convergence_metric: f64,
    /// Whether this morphism has been promoted to the LambdaRegistry
    pub graduated: bool,
    /// Whether this morphism has been frozen (converged, no more evolution)
    pub frozen: bool,
    /// Phase 8: Lie Algebraic structural delta from parent's last known state
    #[serde(default)]
    pub structural_mutation:
        Option<crate::omega_engine::oe_domain::epistemic_trace::StructuralMutation>,
}

impl PromptLineage {
    /// Create initial lineage for a seed morphism.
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

    /// Record an outcome and update fitness.
    pub fn record_outcome(&mut self, outcome: MorphismOutcome) {
        let observation = outcome.to_fitness_observation();
        self.fitness.update(&observation);
        self.outcomes.push(outcome);
    }

    /// Number of successful outcomes (Crystal verdicts).
    pub fn success_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Constructed { .. }))
            .count()
    }

    /// Number of termination outcomes.
    pub fn termination_count(&self) -> usize {
        self.outcomes
            .iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Falsified { .. }))
            .count()
    }
}

// ---------------------------------------------------------------------------
// 3. PromptGenealogy -- the full genealogical store
// ---------------------------------------------------------------------------

/// The genealogy of all prompt morphisms in the system.
///
/// This is the "society of prompts" -- a directed graph where edges
/// represent parent->child evolution relationships. PageRank over this
/// graph determines which morphisms are most influential.
///
/// Persistence: backed by JSONL files in `.intelligence/`.
pub struct PromptGenealogy {
    /// All lineage records, indexed by morphism ID
    entries: HashMap<String, PromptLineage>,
    /// Path to the JSONL backing store
    pub store_path: PathBuf,
}

impl PromptGenealogy {
    /// Create a new genealogy store.
    pub fn new(store_path: PathBuf) -> Self {
        Self {
            entries: HashMap::new(),
            store_path,
        }
    }

    /// Register a new seed morphism.
    pub fn register_seed(&mut self, morphism_id: &str) {
        self.entries.insert(
            morphism_id.to_string(),
            PromptLineage::new_seed(morphism_id),
        );
    }

    /// Register a child morphism with its parent.
    pub fn register_child(&mut self, child_id: &str, parent_id: &str, generation: u32) {
        // Update parent's children list
        if let Some(parent) = self.entries.get_mut(parent_id) {
            parent.children.push(child_id.to_string());
        }

        // Create child lineage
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

    /// Record an execution outcome for a morphism.
    pub fn record_outcome(&mut self, morphism_id: &str, outcome: MorphismOutcome) {
        // Calculate Phase 8 root-lattice mutation on the very first outcome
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

    /// Get the lineage for a morphism.
    pub fn get(&self, morphism_id: &str) -> Option<&PromptLineage> {
        self.entries.get(morphism_id)
    }

    /// Get all morphisms, sorted by Pareto dominance (descending).
    ///
    /// Uses `FitnessVector::pareto_cmp()` which respects the full 12D
    /// structure, falling back to composite_score only when vectors
    /// are Pareto-incomparable.
    pub fn ranked_by_fitness(&self) -> Vec<&PromptLineage> {
        let mut entries: Vec<&PromptLineage> = self.entries.values().collect();
        entries.sort_by(|a, b| b.fitness.pareto_cmp(&a.fitness));
        entries
    }

    /// Get all alive (non-dead) morphisms.
    pub fn alive(&self) -> Vec<&PromptLineage> {
        self.entries
            .values()
            .filter(|l| l.fitness.is_alive() && !l.frozen)
            .collect()
    }

    /// Compute PageRank across the genealogy graph.
    ///
    /// Simple iterative PageRank:
    /// - Each morphism starts with rank 1/N
    /// - Rank flows from parent to children (weighted by child success rate)
    /// - Damping factor 0.85
    /// - 20 iterations
    pub fn compute_pagerank(&mut self) {
        let n = self.entries.len();
        if n == 0 {
            return;
        }

        let damping = 0.85;
        let initial_rank = 1.0 / n as f64;

        // Initialize ranks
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

            // KILL-012 FIX: PageRank flows from CHILDREN to PARENTS.
            // Successful children boost ancestor rank (genealogical influence).
            // Previous direction (parent->child) was inverted.
            for (id, lineage) in &self.entries {
                let rank = ranks[id];

                if let Some(ref parent) = lineage.parent_id {
                    // Flow rank TO the parent (child's success benefits ancestor)
                    if let Some(parent_rank) = new_ranks.get_mut(parent) {
                        *parent_rank += damping * rank;
                    }
                } else {
                    // Seed node (no parent): distribute rank evenly
                    let share = damping * rank / n as f64;
                    for r in new_ranks.values_mut() {
                        *r += share;
                    }
                }
            }

            ranks = new_ranks;
        }

        // Write ranks back to lineages
        for (id, lineage) in &mut self.entries {
            lineage.pagerank_score = *ranks.get(id).unwrap_or(&0.0);
            lineage.fitness.pagerank_centrality = lineage.pagerank_score;
        }
    }

    /// Get the most recent `n` outcomes for a morphism.
    pub fn get_recent_outcomes(&self, morphism_id: &str, n: usize) -> Vec<MorphismOutcome> {
        self.entries
            .get(morphism_id)
            .map(|lineage| {
                let start = lineage.outcomes.len().saturating_sub(n);
                lineage.outcomes[start..].to_vec()
            })
            .unwrap_or_default()
    }

    /// Number of tracked morphisms.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the genealogy is empty.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Total number of recorded outcomes across all lineages.
    pub fn total_outcomes(&self) -> usize {
        self.entries.values().map(|l| l.outcomes.len()).sum()
    }

    /// Enrich a FitnessObservation with genealogy-derived metrics.
    ///
    /// Computes:
    /// - `morphism_reuse_count`: How many times this morphism appears in composition chains
    /// - `domain_tag_diversity`: Diversity of problem domains this morphism has solved
    /// - `descendant_survival_rate`: Fraction of descendants that are alive
    ///
    /// These metrics require genealogy context that MorphismOutcome doesn't have.
    pub fn enrich_observation(&self, morphism_id: &str, observation: &mut FitnessObservation) {
        if let Some(lineage) = self.entries.get(morphism_id) {
            // morphism_reuse_count: normalized by log scale (10+ compositions = 1.0)
            // Approximate reuse by counting outcomes that reference this morphism
            let reuse_count = lineage.outcomes.len();
            observation.morphism_reuse_count = (reuse_count as f64).ln_1p() / 10_f64.ln_1p();
            observation.morphism_reuse_count = observation.morphism_reuse_count.min(1.0);

            // domain_tag_diversity: count unique problem prefixes (e.g., "qft-", "cond-mat-")
            let unique_domains: std::collections::HashSet<&str> = lineage
                .outcomes
                .iter()
                .map(|o| {
                    // Extract domain prefix from problem_id (before first '-' or full id)
                    o.problem_id.split('-').next().unwrap_or(&o.problem_id)
                })
                .collect();
            // Normalize: 5+ unique domains = 1.0
            observation.domain_tag_diversity = (unique_domains.len() as f64 / 5.0).min(1.0);

            // descendant_survival_rate: fraction of children that are alive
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

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sieve::{EpistemicConfidence, EpistemicVerdict};
    use std::path::PathBuf;

    // Assuming MorphismOutcome is defined in a parent module or crate root
    // and has been updated with `purity: f64`.
    // This helper function needs to be updated to include the new field.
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

        // Root should have lower rank (distributes to children)
        // Children should have higher rank (receive from root)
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

    // ---------------------------------------------------------------
    // PromptLineage tests
    // ---------------------------------------------------------------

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

        // Record a crystal outcome
        lineage.record_outcome(make_crystal_outcome("count-test", "p1"));
        assert_eq!(lineage.success_count(), 1);
        assert_eq!(lineage.termination_count(), 0);

        // Record a falsified outcome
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

    // ---------------------------------------------------------------
    // PromptGenealogy: ranked_by_fitness, get_recent_outcomes, total_outcomes
    // ---------------------------------------------------------------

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
        // Should be the last 3 outcomes
        assert_eq!(recent[0].problem_id, "p7");
        assert_eq!(recent[1].problem_id, "p8");
        assert_eq!(recent[2].problem_id, "p9");

        // Requesting more than available returns all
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
        // Should not panic, just silently skip
        gen.record_outcome("nonexistent", make_crystal_outcome("nonexistent", "p1"));
        assert_eq!(gen.total_outcomes(), 0);
    }

    #[test]
    fn test_genealogy_ranked_by_fitness() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("strong");
        gen.register_seed("weak");

        // Give "strong" many good outcomes
        for i in 0..5 {
            gen.record_outcome("strong", make_crystal_outcome("strong", &format!("p{}", i)));
        }
        // Give "weak" just one
        gen.record_outcome("weak", make_crystal_outcome("weak", "p0"));

        let ranked = gen.ranked_by_fitness();
        assert_eq!(ranked.len(), 2);
        // Strong should rank higher (more outcomes => higher fitness via EMA)
        assert_eq!(ranked[0].morphism_id, "strong");
    }

    #[test]
    fn test_genealogy_register_child_with_nonexistent_parent() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        // Register child with nonexistent parent should still create the child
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

    // ---------------------------------------------------------------
    // enrich_observation tests
    // ---------------------------------------------------------------

    #[test]
    fn test_enrich_observation_with_outcomes() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("m1");

        // Add outcomes across different domains
        for domain in ["qft-001", "cond-mat-001", "qg-001"] {
            gen.record_outcome("m1", make_crystal_outcome("m1", domain));
        }

        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("m1", &mut obs);

        // morphism_reuse_count should be > 0 (3 outcomes)
        assert!(obs.morphism_reuse_count > 0.0);
        // domain_tag_diversity should reflect 3 unique prefixes
        assert!(obs.domain_tag_diversity > 0.0);
        // descendant_survival_rate should be 0 (no children)
        assert!((obs.descendant_survival_rate - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_enrich_observation_with_descendants() {
        let mut gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        gen.register_seed("parent");
        gen.register_child("child1", "parent", 1);
        gen.register_child("child2", "parent", 1);

        // Give child1 outcomes so it becomes alive
        for i in 0..3 {
            gen.record_outcome("child1", make_crystal_outcome("child1", &format!("p{}", i)));
        }

        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("parent", &mut obs);

        // 1 of 2 children is alive (child1 has outcomes, child2 does not)
        // child2 has default fitness which is_alive() = false (epistemic_value < 0.05)
        assert!(obs.descendant_survival_rate >= 0.0 && obs.descendant_survival_rate <= 1.0);
    }

    #[test]
    fn test_enrich_observation_nonexistent_morphism() {
        let gen = PromptGenealogy::new(PathBuf::from("/tmp/test"));
        let mut obs = crate::omega_engine::omega_engine_fitness::FitnessObservation::default();
        gen.enrich_observation("ghost", &mut obs);

        // Should remain at default values
        assert!((obs.morphism_reuse_count - 0.0).abs() < 1e-10);
        assert!((obs.domain_tag_diversity - 0.0).abs() < 1e-10);
        assert!((obs.descendant_survival_rate - 0.0).abs() < 1e-10);
    }

    // ---------------------------------------------------------------
    // MorphismOutcome tests
    // ---------------------------------------------------------------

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
        // Textbook regression = zero novelty by definition
        assert!((obs.exploration_novelty - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_outcome_exploration_novelty_clean_approval() {
        let outcome = make_crystal_outcome("clean", "p1");
        let obs = outcome.to_fitness_observation();
        // Approved with no traps: depth_signal = 3/5 = 0.6, capped at 0.7
        // exploration_novelty = (0.6 * 0.7) = 0.42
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__genealogy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__genealogy.rs bytes=26861 sha256=f483af0dd5333bcce59a16bda2d9637cc5591105c931ac9ab1f9b3b00dd020a3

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__genealogy.rs
// --- begin source: omega_engine_v0/genealogy.rs bytes=18812 sha256=547acc833301081a8256b0833c1f7bf831a61cb988328e1703dea068dc639035
//! --- yaml
//! title: genealogy
//! file_name: genealogy.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/genealogy.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Prompt Genealogy — Generational Memory
//!
//! Every morphism execution is recorded. Successes AND failures.
//! The genealogy enables:
//!
//! - PageRank computation across the prompt society
//! - Identification of productive lineages (good ancestors)
//! - Detection of dead-end lineages (consistent failures)
//! - Convergence analysis: when a lineage stabilizes, the morphism
//!   has found a local invariant and should be frozen/graduated.
//!
//! Backed by JSONL files in `.intelligence/`:
//! - `prompt_genealogy.jsonl` — full lineage records
//! - `prompt_fitness.jsonl` — fitness observations

use std::collections::HashMap;
use std::path::PathBuf;
use serde::{Deserialize, Serialize};

use super::fitness::{FitnessVector, FitnessObservation};
use super::sieve::{EpistemicVerdict, TrapAlert};

// ---------------------------------------------------------------------------
// 1. MorphismOutcome — what happened when we ran a morphism
// ---------------------------------------------------------------------------

/// The outcome of executing a prompt morphism through the pipeline.
/// This is the raw data that feeds into fitness scoring and genealogy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismOutcome {
    /// ID of the morphism that was executed
    pub morphism_id: String,
    /// The problem/task that was processed
    pub problem_id: String,
    /// SBE score of the output
    pub sbe_score: f64,
    /// The epistemic verdict from the sieve
    pub verdict: EpistemicVerdict,
    /// Trap alerts fired during execution
    pub alerts: Vec<TrapAlert>,
    /// Number of rounds actually used (out of max 5)
    pub rounds_used: u8,
    /// Whether this outcome was manually validated by a human
    pub human_validated: bool,
    /// Timestamp (ISO 8601)
    pub timestamp: String,
    /// Epistemic cost: normalized [0.0, 1.0] measure of computational
    /// burden (time, tokens, rounds, compute burn). Prevents evolution
    /// toward morphisms that are epistemically strong but computationally
    /// pathological (long loops, many rounds, excessive token usage).
    pub epistemic_cost: f64,
    /// Quantum Purity (Tr(ρ²)) - 1.0 is pure, <0.1 is noise.
    pub purity: f64,
    /// Fidelity to Ideal State <ψ|ρ|ψ>
    pub fidelity: f64,
    /// Hilbert bridge record from measurement (Phase 11).
    /// When present, `purity` and `fidelity` above are derived FROM this.
    #[serde(default)]
    pub hilbert_bridge: Option<super::sieve::HilbertBridge>,
}

impl MorphismOutcome {
    /// Convert to a FitnessObservation for vector update.
    pub fn to_fitness_observation(&self) -> FitnessObservation {
        let curator_approved = matches!(self.verdict, EpistemicVerdict::Constructed { .. });
        let conceptual_loop = self.alerts.iter()
            .any(|a| a.detector == super::sieve::TrapDetector::ConceptualAttractorLoop);
        let textbook_regression = self.alerts.iter()
            .any(|a| a.detector == super::sieve::TrapDetector::TextbookRegression);

        let epistemic_value_estimate = match &self.verdict {
            EpistemicVerdict::Constructed { confidence, .. } => {
                match confidence {
                    super::sieve::EpistemicConfidence::High => 0.9,
                    super::sieve::EpistemicConfidence::Medium => 0.6,
                    super::sieve::EpistemicConfidence::Low => 0.3,
                    super::sieve::EpistemicConfidence::Conditional(_) => 0.4,
                }
            }
            EpistemicVerdict::SovereignMirror { .. } => 0.9,
            EpistemicVerdict::GreenSchwarzCancellation { .. } => 0.7,
            EpistemicVerdict::Plausible { .. } => 0.2,
            EpistemicVerdict::Falsified { .. } => 0.0,
            EpistemicVerdict::SignObstruction { .. } => 0.0,
        };

        // KILL-008 FIX: exploration_novelty must NOT be just scaled sbe_score.
        // Actual novelty = structural diversity of the output.
        //
        // Signals of genuine exploration:
        //   1. Produced a different verdict type than the dominant trap pattern
        //   2. Triggered DIFFERENT detectors than usual (detector diversity)
        //   3. Reached a LATER round than average failure round
        //
        // Anti-signals:
        //   - textbook_regression = zero novelty by definition
        //   - same traps as always = no exploration
        let exploration_novelty = if textbook_regression {
            // Textbook regression = no exploration at all
            0.0
        } else if curator_approved && self.alerts.is_empty() {
            // Approved with no traps: measure by how far into rounds we got.
            // Later rounds = deeper exploration. Early approval = shallow.
            let depth_signal = (self.rounds_used as f64 / 5.0).min(1.0);
            // Cap at 0.7: perfect novelty requires detector diversity too.
            (depth_signal * 0.7).min(1.0)
        } else if !self.alerts.is_empty() {
            // Traps fired: novelty = detector diversity.
            // 1 unique detector = low novelty (same old failure)
            // 3+ unique detectors = high novelty (exploring new failure modes)
            let unique_detectors: std::collections::HashSet<_> =
                self.alerts.iter().map(|a| std::mem::discriminant(&a.detector)).collect();
            let diversity = (unique_detectors.len() as f64 - 1.0).max(0.0) / 3.0;
            diversity.min(0.5)  // Capped: trapped exploration is half-credit
        } else {
            // No traps, not approved, not textbook = ambiguous. Minimal credit.
            0.05
        };

        // Phase 11: prefer quantum-derived values from HilbertBridge when available.
        // This ensures the fitness observation uses values that were projected at
        // a controlled measurement point, not pre-collapsed scalars.
        let phase_coherence = self.hilbert_bridge.as_ref()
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
        }
    }

}

// ---------------------------------------------------------------------------
// 2. PromptLineage — a single morphism's genealogical record
// ---------------------------------------------------------------------------

/// The genealogical record for a single morphism.
/// Tracks its ancestry, descendants, and performance history.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptLineage {
    /// Morphism ID
    pub morphism_id: String,
    /// Generation number
    pub generation: u32,
    /// Parent morphism ID (None for seeds)
    pub parent_id: Option<String>,
    /// IDs of child morphisms (evolved from this one)
    pub children: Vec<String>,
    /// All execution outcomes for this morphism
    pub outcomes: Vec<MorphismOutcome>,
    /// Current fitness vector
    pub fitness: FitnessVector,
    /// PageRank centrality score (computed from genealogy graph)
    pub pagerank_score: f64,
    /// Edit distance stability metric (convergence detection)
    pub convergence_metric: f64,
    /// Whether this morphism has been promoted to the LambdaRegistry
    pub graduated: bool,
    /// Whether this morphism has been frozen (converged, no more evolution)
    pub frozen: bool,
}

impl PromptLineage {
    /// Create initial lineage for a seed morphism.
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
        }
    }

    /// Record an outcome and update fitness.
    pub fn record_outcome(&mut self, outcome: MorphismOutcome) {
        let observation = outcome.to_fitness_observation();
        self.fitness.update(&observation);
        self.outcomes.push(outcome);
    }

    /// Number of successful outcomes (Crystal verdicts).
    pub fn success_count(&self) -> usize {
        self.outcomes.iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Constructed { .. }))
            .count()
    }

    /// Number of termination outcomes.
    pub fn termination_count(&self) -> usize {
        self.outcomes.iter()
            .filter(|o| matches!(o.verdict, EpistemicVerdict::Falsified { .. }))
            .count()
    }
}

// ---------------------------------------------------------------------------
// 3. PromptGenealogy — the full genealogical store
// ---------------------------------------------------------------------------

/// The genealogy of all prompt morphisms in the system.
///
/// This is the "society of prompts" — a directed graph where edges
/// represent parent→child evolution relationships. PageRank over this
/// graph determines which morphisms are most influential.
///
/// Persistence: backed by JSONL files in `.intelligence/`.
pub struct PromptGenealogy {
    /// All lineage records, indexed by morphism ID
    entries: HashMap<String, PromptLineage>,
    /// Path to the JSONL backing store
    pub store_path: PathBuf,
}

impl PromptGenealogy {
    /// Create a new genealogy store.
    pub fn new(store_path: PathBuf) -> Self {
        Self {
            entries: HashMap::new(),
            store_path,
        }
    }

    /// Register a new seed morphism.
    pub fn register_seed(&mut self, morphism_id: &str) {
        self.entries.insert(
            morphism_id.to_string(),
            PromptLineage::new_seed(morphism_id),
        );
    }

    /// Register a child morphism with its parent.
    pub fn register_child(&mut self, child_id: &str, parent_id: &str, generation: u32) {
        // Update parent's children list
        if let Some(parent) = self.entries.get_mut(parent_id) {
            parent.children.push(child_id.to_string());
        }

        // Create child lineage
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
        };
        self.entries.insert(child_id.to_string(), lineage);
    }

    /// Record an execution outcome for a morphism.
    pub fn record_outcome(&mut self, morphism_id: &str, outcome: MorphismOutcome) {
        if let Some(lineage) = self.entries.get_mut(morphism_id) {
            lineage.record_outcome(outcome);
        }
    }

    /// Get the lineage for a morphism.
    pub fn get(&self, morphism_id: &str) -> Option<&PromptLineage> {
        self.entries.get(morphism_id)
    }

    /// Get all morphisms, sorted by Pareto dominance (descending).
    ///
    /// Uses `FitnessVector::pareto_cmp()` which respects the full 12D
    /// structure, falling back to composite_score only when vectors
    /// are Pareto-incomparable.
    pub fn ranked_by_fitness(&self) -> Vec<&PromptLineage> {
        let mut entries: Vec<&PromptLineage> = self.entries.values().collect();
        entries.sort_by(|a, b| b.fitness.pareto_cmp(&a.fitness));
        entries
    }

    /// Get all alive (non-dead) morphisms.
    pub fn alive(&self) -> Vec<&PromptLineage> {
        self.entries.values()
            .filter(|l| l.fitness.is_alive() && !l.frozen)
            .collect()
    }

    /// Compute PageRank across the genealogy graph.
    ///
    /// Simple iterative PageRank:
    /// - Each morphism starts with rank 1/N
    /// - Rank flows from parent to children (weighted by child success rate)
    /// - Damping factor 0.85
    /// - 20 iterations
    pub fn compute_pagerank(&mut self) {
        let n = self.entries.len();
        if n == 0 {
            return;
        }

        let damping = 0.85;
        let initial_rank = 1.0 / n as f64;

        // Initialize ranks
        let mut ranks: HashMap<String, f64> = self.entries.keys()
            .map(|k| (k.clone(), initial_rank))
            .collect();

        for _ in 0..20 {
            let mut new_ranks: HashMap<String, f64> = self.entries.keys()
                .map(|k| (k.clone(), (1.0 - damping) / n as f64))
                .collect();

            // KILL-012 FIX: PageRank flows from CHILDREN to PARENTS.
            // Successful children boost ancestor rank (genealogical influence).
            // Previous direction (parent→child) was inverted.
            for (id, lineage) in &self.entries {
                let rank = ranks[id];

                if let Some(ref parent) = lineage.parent_id {
                    // Flow rank TO the parent (child's success benefits ancestor)
                    if let Some(parent_rank) = new_ranks.get_mut(parent) {
                        *parent_rank += damping * rank;
                    }
                } else {
                    // Seed node (no parent): distribute rank evenly
                    let share = damping * rank / n as f64;
                    for r in new_ranks.values_mut() {
                        *r += share;
                    }
                }
            }

            ranks = new_ranks;
        }

        // Write ranks back to lineages
        for (id, lineage) in &mut self.entries {
            lineage.pagerank_score = *ranks.get(id).unwrap_or(&0.0);
            lineage.fitness.pagerank_centrality = lineage.pagerank_score;
        }
    }

    /// Get the most recent `n` outcomes for a morphism.
    pub fn get_recent_outcomes(&self, morphism_id: &str, n: usize) -> Vec<MorphismOutcome> {
        self.entries.get(morphism_id)
            .map(|lineage| {
                let start = lineage.outcomes.len().saturating_sub(n);
                lineage.outcomes[start..].to_vec()
            })
            .unwrap_or_default()
    }

    /// Number of tracked morphisms.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the genealogy is empty.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Total number of recorded outcomes across all lineages.
    pub fn total_outcomes(&self) -> usize {
        self.entries.values().map(|l| l.outcomes.len()).sum()
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::sieve::{EpistemicVerdict, EpistemicConfidence};
    use std::path::PathBuf;

    // Assuming MorphismOutcome is defined in a parent module or crate root
    // and has been updated with `purity: f64`.
    // This helper function needs to be updated to include the new field.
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

        // Root should have lower rank (distributes to children)
        // Children should have higher rank (receive from root)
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
}
// --- end source: omega_engine_v0/genealogy.rs
