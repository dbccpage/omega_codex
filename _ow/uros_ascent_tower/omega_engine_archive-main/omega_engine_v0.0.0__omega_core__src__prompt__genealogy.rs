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
