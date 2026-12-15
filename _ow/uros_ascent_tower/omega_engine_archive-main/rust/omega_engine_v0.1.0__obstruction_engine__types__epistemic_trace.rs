use serde::{Deserialize, Serialize};
use crate::obstruction_engine::omega_engine_genealogy::MorphismOutcome;
use crate::obstruction_engine::omega_engine_sieve::TrapDetector;
pub type FailurePattern = TrapDetector;
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometrySnapshot {
    pub morphism_type: String,
    pub prompt_class: String,
    pub entropy: f64,
    pub coherence: f64,
    pub decidability: f64,
    pub cost: f64,
    pub novelty: f64,
    #[serde(default)]
    pub intent_clarity: f64,
    #[serde(default)]
    pub hostility: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometryVector {
    pub v: [f64; 7],
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralMutation {
    pub delta: [f64; 7],
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CategoricalSignatureSnapshot {
    pub domain: String,
    pub operation: String,
    pub tier: u32,
    #[serde(default)]
    pub enrichment: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveSnapshot {
    pub coherence: f64,
    pub entropy: f64,
    pub symmetry_group: String,
    #[serde(default)]
    pub quantum_state: Option<crate::obstruction_engine::policies::quantum_state::QuantumState>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EpistemicTrace {
    pub morphism_id: String,
    pub problem_id: String,
    pub generation: u32,
    pub timestamp: String,
    pub geometry: PromptGeometrySnapshot,
    pub signature: CategoricalSignatureSnapshot,
    pub outcome: MorphismOutcome,
    #[serde(default)]
    pub quantum_state: Option<CognitiveSnapshot>,
    #[serde(default)]
    pub canonical_content: Option<String>,
    #[serde(default)]
    pub rounds: Vec<RoundTrace>,
    #[serde(default, rename = "phases")]
    pub raw_phases: Vec<PhaseLog>,
    #[serde(default)]
    pub ensemble_dynamics: Option<EnsembleDynamics>,
    #[serde(default)]
    pub failure_patterns: Vec<FailurePattern>,
    #[serde(default)]
    pub poison_phrases: Vec<String>,
    #[serde(default)]
    pub abstraction_drift_score: f64,
    #[serde(default)]
    pub semantic_fingerprint: Option<TraceFingerprint>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseLog {
    pub iteration: u8,
    pub round_label: String,
    pub phase: String,
    pub agent: String,
    pub output_summary: String,
    #[serde(default)]
    pub flags: std::collections::HashMap<String, bool>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnsembleDynamics {
    pub monkey_divergence_score: f64,
    pub jester_critique_density: f64,
    pub sentinel_rejection_flags: u32,
    pub convergence_round: Option<u8>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundTrace {
    pub round_number: u8,
    pub phase_label: String,
    #[serde(default)]
    pub round_label: String,
    pub key_claims: Vec<String>,
    pub assumptions_introduced: Vec<String>,
    pub invariants_proposed: Vec<String>,
    pub tests_suggested: Vec<String>,
    #[serde(default)]
    pub assumption_causality_graph: Vec<AssumptionTrace>,
    #[serde(default)]
    pub competing_hypotheses: Vec<HypothesisTrace>,
    #[serde(default)]
    pub dominant_path_index: Option<usize>,
    pub abstraction_level: f64,
    pub novelty_score: f64,
    pub constraint_density: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisTrace {
    pub formulation: String,
    pub supporting_claims: Vec<String>,
    #[serde(default)]
    pub constructor_tasks: Vec<ConstructorTask>,
    pub divergence_score: f64,
    pub viability_estimate: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExactThermodynamicBoundary {
    pub task_name: String,
    pub forward_possible: bool,
    pub transpose_possible: bool,
    pub irreversibility_gap: bool,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstructorTask {
    pub description: String,
    pub is_possible: bool,
    #[serde(default)]
    pub topological_boundary: Option<ExactThermodynamicBoundary>,
    #[serde(default)]
    pub governing_invariant: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssumptionTrace {
    pub formulation: String,
    pub origin_round: u8,
    #[serde(default)]
    pub dependency_chain: Vec<String>,
    #[serde(default)]
    pub failure_link: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceFingerprint {
    pub attractor_signature: Vec<String>,
    pub loop_probability: f64,
    pub orthodoxy_regression_score: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisSuperposition {
    pub hypotheses: Vec<Hypothesis>,
    pub coherence: f64,
    pub decoherence_log: Vec<CognitiveDecoherenceEvent>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Hypothesis {
    pub id: String,
    pub claim: String,
    pub confidence: f64,
    pub evidence_for: Vec<String>,
    pub evidence_against: Vec<String>,
    #[serde(default)]
    pub trace: Option<EpistemicTrace>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveDecoherenceEvent {
    pub round: u8,
    pub evidence: String,
    pub new_dominant: Option<String>,
    pub lost_hypotheses: Vec<String>,
    pub was_justified: bool,
    pub coherence_before: f64,
    pub coherence_after: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapSignature {
    pub dominant_trap: TrapDetector,
    pub frequency: f64,
    pub average_round_of_failure: f64,
    pub lineage_span: usize,
    pub cost_burden: f64,
    pub detector_profile: Vec<TrapDetector>,
    pub evidence_samples: Vec<String>,
}
use crate::obstruction_engine::adapters::mcts_forge::PhysicalInvariant;
use crate::obstruction_engine::{AffineResourceCost, CohomologicalObstruction};
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphismConstraint {
    pub target_signature: TrapSignature,
    #[serde(default)]
    pub forbidden_topology: Vec<CohomologicalObstruction>,
    #[serde(default)]
    pub minimum_resource_burn: Option<AffineResourceCost>,
    #[serde(default)]
    pub enforced_invariants: Vec<PhysicalInvariant>,
    #[serde(default)]
    pub round_protocol_override: Option<u8>,
    #[serde(default)]
    pub additional_detectors: Vec<TrapDetector>,
    #[serde(default)]
    pub mandatory_outputs: Vec<String>,
    #[serde(default)]
    pub solution_shape_override: Option<String>,
    #[serde(default)]
    pub intent_override: Option<String>,
    #[serde(default)]
    pub target_dimension: Option<usize>,
    #[serde(default)]
    pub constraint_type: Option<ConstraintType>,
    #[serde(default)]
    pub strength: Option<f64>,
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum ConstraintType {
    ProjectOut,
    Restrain,
    Enforce,
}
