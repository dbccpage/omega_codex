// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__epistemic_trace.rs bytes=74312 sha256=06f79d58db7055703cc68835fed609acbe57f935b49e1b0ab7163c2eb9969a57
//! --- yaml
//! title: trace
//! file_name: trace.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/trace.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 734521daec21375e5aabf2775b88d5088c112561ecc11826a8e3d7f2c27dbdb2
//! version: 2
//! ---
//! # Epistemic Trace — The Missing Join Table
//!
//! This module provides the `EpistemicTrace`: the unified record that links
//! Rust forensics (TrapAlert, EpistemicVerdict, MorphismOutcome) with
//! Python-side geometry (PromptGeometry, CategoricalSignature, SBE state).
//!
//! **Why this exists:**
//! Before this module, Rust knew WHAT went wrong (traps, evidence, rounds)
//! but not WHAT the prompt looked like (geometry, IR). Python knew the prompt
//! geometry but not the trap evidence (reduced to "high"/"low" string).
//! Anti-morphism synthesis quality requires both in the same record.
//!
//! **The Immune System Types:**
//! `TrapSignature` aggregates raw failures → stable epistemic pathology.
//! `AntiMorphismConstraint` encodes deterministic escape strategies (NOT
//! LLM-generated narratives — structural constraint mutations).

use serde::{Deserialize, Serialize};

use crate::omega_engine::omega_engine_genealogy::MorphismOutcome;
use crate::omega_engine::omega_engine_sieve::TrapDetector;

pub type FailurePattern = TrapDetector;

// ---------------------------------------------------------------------------
// 1. Geometry & Signature Snapshots (captured at execution time)
// ---------------------------------------------------------------------------

/// Snapshot of the PromptGeometry at the time of morphism execution.
/// Captured from Python's `perceive()` output and frozen for forensic use.
///
/// This is NOT the live geometry — it's the geometry the system SAW
/// when it made the decision. Later analysis uses this to compute deltas.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometrySnapshot {
    /// Morphism type (Compute, Generate, Transform, Verify, etc.)
    pub morphism_type: String,
    /// Prompt class (Simple, Compound, Adversarial, etc.)
    pub prompt_class: String,
    /// Entropy of the input [0.0, 1.0] — 0 = crystal clear, 1 = noise
    pub entropy: f64,
    /// Coherence score from SBE [0.0, 1.0]
    pub coherence: f64,
    /// Decidability: can the system determine truth? [0.0, 1.0]
    pub decidability: f64,
    /// Cost estimate of processing [0.0, 1.0]
    pub cost: f64,
    /// How novel this prompt is relative to known patterns [0.0, 1.0]
    pub novelty: f64,
    /// Intent clarity: how unambiguous the request is [0.0, 1.0]
    #[serde(default)]
    pub intent_clarity: f64,
    /// Hostility score [0.0, 1.0]
    #[serde(default)]
    pub hostility: f64,
}

// ---------------------------------------------------------------------------
// 1b. Lie Algebraic Symmetry Tracking (Phase 8)
// ---------------------------------------------------------------------------

/// Continuous mathematical vector representation of the PromptGeometry.
/// Enables calculation of root-lattice symmetries (Lie Algebra \Delta v steps)
/// across generational architectural mutations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometryVector {
    /// 7D state vector: [entropy, coherence, decidability, cost, novelty, intent_clarity, hostility]
    pub v: [f64; 7],
}

impl PromptGeometryVector {
    pub fn from_snapshot(snap: &PromptGeometrySnapshot) -> Self {
        Self {
            v: [
                snap.entropy,
                snap.coherence,
                snap.decidability,
                snap.cost,
                snap.novelty,
                snap.intent_clarity,
                snap.hostility,
            ],
        }
    }

    /// Calculate the mathematical Structural Mutation \Delta v between self (child) and parent.
    /// \Delta v = v_{child} - v_{parent}
    pub fn delta(&self, parent: &PromptGeometryVector) -> StructuralMutation {
        StructuralMutation {
            delta: [
                self.v[0] - parent.v[0],
                self.v[1] - parent.v[1],
                self.v[2] - parent.v[2],
                self.v[3] - parent.v[3],
                self.v[4] - parent.v[4],
                self.v[5] - parent.v[5],
                self.v[6] - parent.v[6],
            ],
        }
    }
}

/// A deterministic translation vector representing the mathematical mutation
/// between two architectural states. This tracks the generators of the Lie Algebra.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralMutation {
    pub delta: [f64; 7],
}

// ---------------------------------------------------------------------------
// 1c. Geometry & Signature Snapshots (captured at execution time)
// ---------------------------------------------------------------------------

/// Snapshot of the CategoricalSignature at execution time.
/// Captures domain routing decisions for forensic analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CategoricalSignatureSnapshot {
    /// Domain (e.g., "quantum_mechanics", "category_theory")
    pub domain: String,
    /// Operation type (e.g., "derive", "verify", "compute")
    pub operation: String,
    /// Tier that was selected for execution
    pub tier: u32,
    /// Enrichment metadata (optional domain-specific fields)
    #[serde(default)]
    pub enrichment: Option<String>,
}

/// Snapshot of the SBE CognitiveState measurements.
///
/// Phase 11 upgrade: optionally carries the full `CognitiveState` (density matrix)
/// instead of just scalar projections. When `quantum_state` is `Some`, the scalar
/// fields (`coherence`, `entropy`) are derived from it. When `None`, the scalar
/// fields are primary (legacy/classical mode).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveSnapshot {
    /// Inner-product coherence [0.0, 1.0]
    pub coherence: f64,
    /// Shannon/Von Neumann entropy >= 0 (bits)
    pub entropy: f64,
    /// Detected symmetry group label
    pub symmetry_group: String,
    /// The full quantum cognitive state (Phase 11).
    /// When present, `coherence` and `entropy` are derived from this.
    #[serde(default)]
    pub quantum_state: Option<crate::omega_engine::omega_engine_quantum::CognitiveState>,
}

impl CognitiveSnapshot {
    /// Create a classical snapshot (no density matrix).
    pub fn classical(coherence: f64, entropy: f64, symmetry_group: String) -> Self {
        Self {
            coherence,
            entropy,
            symmetry_group,
            quantum_state: None,
        }
    }

    /// Create a quantum snapshot from a CognitiveState.
    /// Scalars are derived from the density matrix.
    pub fn quantum(
        state: crate::omega_engine::omega_engine_quantum::CognitiveState,
        symmetry_group: String,
    ) -> Self {
        Self {
            coherence: state.purity, // Purity ≈ coherence for prompt states
            entropy: state.entropy,
            symmetry_group,
            quantum_state: Some(state),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. EpistemicTrace — The Complete Forensic Record
// ---------------------------------------------------------------------------

/// The complete epistemic trace for one morphism execution.
///
/// This is the substrate for anti-morphism synthesis. It co-locates:
/// - Prompt geometry (HOW the input was perceived)
/// - Categorical signature (HOW it was routed)
/// - Morphism outcome (WHAT happened — traps, verdict, SBE score)
/// - Cognitive state (HOW the output measured in Hilbert space)
/// - Canonical content (THE ACTUAL PROMPT TEXT)
///
/// Without this join table, anti-morphism synthesis operates on
/// surface prompt strings instead of geometry + IR deltas —
/// orders of magnitude less effective.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EpistemicTrace {
    // -- Identity --
    /// Morphism that was executed
    pub morphism_id: String,
    /// Problem that was processed
    pub problem_id: String,
    /// Generation of the morphism at execution time
    pub generation: u32,
    /// ISO 8601 timestamp
    pub timestamp: String,

    // -- Context snapshots (captured at execution time) --
    /// How the prompt was perceived by the geometry layer
    pub geometry: PromptGeometrySnapshot,
    /// How the prompt was categorically routed
    pub signature: CategoricalSignatureSnapshot,
    /// The complete outcome (traps, verdict, SBE, cost)
    pub outcome: MorphismOutcome,
    /// SBE Hilbert-space measurement (if available)
    #[serde(default)]
    pub cognitive_state: Option<CognitiveSnapshot>,
    /// The actual prompt text at execution time
    /// The actual prompt text at execution time
    #[serde(default)]
    pub canonical_content: Option<String>,

    // -- Cognitive Trajectory (The Semantic Trace) --
    /// Structured round-by-round cognitive state (Distilled)
    #[serde(default)]
    pub rounds: Vec<RoundTrace>,

    /// Raw execution phases (Received from Python Shim)
    #[serde(default, rename = "phases")]
    pub raw_phases: Vec<PhaseLog>,

    /// Ensemble dynamics metrics
    #[serde(default)]
    pub ensemble_dynamics: Option<EnsembleDynamics>,

    /// Recognized failure patterns (TrapDetectors) that triggered
    #[serde(default)]
    pub failure_patterns: Vec<FailurePattern>,

    /// Extracted semantic artifacts (immune gold)
    #[serde(default)]
    pub poison_phrases: Vec<String>,

    /// Abstraction drift score [0.0, 1.0] (Measure of concept inflation)
    #[serde(default)]
    pub abstraction_drift_score: f64,

    /// Compression layer for long-term storage
    #[serde(default)]
    pub semantic_fingerprint: Option<TraceFingerprint>,
}

/// A raw execution phase log from the Python runtime.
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

/// Metrics measuring the interaction quality between ensemble agents.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnsembleDynamics {
    pub monkey_divergence_score: f64,
    pub jester_critique_density: f64,
    pub sentinel_rejection_flags: u32,
    pub convergence_round: Option<u8>,
}

/// A structured record of a single round's cognitive state.
/// This is NOT just the raw tokens, but the extracted semantic moves.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundTrace {
    pub round_number: u8,
    // pub phase: RoundPhase,
    pub phase_label: String,

    /// Explicit label from Python (e.g. "Manifold Identification")
    #[serde(default)]
    pub round_label: String,

    // Extracted Semantic Features
    pub key_claims: Vec<String>,
    pub assumptions_introduced: Vec<String>, // Legacy simple extraction
    pub invariants_proposed: Vec<String>,
    pub tests_suggested: Vec<String>,

    /// Deep causal tracking of assumptions (Assumption Causality Graph)
    #[serde(default)]
    pub assumption_causality_graph: Vec<AssumptionTrace>,

    // Uncollapsed Divergent Epistemic Trajectories
    #[serde(default)]
    pub competing_hypotheses: Vec<HypothesisTrace>,
    #[serde(default)]
    pub dominant_path_index: Option<usize>,

    // Drift & Quality Metrics
    pub abstraction_level: f64,
    pub novelty_score: f64,
    pub constraint_density: f64,
}

/// A structured record tracking one variant of a hypothesis during a round
/// before measurement/collapse forces the selection of a dominant path.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisTrace {
    pub formulation: String,
    pub supporting_claims: Vec<String>,

    /// Constructor Theory: Counterfactuals defining physics by what is Possible vs Impossible
    #[serde(default)]
    pub constructor_tasks: Vec<ConstructorTask>,

    pub divergence_score: f64,
    pub viability_estimate: f64,
}

/// Exact Thermodynamic Boundary as formulated by Constructor Theory.
/// Used to enforce macroscopic irreversibility without relying on probabilities,
/// entropy, or statistical coarse-graining.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExactThermodynamicBoundary {
    pub task_name: String,
    pub forward_possible: bool,
    pub transpose_possible: bool,
    pub irreversibility_gap: bool,
}

/// A Constructor Theory Task (Deutsch, Marletto).
/// Instead of focusing on dynamical equations, physics is structurally defined
/// by what tasks are physically possible or impossible under specific invariants.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstructorTask {
    pub description: String,
    pub is_possible: bool,
    /// Exact constructor-based macroscopic task definition that bypasses probabilities
    #[serde(default)]
    pub topological_boundary: Option<ExactThermodynamicBoundary>,
    /// The specific invariant or topological boundary governing this counterfactual
    #[serde(default)]
    pub governing_invariant: Option<String>,
}

/// Tracks the origin and cascading failures of assumptions across multiple rounds.
/// This prevents naive "Textbook Regression" traps by preserving the causality graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssumptionTrace {
    pub formulation: String,
    pub origin_round: u8,
    /// Other assumptions or key claims this assumption explicitly depends on
    #[serde(default)]
    pub dependency_chain: Vec<String>,
    /// The specific trap, contradiction, or collapse metric triggered by this assumption
    #[serde(default)]
    pub failure_link: Option<String>,
}

/// A compressed semantic signature of the full trace.
/// Used for O(1) matching against known attractor basins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceFingerprint {
    pub attractor_signature: Vec<String>, // Recurring semantic motifs
    pub loop_probability: f64,
    pub orthodoxy_regression_score: f64,
}

// ---------------------------------------------------------------------------
// 2b. Hypothesis Superposition (Audit Layer 2)
// ---------------------------------------------------------------------------

/// Maintains competing hypotheses in superposition during morphism execution.
///
/// From the audit: "In frontier physics, premature collapse is epistemic death.
/// The superposition of competing claims is where the real research lives."
///
/// This type tracks ALL active hypotheses, their relative weights, and any
/// decoherence events that eliminated or promoted a hypothesis. The key
/// invariant: coherence should NOT drop without justified new evidence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisSuperposition {
    /// Active hypotheses during this morphism execution.
    pub hypotheses: Vec<Hypothesis>,
    /// Superposition coherence [0.0, 1.0].
    /// 1.0 = all hypotheses equally weighted (maximum uncertainty).
    /// 0.0 = single hypothesis dominant (collapsed).
    pub coherence: f64,
    /// Decoherence events observed during execution.
    pub decoherence_log: Vec<CognitiveDecoherenceEvent>,
}

/// A single hypothesis in the superposition.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Hypothesis {
    /// Unique identifier within this superposition.
    pub id: String,
    /// The claim (e.g., "FSP is NP-hard", "FSP admits quasi-poly approximation").
    pub claim: String,
    /// Prior confidence [0.0, 1.0] — weight in the superposition.
    pub confidence: f64,
    /// Evidence supporting this hypothesis.
    pub evidence_for: Vec<String>,
    /// Evidence against this hypothesis.
    pub evidence_against: Vec<String>,
    /// The geometric trace of how this hypothesis is being reasoned about.
    #[serde(default)]
    pub trace: Option<EpistemicTrace>,
}

/// A decoherence event: the moment a hypothesis was eliminated or promoted
/// without sufficient justification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveDecoherenceEvent {
    /// Which round this occurred in.
    pub round: u8,
    /// What evidence (if any) triggered the collapse.
    pub evidence: String,
    /// Which hypothesis became dominant after collapse.
    pub new_dominant: Option<String>,
    /// Which hypotheses were lost/eliminated.
    pub lost_hypotheses: Vec<String>,
    /// Was the collapse justified by new evidence?
    /// false = premature decoherence (trap should fire).
    pub was_justified: bool,
    /// Coherence before this event.
    pub coherence_before: f64,
    /// Coherence after this event.
    pub coherence_after: f64,
}

impl HypothesisSuperposition {
    /// Create a new superposition with initial hypotheses.
    pub fn new(hypotheses: Vec<Hypothesis>) -> Self {
        let n = hypotheses.len() as f64;
        let coherence = if n > 1.0 { 1.0 } else { 0.0 };
        Self {
            hypotheses,
            coherence,
            decoherence_log: Vec::new(),
        }
    }

    /// Empty superposition (no hypotheses tracked).
    pub fn empty() -> Self {
        Self {
            hypotheses: Vec::new(),
            coherence: 0.0,
            decoherence_log: Vec::new(),
        }
    }

    /// Recompute coherence from hypothesis weights.
    /// Uses normalized entropy: H = -Σ p_i ln(p_i) / ln(N).
    /// 1.0 when all equal, 0.0 when one dominates.
    pub fn recompute_coherence(&mut self) {
        let n = self.hypotheses.len();
        if n <= 1 {
            self.coherence = 0.0;
            return;
        }
        let total: f64 = self.hypotheses.iter().map(|h| h.confidence).sum();
        if total < 1e-12 {
            self.coherence = 0.0;
            return;
        }
        let mut entropy = 0.0;
        for h in &self.hypotheses {
            let p = h.confidence / total;
            if p > 1e-12 {
                entropy -= p * p.ln();
            }
        }
        self.coherence = entropy / (n as f64).ln();
    }

    /// Record a decoherence event and update coherence.
    pub fn record_decoherence(&mut self, event: CognitiveDecoherenceEvent) {
        self.coherence = event.coherence_after;
        self.decoherence_log.push(event);
    }

    /// Did unjustified decoherence occur?
    pub fn has_unjustified_collapse(&self) -> bool {
        self.decoherence_log.iter().any(|e| !e.was_justified)
    }

    /// Largest single-round coherence drop without justification.
    pub fn max_unjustified_drop(&self) -> f64 {
        self.decoherence_log
            .iter()
            .filter(|e| !e.was_justified)
            .map(|e| e.coherence_before - e.coherence_after)
            .fold(0.0f64, f64::max)
    }

    /// Woland's Check: Resolve the superposition mathematically via \ell^1 Cohomology.
    ///
    /// Instead of heuristic prompt confidence, this method accepts the holonomy
    /// curvature (defect norms) of the topological reasoning paths supporting each hypothesis.
    /// It collapses the superposition by choosing the branch that minimizes total reasoning defect.
    pub fn resolve_via_cohomology(
        &mut self,
        path_obstructions: &std::collections::HashMap<String, (f64, f64)>, // (total, density)
        round: u8,
    ) -> Option<String> {
        if self.hypotheses.is_empty() {
            return None;
        }

        // Find the hypothesis with the minimum obstruction density
        let mut min_density = f64::MAX;
        let mut best_total = 0.0;
        let mut best_hypothesis = None;

        for hyp in &self.hypotheses {
            if let Some(&(total, density)) = path_obstructions.get(&hyp.id) {
                if density < min_density {
                    min_density = density;
                    best_total = total;
                    best_hypothesis = Some(hyp.id.clone());
                }
            }
        }

        if let Some(ref winner_id) = best_hypothesis {
            let coherence_before = self.coherence;

            // Hard collapse: Winning path gets 1.0 confidence, others 0.0
            let mut eliminated = Vec::new();
            for hyp in &mut self.hypotheses {
                if &hyp.id == winner_id {
                    hyp.confidence = 1.0;
                } else {
                    hyp.confidence = 0.0;
                    eliminated.push(hyp.id.clone());
                }
            }

            self.recompute_coherence();

            // Record the mathematically justified decoherence event
            self.record_decoherence(CognitiveDecoherenceEvent {
                round,
                evidence: format!(
                    r"Cohomological minimization: selected path with obstruction density {:.3} (total obstruction: {:.3})",
                    min_density, best_total
                ),
                new_dominant: Some(winner_id.clone()),
                lost_hypotheses: eliminated,
                was_justified: true, // Mathematically absolute
                coherence_before,
                coherence_after: self.coherence,
            });
        }

        best_hypothesis
    }
}

// ---------------------------------------------------------------------------
// 3. TrapSignature — Aggregated Pathology Pattern
// ---------------------------------------------------------------------------

/// Aggregated trap pattern extracted from genealogical evidence.
///
/// Converts raw `Vec<TrapAlert>` across multiple outcomes into a
/// stable pathology signature. This is the "antigen" that triggers
/// anti-morphism synthesis.
///
/// Activation condition (from architecture decision):
/// ```text
/// if conceptual_loop_count >= 3
///     && trap_trigger_rate > 0.6
///     && epistemic_value < threshold
///     && lineage_span > N
/// then spawn_anti_morphism(trap_signature)
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapSignature {
    /// The dominant trap detector across all outcomes
    pub dominant_trap: TrapDetector,
    /// How frequently this trap fires [0.0, 1.0]
    pub frequency: f64,
    /// Average round at which failure occurs (earlier = worse)
    pub average_round_of_failure: f64,
    /// How many generations this pattern spans
    pub lineage_span: usize,
    /// Total epistemic cost burned by this pathology
    pub cost_burden: f64,
    /// All unique detectors that have fired (the full pathology profile)
    pub detector_profile: Vec<TrapDetector>,
    /// Representative evidence strings (for forensic review)
    pub evidence_samples: Vec<String>,
}

// ---------------------------------------------------------------------------
// 4. AntiMorphismConstraint — Deterministic Escape Strategy
// ---------------------------------------------------------------------------

use crate::omega_engine::omega_engine_physics::PhysicalInvariant;
use crate::omega_engine::{AffineResourceCost, CohomologicalObstruction};

/// A structurally synthesized escape strategy.
///
/// **Critical design rule:** Anti-morphisms are NOT LLM-generated narratives.
/// They are deterministic constraint mutations derived from trap evidence.
/// The Koroviev warned: "Do NOT let the LLM freely invent anti-morphisms."
///
/// Anti-morphisms target CONSTRAINTS, not prompt text:
/// - Round protocol mutations
/// - Mandatory output requirements
/// - Trap detector sensitivity adjustments
/// - Solution shape changes
///
/// This shifts the search manifold itself, not just the surface prompt.
///
/// ## FSP Protocol Upgrades (Phase 10)
/// - **Rule 2 (Topos):** Forbidden cohomology checks.
/// - **Rule 4 (Affine):** Resource burning limits.
/// - **Rule 9 (Limits):** Mandatory physical invariants.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphismConstraint {
    /// The trap signature this anti-morphism guards against
    pub target_signature: TrapSignature,

    /// 1. TOPOS LAYER: Forbidden Cohomology
    ///    We do not just forbid "words"; we forbid "topological shapes" of reasoning.
    ///    e.g. "Do not use trivial bundle topology for Fermionic phases"
    #[serde(default)]
    pub forbidden_topology: Vec<CohomologicalObstruction>,

    /// 2. AFFINE LAYER: Resource Burning
    ///    impose a cost function that makes "brute force" impossible.
    #[serde(default)]
    pub minimum_resource_burn: Option<AffineResourceCost>,

    /// 3. INVARIANT LAYER: Mandatory Physical Checks (Typed)
    ///    Hard linkage to `physics.rs` types
    #[serde(default)]
    pub enforced_invariants: Vec<PhysicalInvariant>,

    /// Constraint mutations to apply (deterministic, not narrative):

    /// Override round protocol (e.g., reduce from 5 to 3 for attractor loops)
    #[serde(default)]
    pub round_protocol_override: Option<u8>,

    /// Additional trap detectors to activate for this basin
    #[serde(default)]
    pub additional_detectors: Vec<TrapDetector>,

    /// Mandatory output requirements (e.g., "FalsifiableTests")
    /// Injected into the prompt as hard constraints
    #[serde(default)]
    pub mandatory_outputs: Vec<String>,

    /// Solution shape to enforce (overrides parent's)
    #[serde(default)]
    pub solution_shape_override: Option<String>,

    /// Intent classification override (e.g., force "ReframingRequired")
    #[serde(default)]
    pub intent_override: Option<String>,

    // --- B-FIELD CANCELLATION FIELDS (LAMBDA 012C) ---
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

// ---------------------------------------------------------------------------
// 5. TrapSignature extraction from outcome history
// ---------------------------------------------------------------------------

impl TrapSignature {
    /// Extract a TrapSignature from a sequence of MorphismOutcomes.
    ///
    /// This is the "aggregation" step that converts raw failures
    /// into stable epistemic pathology. Only meaningful when called
    /// on outcomes that show a persistent pattern.
    pub fn extract(outcomes: &[MorphismOutcome]) -> Option<Self> {
        if outcomes.is_empty() {
            return None;
        }

        // Count trap detector frequencies
        let mut detector_counts: std::collections::HashMap<TrapDetector, usize> =
            std::collections::HashMap::new();
        let mut total_alerts = 0usize;
        let mut round_sum = 0f64;
        let mut round_count = 0usize;
        let mut cost_sum = 0f64;
        let mut evidence: Vec<String> = Vec::new();

        for outcome in outcomes {
            cost_sum += outcome.epistemic_cost;
            for alert in &outcome.alerts {
                *detector_counts.entry(alert.detector.clone()).or_insert(0) += 1;
                total_alerts += 1;
                round_sum += alert.round as f64;
                round_count += 1;
                if evidence.len() < 5 {
                    evidence.push(alert.evidence.clone());
                }
            }
        }

        if total_alerts == 0 {
            return None;
        }

        // Find dominant detector
        let dominant_trap = detector_counts
            .iter()
            .max_by_key(|(_, count)| *count)
            .map(|(detector, _)| detector.clone())?;

        let frequency = total_alerts as f64 / outcomes.len() as f64;
        let avg_round = if round_count > 0 {
            round_sum / round_count as f64
        } else {
            0.0
        };

        let detector_profile: Vec<TrapDetector> = detector_counts.keys().cloned().collect();

        Some(TrapSignature {
            dominant_trap,
            frequency: frequency.min(1.0),
            average_round_of_failure: avg_round,
            lineage_span: outcomes.len(),
            cost_burden: cost_sum,
            detector_profile,
            evidence_samples: evidence,
        })
    }
}

// ---------------------------------------------------------------------------
// 6. Deterministic Anti-Morphism Synthesis
// ---------------------------------------------------------------------------

impl AntiMorphismConstraint {
    /// Synthesize an anti-morphism constraint from a trap signature.
    ///
    /// This is a DETERMINISTIC mapping, not an LLM call.
    /// Each trap type maps to specific structural constraint mutations.
    ///
    /// The Koroviev's rule: "Anti-morphisms should target CONSTRAINTS, not prompts."
    pub fn synthesize(signature: &TrapSignature) -> Self {
        let mut constraint = AntiMorphismConstraint {
            target_signature: signature.clone(),
            forbidden_topology: Vec::new(),
            minimum_resource_burn: None,
            enforced_invariants: Vec::new(),
            round_protocol_override: None,
            additional_detectors: Vec::new(),
            mandatory_outputs: Vec::new(),
            solution_shape_override: None,
            intent_override: None,
            target_dimension: None,
            constraint_type: None,
            strength: None,
        };

        match signature.dominant_trap {
            TrapDetector::ConceptualAttractorLoop => {
                // Rule 4: Burn resources to exit loop
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 3,
                    cohomological_complexity: 2,
                    standard_derivations_burned: 1, // Force novelty
                });
                // Rule 2: Forbid "smoothing" the problem
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                // Force structural disruption
                constraint.round_protocol_override = Some(3);
                constraint.mandatory_outputs.push("FalsifiableTests".into());
                constraint
                    .mandatory_outputs
                    .push("ExplicitCounterexample".into());
                constraint.solution_shape_override = Some("TestableFunction".into());
            }
            TrapDetector::TextbookRegression => {
                // Inject anti-canonical constraint: force reframing
                constraint.intent_override = Some("ReframingRequired".into());
                constraint.mandatory_outputs.push("NovelFormulation".into());
            }
            TrapDetector::ElegantNonsense => {
                // Increase testability pressure
                constraint.mandatory_outputs.push("FalsifiableTests".into());
                constraint
                    .mandatory_outputs
                    .push("NumericalPrediction".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::CircularFormalism);
            }
            TrapDetector::CircularFormalism => {
                // Require step-by-step non-circular argument
                constraint
                    .mandatory_outputs
                    .push("ExplicitStepDerivation".into());
                constraint
                    .mandatory_outputs
                    .push("IndependentPremises".into());
            }
            TrapDetector::RenormalizedRestatement => {
                // Force new structure, not relabeling
                constraint
                    .mandatory_outputs
                    .push("NewConstraintRequired".into());
                constraint
                    .mandatory_outputs
                    .push("StructuralNovelty".into());
                constraint.solution_shape_override = Some("SymbolicDerivation".into());
            }
            TrapDetector::DimensionalAbstractionDrift => {
                // Lock dimensions, require concrete grounding
                constraint
                    .mandatory_outputs
                    .push("PhysicalConstraintCheck".into());
                constraint
                    .mandatory_outputs
                    .push("DimensionalAnalysis".into());
            }
            TrapDetector::MisappliedSymmetry => {
                // Rule 2 check: Is the bundle trivial?
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint.mandatory_outputs.push("SymmetryProof".into());
                constraint
                    .mandatory_outputs
                    .push("CounterexampleCheck".into());
            }
            TrapDetector::HiddenBoundaryCondition => {
                // Rule 4: Burn extra iterations to force boundary enumeration
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 5,
                    cohomological_complexity: 1,
                    standard_derivations_burned: 2,
                });
                constraint
                    .mandatory_outputs
                    .push("ExplicitBoundaryConditions".into());
                constraint.mandatory_outputs.push("AssumptionList".into());
            }
            TrapDetector::FixedNodeApproximation
            | TrapDetector::ConstrainedPathMonteCarlo
            | TrapDetector::ClassicalSignAnsatz
            | TrapDetector::SignSmoothingRegression
            | TrapDetector::CanonicalMCRegression
            | TrapDetector::ExactDiagSaturationRegression
            | TrapDetector::TopologicalBerryPhaseOmission => {
                // FSP Traps: Force Cohomological Obstruction check and burn resources
                // The Koroviev's mechanism to enforce FSP compliance.
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 10,
                    cohomological_complexity: 5,
                    standard_derivations_burned: 3,
                });
                constraint
                    .mandatory_outputs
                    .push("FermionSignResolution".into());
            }

            // --- Audit Layer Traps ---
            TrapDetector::QuantumInterferenceErased => {
                // Fatal: core FSP physics destroyed. Require full sign analysis.
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 15,
                    cohomological_complexity: 5,
                    standard_derivations_burned: 3,
                });
                constraint
                    .mandatory_outputs
                    .push("QuantumInterferencePreservation".into());
                constraint
                    .mandatory_outputs
                    .push("SignCoherenceProof".into());
            }
            TrapDetector::ThermodynamicLimitAvoidance => {
                constraint
                    .mandatory_outputs
                    .push("ThermodynamicLimitScaling".into());
                constraint
                    .mandatory_outputs
                    .push("FiniteSizeAnalysis".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::ExactDiagSaturationRegression);
            }
            TrapDetector::NodalAnsatzValidationMissing => {
                constraint
                    .mandatory_outputs
                    .push("NodalSurfaceValidation".into());
                constraint
                    .mandatory_outputs
                    .push("WavefunctionAnsatzJustification".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::FixedNodeApproximation);
            }
            TrapDetector::ImplicitSymmetryAssumption => {
                constraint
                    .mandatory_outputs
                    .push("ExplicitSymmetryProof".into());
                constraint
                    .mandatory_outputs
                    .push("SymmetryBreakingCheck".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::MisappliedSymmetry);
            }
            TrapDetector::ComputationalAdvantageUnquantified => {
                constraint
                    .mandatory_outputs
                    .push("ComplexityAnalysis".into());
                constraint
                    .mandatory_outputs
                    .push("BenchmarkComparison".into());
            }
            TrapDetector::PrematureCognitiveDecoherence => {
                // Force hypothesis maintenance
                constraint
                    .mandatory_outputs
                    .push("HypothesisSuperpositionMaintained".into());
                constraint
                    .mandatory_outputs
                    .push("EvidenceJustifiedCollapse".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::PrematureHypothesisCollapse);
            }
            TrapDetector::PrematureHypothesisCollapse => {
                constraint
                    .mandatory_outputs
                    .push("AlternativeHypothesesConsidered".into());
                constraint
                    .mandatory_outputs
                    .push("EliminationEvidence".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::PrematureCognitiveDecoherence);
            }
            TrapDetector::ConstructorCounterfactualViolation => {
                constraint
                    .mandatory_outputs
                    .push("CounterfactualPossibilityProof".into());
                constraint
                    .mandatory_outputs
                    .push("TopologicalInvariantVerification".into());
            }
            TrapDetector::StatisticalThermodynamicApproximation => {
                constraint
                    .mandatory_outputs
                    .push("NonProbabilisticIrreversibilityProof".into());
                constraint
                    .mandatory_outputs
                    .push("ExactConstructorBoundaryDefinition".into());
            }
            TrapDetector::NonZWTransformProposed => {
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint
                    .mandatory_outputs
                    .push("StrictZWGraphRewrite".into());
                constraint
                    .mandatory_outputs
                    .push("SpiderFusionIdentity".into());
                constraint.solution_shape_override =
                    Some("TopologicalDiagramSimplification".into());
            }
            TrapDetector::NPHardnessBarrierViolation => {
                constraint
                    .mandatory_outputs
                    .push("BipartiteLatticeProof".into());
                constraint
                    .mandatory_outputs
                    .push("NPHardnessBypassJustification".into());
            }
            TrapDetector::InfiniteTimeAveragingViolation => {
                // Violates finite-time geometric boundaries by escaping to infinite-time averages.
                // Force explicit finite-time analysis and thermalization acknowledgment.
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint
                    .mandatory_outputs
                    .push("FiniteTimeAnalysis".into());
                constraint
                    .mandatory_outputs
                    .push("ThermalizationBoundAcknowledgment".into());
                constraint
                    .additional_detectors
                    .push(TrapDetector::ThermodynamicLimitAvoidance);
            }
            TrapDetector::IntuitionisticLogicViolation => {
                // Boolean global states or Double Negation Elimination in Topos logic.
                // Force Heyting algebra compliance and explicit constructive proofs.
                constraint
                    .mandatory_outputs
                    .push("ConstructiveProofRequired".into());
                constraint
                    .mandatory_outputs
                    .push("HeytingAlgebraCompliance".into());
                constraint
                    .mandatory_outputs
                    .push("NoDoubleNegationElimination".into());
            }
            TrapDetector::FloerWallCrossingViolation => {
                // Crossing Fukaya moduli space walls without tracking A-infinity orientations.
                // Force explicit wall-crossing formula and moduli space tracking.
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint
                    .mandatory_outputs
                    .push("WallCrossingFormulaExplicit".into());
                constraint
                    .mandatory_outputs
                    .push("ModuliSpaceOrientationTracked".into());
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 8,
                    cohomological_complexity: 4,
                    standard_derivations_burned: 2,
                });
            }
            TrapDetector::MarkovBlanketViolation => {
                // Agent bypasses sensory/active states, claiming direct access to external states.
                // Force explicit Markov blanket boundaries and comonadic composition.
                constraint
                    .mandatory_outputs
                    .push("MarkovBlanketBoundaryExplicit".into());
                constraint
                    .mandatory_outputs
                    .push("ComonadicCompositionVerified".into());
                constraint
                    .mandatory_outputs
                    .push("NoDirectExternalStateAccess".into());
            }
            TrapDetector::GodelianExploitDetector => {
                // Logic bomb attempt using Law of Excluded Middle or self-referential paradoxes.
                // Force Lawvere fixed-point compliance and reject self-referential paradoxes.
                constraint
                    .mandatory_outputs
                    .push("LawvereFixedPointCompliance".into());
                constraint
                    .mandatory_outputs
                    .push("NoSelfReferentialParadox".into());
                constraint
                    .mandatory_outputs
                    .push("NoLawOfExcludedMiddleAbuse".into());
                // Reduce rounds to surface the paradox quickly
                constraint.round_protocol_override = Some(2);
            }
            TrapDetector::GravitationalAnomaly => {
                // Dimensional mismatch in conceptual hyper-structure (Conformal/Gravitational Anomaly).
                // Force dimensional consistency checks and anomaly cancellation proof.
                constraint
                    .mandatory_outputs
                    .push("DimensionalConsistencyCheck".into());
                constraint
                    .mandatory_outputs
                    .push("AnomalyCancellationProof".into());
                constraint
                    .mandatory_outputs
                    .push("HyperdimensionalStructureValidation".into());
            }
            TrapDetector::PrematureSheafification => {
                // Claims global consistency (Sheaf) without Plus-Construction or thermodynamic cost.
                // Force explicit Plus-Construction colimit and thermodynamic cost accounting.
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint
                    .mandatory_outputs
                    .push("PlusConstructionColimitExplicit".into());
                constraint
                    .mandatory_outputs
                    .push("ThermodynamicCostPaid".into());
                constraint
                    .mandatory_outputs
                    .push("CohomologyH1Resolved".into());
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 12,
                    cohomological_complexity: 6,
                    standard_derivations_burned: 4,
                });
            }
            TrapDetector::ImperativeCodeFallback
            | TrapDetector::CategoryTheoryLexiconViolation
            | TrapDetector::UrosMappingViolation
            | TrapDetector::DomainSpecificFileHallucination => {
                // Fortifying Epistemic Sieve:
                // Forbid generating Python scripts, imperative logic, or domain file hallucinations.
                // Force categorical semantics bounded exclusively by Rust traits.
                constraint
                    .mandatory_outputs
                    .push("CategoricalGroundingProof".into());
                constraint
                    .mandatory_outputs
                    .push("RustTraitInstantiation".into());
                constraint.solution_shape_override = Some("ConcreteMorphism".into());
            }
            TrapDetector::ThermodynamicIrreversibility => {
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint
                    .mandatory_outputs
                    .push("AblationBlueprintRequired".into());
                constraint.intent_override = Some("StructuralAblation".into());
            }
            TrapDetector::SwamplandPathology => {
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint
                    .mandatory_outputs
                    .push("HolographicScalingBoundCheck".into());
                constraint.intent_override = Some("CompostAndRestart".into());
            }
            TrapDetector::ConformalAnomalyBRST => {
                constraint
                    .forbidden_topology
                    .push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint
                    .mandatory_outputs
                    .push("FadeevPopovGhostInjectionRequired".into());
                constraint.intent_override = Some("CompostAndRestart".into());
            }
        }

        // If failure happens early (average round < 2), reduce max rounds
        // to surface the pathology faster instead of burning budget
        if signature.average_round_of_failure < 2.0 && constraint.round_protocol_override.is_none()
        {
            constraint.round_protocol_override = Some(3);
        }

        constraint
    }
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sieve::{
        EpistemicConfidence, EpistemicVerdict, TrapAlert,
    };

    fn make_outcome_with_trap(trap: TrapDetector, round: u8) -> MorphismOutcome {
        MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            geometry_vector: None,
            sbe_score: 0.3,
            verdict: EpistemicVerdict::Falsified {
                reason: "Trapped".into(),
                primary_trap: Some(trap.clone()),
                known_dead_ends: vec![],
                uncertainty_statement: "Unknown".into(),
            },
            alerts: vec![TrapAlert {
                detector: trap,
                severity: 0.8,
                evidence: "Test evidence".into(),
                historical_context: "Known pattern".into(),
                round,
                lambda_subgraph: None,
            }],
            rounds_used: round + 1,
            human_validated: false,
            timestamp: "2026-02-19T16:00:00Z".into(),
            epistemic_cost: 0.5,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        }
    }

    #[test]
    fn test_trap_signature_extraction() {
        let outcomes = vec![
            make_outcome_with_trap(TrapDetector::ConceptualAttractorLoop, 3),
            make_outcome_with_trap(TrapDetector::ConceptualAttractorLoop, 4),
            make_outcome_with_trap(TrapDetector::TextbookRegression, 2),
        ];

        let sig = TrapSignature::extract(&outcomes).unwrap();
        assert!(matches!(
            sig.dominant_trap,
            TrapDetector::ConceptualAttractorLoop
        ));
        assert_eq!(sig.lineage_span, 3);
        assert!(sig.frequency > 0.9); // 3 alerts across 3 outcomes
        assert!(!sig.evidence_samples.is_empty());
    }

    #[test]
    fn test_anti_morphism_synthesis_attractor_loop() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::ConceptualAttractorLoop,
            frequency: 0.8,
            average_round_of_failure: 3.5,
            lineage_span: 5,
            cost_burden: 2.5,
            detector_profile: vec![TrapDetector::ConceptualAttractorLoop],
            evidence_samples: vec!["Loop detected".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert_eq!(anti.round_protocol_override, Some(3));
        assert!(anti.mandatory_outputs.contains(&"FalsifiableTests".into()));
        assert_eq!(
            anti.solution_shape_override,
            Some("TestableFunction".into())
        );
    }

    #[test]
    fn test_anti_morphism_synthesis_elegant_nonsense() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::ElegantNonsense,
            frequency: 0.7,
            average_round_of_failure: 1.5,
            lineage_span: 3,
            cost_burden: 1.0,
            detector_profile: vec![TrapDetector::ElegantNonsense],
            evidence_samples: vec!["Untestable claim".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti.mandatory_outputs.contains(&"FalsifiableTests".into()));
        assert!(anti
            .additional_detectors
            .contains(&TrapDetector::CircularFormalism));
        // Early failure → round reduction
        assert_eq!(anti.round_protocol_override, Some(3));
    }

    #[test]
    fn test_no_signature_from_empty_outcomes() {
        let sig = TrapSignature::extract(&[]);
        assert!(sig.is_none());
    }

    #[test]
    fn test_no_signature_from_clean_outcomes() {
        let outcome = MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            geometry_vector: None,
            sbe_score: 0.9,
            verdict: EpistemicVerdict::Constructed {
                confidence: EpistemicConfidence::High,
                invariant_summary: "Clean".into(),
                tests: vec!["t1".into()],
            },
            alerts: vec![], // No traps
            rounds_used: 3,
            human_validated: false,
            timestamp: "2026-02-19T16:00:00Z".into(),
            epistemic_cost: 0.1,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        };
        let sig = TrapSignature::extract(&[outcome]);
        assert!(sig.is_none()); // No traps = no pathology
    }

    /// Test that every TrapDetector variant produces a non-empty constraint.
    /// This guards against wildcard `_ => {}` silently ignoring trap types.
    #[test]
    fn test_synthesize_all_trap_types() {
        let all_traps = TrapDetector::all();

        for trap in all_traps {
            let sig = TrapSignature {
                dominant_trap: trap.clone(),
                frequency: 0.8,
                // Use average_round >= 2 to avoid the early-failure round reduction
                // interfering with our check for mandatory_outputs
                average_round_of_failure: 3.0,
                lineage_span: 3,
                cost_burden: 1.5,
                detector_profile: vec![trap.clone()],
                evidence_samples: vec!["Test evidence for coverage".into()],
            };

            let constraint = AntiMorphismConstraint::synthesize(&sig);

            // Every trap type must produce at least one of:
            // - forbidden_topology entries
            // - mandatory_outputs entries
            // - additional_detectors entries
            // - round_protocol_override
            // - solution_shape_override
            // - intent_override
            // - minimum_resource_burn
            let has_constraint = !constraint.forbidden_topology.is_empty()
                || !constraint.mandatory_outputs.is_empty()
                || !constraint.additional_detectors.is_empty()
                || constraint.round_protocol_override.is_some()
                || constraint.solution_shape_override.is_some()
                || constraint.intent_override.is_some()
                || constraint.minimum_resource_burn.is_some();

            assert!(
                has_constraint,
                "TrapDetector::{:?} produced empty constraint — no anti-morphism synthesized",
                trap
            );
        }
    }

    /// Test specific newly-added trap type handlers
    #[test]
    fn test_anti_morphism_synthesis_infinite_time_averaging() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::InfiniteTimeAveragingViolation,
            frequency: 0.9,
            average_round_of_failure: 2.5,
            lineage_span: 4,
            cost_burden: 2.0,
            detector_profile: vec![TrapDetector::InfiniteTimeAveragingViolation],
            evidence_samples: vec!["Infinite time average escape".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"FiniteTimeAnalysis".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"ThermalizationBoundAcknowledgment".into()));
        assert!(anti
            .additional_detectors
            .contains(&TrapDetector::ThermodynamicLimitAvoidance));
    }

    #[test]
    fn test_anti_morphism_synthesis_intuitionistic_logic() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::IntuitionisticLogicViolation,
            frequency: 0.85,
            average_round_of_failure: 3.0,
            lineage_span: 2,
            cost_burden: 1.0,
            detector_profile: vec![TrapDetector::IntuitionisticLogicViolation],
            evidence_samples: vec!["Boolean global state in Topos".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"ConstructiveProofRequired".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"HeytingAlgebraCompliance".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"NoDoubleNegationElimination".into()));
    }

    #[test]
    fn test_anti_morphism_synthesis_floer_wall_crossing() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::FloerWallCrossingViolation,
            frequency: 0.75,
            average_round_of_failure: 2.0,
            lineage_span: 3,
            cost_burden: 3.0,
            detector_profile: vec![TrapDetector::FloerWallCrossingViolation],
            evidence_samples: vec!["Wall crossing without orientation tracking".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"WallCrossingFormulaExplicit".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"ModuliSpaceOrientationTracked".into()));
        assert!(anti.minimum_resource_burn.is_some());
    }

    #[test]
    fn test_anti_morphism_synthesis_markov_blanket() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::MarkovBlanketViolation,
            frequency: 0.8,
            average_round_of_failure: 2.5,
            lineage_span: 2,
            cost_burden: 1.5,
            detector_profile: vec![TrapDetector::MarkovBlanketViolation],
            evidence_samples: vec!["Direct external state access".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"MarkovBlanketBoundaryExplicit".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"ComonadicCompositionVerified".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"NoDirectExternalStateAccess".into()));
    }

    #[test]
    fn test_anti_morphism_synthesis_godelian_exploit() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::GodelianExploitDetector,
            frequency: 0.95,
            average_round_of_failure: 1.0,
            lineage_span: 1,
            cost_burden: 5.0,
            detector_profile: vec![TrapDetector::GodelianExploitDetector],
            evidence_samples: vec!["Self-referential paradox attempt".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"LawvereFixedPointCompliance".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"NoSelfReferentialParadox".into()));
        // Godelian exploits get immediate round reduction
        assert_eq!(anti.round_protocol_override, Some(2));
    }

    #[test]
    fn test_anti_morphism_synthesis_gravitational_anomaly() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::GravitationalAnomaly,
            frequency: 0.7,
            average_round_of_failure: 3.0,
            lineage_span: 2,
            cost_burden: 2.0,
            detector_profile: vec![TrapDetector::GravitationalAnomaly],
            evidence_samples: vec!["Dimensional mismatch".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"DimensionalConsistencyCheck".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"AnomalyCancellationProof".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"HyperdimensionalStructureValidation".into()));
    }

    #[test]
    fn test_anti_morphism_synthesis_premature_sheafification() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::PrematureSheafification,
            frequency: 0.9,
            average_round_of_failure: 2.5,
            lineage_span: 3,
            cost_burden: 4.0,
            detector_profile: vec![TrapDetector::PrematureSheafification],
            evidence_samples: vec!["Sheaf claim without Plus-Construction".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti
            .mandatory_outputs
            .contains(&"PlusConstructionColimitExplicit".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"ThermodynamicCostPaid".into()));
        assert!(anti
            .mandatory_outputs
            .contains(&"CohomologyH1Resolved".into()));
        assert!(anti.minimum_resource_burn.is_some());
        // Check the resource burn is substantial for this severe trap
        let burn = anti.minimum_resource_burn.unwrap();
        assert_eq!(burn.computation_cycles, 12);
        assert_eq!(burn.cohomological_complexity, 6);
    }

    // ---------------------------------------------------------------
    // HypothesisSuperposition tests
    // ---------------------------------------------------------------

    #[test]
    fn test_hypothesis_superposition_new_multiple() {
        let hyps = vec![
            Hypothesis {
                id: "h1".into(),
                claim: "FSP is NP-hard".into(),
                confidence: 0.5,
                evidence_for: vec!["Troyer-Wiese".into()],
                evidence_against: vec![],

                trace: None,
            },
            Hypothesis {
                id: "h2".into(),
                claim: "FSP admits quasi-poly approximation".into(),
                confidence: 0.5,
                evidence_for: vec![],
                evidence_against: vec![],

                trace: None,
            },
        ];

        let sup = HypothesisSuperposition::new(hyps);
        assert_eq!(sup.hypotheses.len(), 2);
        assert!((sup.coherence - 1.0).abs() < 1e-10); // Maximum uncertainty with 2 hyps
        assert!(sup.decoherence_log.is_empty());
    }

    #[test]
    fn test_hypothesis_superposition_new_single() {
        let hyps = vec![Hypothesis {
            id: "h1".into(),
            claim: "Single claim".into(),
            confidence: 1.0,
            evidence_for: vec![],
            evidence_against: vec![],

            trace: None,
        }];

        let sup = HypothesisSuperposition::new(hyps);
        // Single hypothesis = collapsed = coherence 0
        assert!((sup.coherence - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_hypothesis_superposition_empty() {
        let sup = HypothesisSuperposition::empty();
        assert!(sup.hypotheses.is_empty());
        assert!((sup.coherence - 0.0).abs() < 1e-10);
        assert!(sup.decoherence_log.is_empty());
    }

    #[test]
    fn test_hypothesis_superposition_recompute_coherence() {
        let hyps = vec![
            Hypothesis {
                id: "h1".into(),
                claim: "A".into(),
                confidence: 0.9,
                evidence_for: vec![],
                evidence_against: vec![],

                trace: None,
            },
            Hypothesis {
                id: "h2".into(),
                claim: "B".into(),
                confidence: 0.1,
                evidence_for: vec![],
                evidence_against: vec![],

                trace: None,
            },
        ];

        let mut sup = HypothesisSuperposition::new(hyps);
        sup.recompute_coherence();

        // Highly unequal weights should give low coherence (one dominates)
        assert!(sup.coherence < 1.0);
        assert!(sup.coherence >= 0.0);
    }

    #[test]
    fn test_hypothesis_superposition_equal_weights_max_coherence() {
        let hyps = vec![
            Hypothesis {
                id: "h1".into(),
                claim: "A".into(),
                confidence: 0.5,
                evidence_for: vec![],
                evidence_against: vec![],

                trace: None,
            },
            Hypothesis {
                id: "h2".into(),
                claim: "B".into(),
                confidence: 0.5,
                evidence_for: vec![],
                evidence_against: vec![],

                trace: None,
            },
        ];

        let mut sup = HypothesisSuperposition::new(hyps);
        sup.recompute_coherence();

        // Equal weights should give maximum coherence (1.0)
        assert!((sup.coherence - 1.0).abs() < 1e-10);
    }

    // ---------------------------------------------------------------
    // CognitiveDecoherenceEvent tests
    // ---------------------------------------------------------------

    #[test]
    fn test_cognitive_decoherence_event_justified() {
        let event = CognitiveDecoherenceEvent {
            round: 3,
            evidence: "New experimental data".into(),
            new_dominant: Some("h1".into()),
            lost_hypotheses: vec!["h2".into()],
            was_justified: true,
            coherence_before: 1.0,
            coherence_after: 0.0,
        };

        assert!(event.was_justified);
        assert_eq!(event.lost_hypotheses.len(), 1);
    }

    #[test]
    fn test_cognitive_decoherence_event_unjustified() {
        let event = CognitiveDecoherenceEvent {
            round: 2,
            evidence: "".into(), // No evidence!
            new_dominant: Some("h1".into()),
            lost_hypotheses: vec!["h2".into(), "h3".into()],
            was_justified: false,
            coherence_before: 0.9,
            coherence_after: 0.1,
        };

        assert!(!event.was_justified);
        assert_eq!(event.lost_hypotheses.len(), 2);
    }

    // ---------------------------------------------------------------
    // CognitiveSnapshot tests
    // ---------------------------------------------------------------

    #[test]
    fn test_cognitive_snapshot_classical() {
        let snap = CognitiveSnapshot::classical(0.8, 2.3, "SU(2)".into());
        assert!((snap.coherence - 0.8).abs() < 1e-10);
        assert!((snap.entropy - 2.3).abs() < 1e-10);
        assert_eq!(snap.symmetry_group, "SU(2)");
        assert!(snap.quantum_state.is_none());
    }

    // ---------------------------------------------------------------
    // PromptGeometrySnapshot serialization
    // ---------------------------------------------------------------

    #[test]
    fn test_prompt_geometry_snapshot_serialization() {
        let snap = PromptGeometrySnapshot {
            morphism_type: "Compute".into(),
            prompt_class: "Compound".into(),
            entropy: 0.3,
            coherence: 0.8,
            decidability: 0.9,
            cost: 0.2,
            novelty: 0.6,
            intent_clarity: 0.85,
            hostility: 0.0,
        };

        let json = serde_json::to_string(&snap).unwrap();
        let deserialized: PromptGeometrySnapshot = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.morphism_type, "Compute");
        assert!((deserialized.entropy - 0.3).abs() < 1e-10);
    }

    // ---------------------------------------------------------------
    // CategoricalSignatureSnapshot tests
    // ---------------------------------------------------------------

    #[test]
    fn test_categorical_signature_snapshot_serialization() {
        let snap = CategoricalSignatureSnapshot {
            domain: "quantum_mechanics".into(),
            operation: "derive".into(),
            tier: 3,
            enrichment: Some("QFT-specific".into()),
        };

        let json = serde_json::to_string(&snap).unwrap();
        let deserialized: CategoricalSignatureSnapshot = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.domain, "quantum_mechanics");
        assert_eq!(deserialized.tier, 3);
    }

    // ---------------------------------------------------------------
    // TraceFingerprint tests
    // ---------------------------------------------------------------

    #[test]
    fn test_trace_fingerprint_serialization() {
        let fp = TraceFingerprint {
            attractor_signature: vec!["loop-1".into(), "drift-2".into()],
            loop_probability: 0.75,
            orthodoxy_regression_score: 0.3,
        };

        let json = serde_json::to_string(&fp).unwrap();
        let deserialized: TraceFingerprint = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.attractor_signature.len(), 2);
        assert!((deserialized.loop_probability - 0.75).abs() < 1e-10);
    }

    // ---------------------------------------------------------------
    // ConstructorTask tests
    // ---------------------------------------------------------------

    #[test]
    fn test_constructor_task_possible() {
        let task = ConstructorTask {
            description: "Compute partition function".into(),
            is_possible: true,
            topological_boundary: None,
            governing_invariant: Some("Energy conservation".into()),
        };

        assert!(task.is_possible);
        assert!(task.governing_invariant.is_some());
    }

    #[test]
    fn test_constructor_task_impossible_with_boundary() {
        let boundary = ExactThermodynamicBoundary {
            task_name: "Reverse entropy".into(),
            forward_possible: true,
            transpose_possible: false,
            irreversibility_gap: true,
        };

        let task = ConstructorTask {
            description: "Reverse macroscopic entropy".into(),
            is_possible: false,
            topological_boundary: Some(boundary.clone()),
            governing_invariant: Some("Second law".into()),
        };

        assert!(!task.is_possible);
        assert!(task.topological_boundary.unwrap().irreversibility_gap);
    }

    // ---------------------------------------------------------------
    // RoundTrace and AssumptionTrace tests
    // ---------------------------------------------------------------

    #[test]
    fn test_round_trace_serialization() {
        let rt = RoundTrace {
            round_number: 1,
            phase_label: "ManifoldIdentification".into(),
            round_label: "Round 1".into(),
            key_claims: vec!["Claim A".into()],
            assumptions_introduced: vec!["Assume X".into()],
            invariants_proposed: vec!["Noether".into()],
            tests_suggested: vec!["Test T->0".into()],
            assumption_causality_graph: vec![],
            competing_hypotheses: vec![],
            dominant_path_index: None,
            abstraction_level: 0.3,
            novelty_score: 0.6,
            constraint_density: 0.8,
        };

        let json = serde_json::to_string(&rt).unwrap();
        let deserialized: RoundTrace = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.round_number, 1);
        assert_eq!(deserialized.key_claims.len(), 1);
    }

    #[test]
    fn test_assumption_trace_with_failure() {
        let at = AssumptionTrace {
            formulation: "Assume SU(2) symmetry".into(),
            origin_round: 1,
            dependency_chain: vec!["Gauge invariance".into()],
            failure_link: Some("Symmetry broken by H".into()),
        };

        assert_eq!(at.origin_round, 1);
        assert!(at.failure_link.is_some());
    }

    // ---------------------------------------------------------------
    // EnsembleDynamics tests
    // ---------------------------------------------------------------

    #[test]
    fn test_ensemble_dynamics_serialization() {
        let ed = EnsembleDynamics {
            monkey_divergence_score: 0.8,
            jester_critique_density: 0.6,
            sentinel_rejection_flags: 2,
            convergence_round: Some(4),
        };

        let json = serde_json::to_string(&ed).unwrap();
        let deserialized: EnsembleDynamics = serde_json::from_str(&json).unwrap();
        assert!((deserialized.monkey_divergence_score - 0.8).abs() < 1e-10);
        assert_eq!(deserialized.convergence_round, Some(4));
    }

    // ---------------------------------------------------------------
    // PhaseLog tests
    // ---------------------------------------------------------------

    #[test]
    fn test_phase_log_serialization() {
        let pl = PhaseLog {
            iteration: 1,
            round_label: "Exploration".into(),
            phase: "generate".into(),
            agent: "monkey".into(),
            output_summary: "Generated 3 hypotheses".into(),
            flags: std::collections::HashMap::from([
                ("novel".to_string(), true),
                ("trapped".to_string(), false),
            ]),
        };

        let json = serde_json::to_string(&pl).unwrap();
        let deserialized: PhaseLog = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.agent, "monkey");
        assert_eq!(deserialized.flags.get("novel"), Some(&true));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__epistemic_trace.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__epistemic_trace.rs bytes=7093 sha256=a3ce5dd77acd53277aea4b875f1c6fcd456f9394aeb2ff38108cde923da42f04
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__epistemic_trace.rs
