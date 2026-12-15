//! # Unified Trace — The RunTrace
//!
//! Every pipeline execution produces exactly one `RunTrace`. This is the superset
//! of the legacy `unified_oe_trace.jsonl` schema and the new `obstruction_engine`
//! runtime trace. It carries everything:
//!
//! - Perception geometry (how the sieve reads the prompt)
//! - SBE density matrix snapshots (eigenvalues, off-diagonal coherences)
//! - Verdict with failure modes
//! - Evaluation graph topology
//! - Phi trajectory across stages
//! - Pharmacy metadata (antibody set, motifs detected)
//!
//! The trace is serialized as:
//! - **JSONL** → appended to `unified_oe_trace.jsonl` (machine consumption)
//! - **Markdown** → written as `uns_*.md` (human + LLM reading)

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Top-Level Trace
// ---------------------------------------------------------------------------

/// The complete epistemic record of a single projective run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RunTrace {
    // --- Identity ---
    pub run_id: String,
    pub timestamp_utc: String,
    pub test_name: String,

    // --- Model ---
    pub model: String,
    pub fingerprint: String,
    pub prompt_length: usize,
    pub prompt_text: String,

    // --- Perception (Sieve reading of the prompt) ---
    pub perception: PerceptionSnapshot,

    // --- SBE Checkpoints ---
    /// Forge SBE: density matrix of the *input prompt* before generation
    pub forge_sbe: Option<SbeSnapshot>,
    /// Sieve Main-SBE: density matrix of the *output* after Woland validation
    pub sieve_sbe: Option<SbeSnapshot>,
    /// QUIP SBE: quantum purity checkpoint (when active)
    pub quip_sbe: Option<SbeSnapshot>,

    // --- Per-Step SBE (CoT reasoning step density matrices) ---
    pub step_sbe_snapshots: Vec<SbeSnapshot>,

    // --- Pipeline Stages ---
    pub stages: Vec<TraceStage>,

    // --- Verdict ---
    pub verdict: VerdictRecord,

    // --- Evaluation Graph ---
    pub evaluation_graph: Option<EvaluationGraph>,

    // --- System Metadata ---
    pub system_version: Option<String>,
    pub antibody_set_hash: Option<String>,
    pub tower_hash: Option<String>,
    pub tower_lambda_count: Option<usize>,

    // --- Immune System (UISTS) ---
    /// Reference to the UISTS `ImmuneTrace` for this run.
    /// Immune data (antibody events, anomalies, motifs) lives exclusively in
    /// `runtime/immune_system.rs`; the UTS does not embed immune details inline.
    pub immune_ref: Option<String>,

    // --- Inline Immune Summary (for narrative rendering) ---
    pub immune_status: Option<String>,
    pub immune_anomaly_count: Option<usize>,
    pub immune_antibodies_fired: Option<usize>,
    pub immune_antibodies_names: Option<Vec<String>>,

    // --- Operators ---
    pub derived_operators: Option<Vec<String>>,

    // --- Structural Analysis (Φ₁ / B / Coercion / Fabrication) ---
    pub structural_phi_1: Option<f64>,
    pub structural_c2: Option<f64>,
    pub structural_b_score: Option<f64>,
    pub structural_coercion_events: Option<usize>,
    pub structural_fabrication_detected: Option<bool>,
    pub structural_declared_repairs: Option<usize>,
    pub structural_lifts_used: Option<usize>,
    pub structural_b_types: Option<Vec<String>>,

    // --- Obstruction Diagnostics (Φ₁ / Γ₂ / Ξ per trace) ---
    /// Recommended metrics logged per trace for the Φ₁→Γ₂→Ξ pipeline.
    /// See: lefschetz.rs (Ξ-channel), maurer_cartan.rs (Γ₂-channel).
    pub obstruction_diagnostics: Option<ObstructionDiagnostics>,

    // --- CoT Step Content (for narrative rendering) ---
    /// Raw text of each CoT reasoning step (for auditable narrative).
    #[serde(default)]
    pub cot_step_texts: Vec<String>,

    // --- Legacy compat ---
    pub success: bool,
}

// ---------------------------------------------------------------------------
// Perception
// ---------------------------------------------------------------------------

/// How the epistemic sieve initially reads the prompt.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct PerceptionSnapshot {
    pub prompt_class: String,
    pub morphism_type: String,
    pub entropy: f64,
    pub coherence: f64,
    pub decidability: f64,
    pub hostility: f64,
}

// ---------------------------------------------------------------------------
// SBE Density Matrix Snapshot
// ---------------------------------------------------------------------------

/// A single SBE density matrix checkpoint.
///
/// Contains both the summary metrics (for JSONL) and the full spectral
/// decomposition (for narrative rendering). The off-diagonal coherences
/// are the research gold — they show which token-class domains are entangled.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SbeSnapshot {
    /// Checkpoint name: "forge", "sieve_main", "quip"
    pub checkpoint: String,

    // --- Summary metrics ---
    pub purity: f64,
    pub entropy_bits: f64,
    pub l1_coherence: f64,
    pub nonzero_eigenvalues: usize,
    pub total_eigenvalues: usize,

    // --- Full spectral data (for narrative rendering) ---
    /// All eigenvalues of the density matrix, sorted descending
    pub eigenvalue_spectrum: Vec<f64>,

    /// Top off-diagonal coherences, sorted by magnitude descending
    pub top_coherences: Vec<OffDiagonalCoherence>,
}

/// A single off-diagonal coherence entry from the density matrix.
///
/// Shows the complex coherence between two token-class basis states.
/// Rendered in narrative as:
/// ```text
/// | From → To | Re | Im | Magnitude |
/// | ⎵→∗      | +0.221819 | +0.007951 | 0.221962 |
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OffDiagonalCoherence {
    pub from_label: String,
    pub to_label: String,
    pub re: f64,
    pub im: f64,
    pub magnitude: f64,
}

// ---------------------------------------------------------------------------
// Verdict
// ---------------------------------------------------------------------------

/// The final epistemic judgment on a projective run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerdictRecord {
    pub verdict: String,
    pub epistemic_value: f64,
    pub quality: f64,
    pub evaluation: String,
    pub failure_modes: Vec<String>,
}

impl Default for VerdictRecord {
    fn default() -> Self {
        Self {
            verdict: "PENDING".to_string(),
            epistemic_value: 0.0,
            quality: 0.0,
            evaluation: String::new(),
            failure_modes: Vec::new(),
        }
    }
}

// ---------------------------------------------------------------------------
// Obstruction Diagnostics (Φ₁ / Γ₂ / Ξ per trace)
// ---------------------------------------------------------------------------

/// Per-trace obstruction metrics for the Φ₁ → Γ₂ → Ξ pipeline.
///
/// These are the recommended metrics to log per trace:
///
/// | Signal   | Source                  | Detects                       |
/// |----------|-------------------------|-------------------------------|
/// | Φ₁       | quotient obstruction    | correctness / acceptance      |
/// | mean(a)  | cochain statistics      | baseline obstruction level    |
/// | Γ₂       | ||MC(a)||₁              | spikes / discontinuities      |
/// | Ξ_raw    | Σ a[i]·a[i+1]           | alignment / coherence (raw)   |
/// | Ξ_norm   | Ξ_raw / (||a||² + ε)    | alignment / coherence (scaled)|
/// | length   | trace length            | coverage                      |
///
/// Combined filter:
/// ```text
/// keep τ if:
///     Φ₁(τ) passes
/// AND Γ₂(τ) ≤ θ₂
/// AND Ξ(τ) ≥ θ₃
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObstructionDiagnostics {
    /// Whether Φ₁ acceptance passed for this trace.
    pub phi1_pass: bool,
    /// Φ₁ value (quotient obstruction magnitude).
    pub phi1_value: f64,
    /// Mean of the cochain values: mean(a).
    pub cochain_mean: f64,
    /// Γ₂ = ||MC(a)||₁ — Maurer-Cartan residual norm (closure rupture).
    pub gamma2: f64,
    /// Ξ_raw = Σ a[i]·a[i+1] — raw shift-coherence score.
    pub xi_raw: f64,
    /// Ξ_norm = Ξ_raw / (||a||² + ε) — normalized coherence.
    pub xi_norm: f64,
    /// Trace length (number of cochain entries).
    pub trace_length: usize,

    // --- Phase Analysis (entropy-based reasoning phase tracking) ---
    /// Per-transition entropy deltas: ΔS[i] = S[i+1] - S[i].
    #[serde(default)]
    pub entropy_deltas: Vec<f64>,
    /// Per-transition phase labels: "+1" = EXPAND, "0" = NEUTRAL, "-1" = CONTRACT.
    #[serde(default)]
    pub phase_labels: Vec<String>,
    /// Whether the phase sequence is valid (EXPAND* → CONTRACT*, no re-expansion).
    #[serde(default)]
    pub phase_valid: bool,
    /// Threshold used for phase classification.
    #[serde(default)]
    pub phase_threshold: f64,
    /// Number of sign flips in the cochain.
    #[serde(default)]
    pub sign_flips: usize,

    // --- Semantic Continuity (cosine similarity gating) ---
    /// Per-transition cosine similarity: sim(ψ_i, ψ_{i+1}).
    #[serde(default)]
    pub semantic_similarities: Vec<f64>,
    /// Per-transition task shift flag: sim < τ_sem.
    #[serde(default)]
    pub task_shifts: Vec<bool>,
    /// Phase validity WITH semantic gating (Contract→Expand allowed at task shifts).
    #[serde(default)]
    pub phase_valid_gated: bool,
    /// Semantic similarity threshold for task shift detection.
    #[serde(default)]
    pub tau_sem: f64,
    /// Number of task shifts detected.
    #[serde(default)]
    pub task_shift_count: usize,

    // --- Boundary Audit (Γ₂ split: smooth interior + spike) ---
    /// B_max: magnitude of the largest ΔS spike.
    #[serde(default)]
    pub b_max: f64,
    /// Index of the boundary transition.
    #[serde(default)]
    pub boundary_idx: usize,
    /// Whether boundary is at the final step.
    #[serde(default)]
    pub boundary_at_final: bool,
    /// Γ₂_smooth: mean variation over non-boundary transitions.
    #[serde(default)]
    pub gamma2_smooth: f64,
    /// Number of boundary events (|ΔS| spike + semantic discontinuity).
    #[serde(default)]
    pub boundary_count: usize,
    /// Good trace signature: stable interior + single final boundary.
    #[serde(default)]
    pub good_trace_signature: bool,

    // --- Algebraic Invariants (Commutant Dimension) ---
    /// Algebraic invariant check output across sliding windows of density matrices.
    #[serde(default)]
    pub algebraic_audit:
        Option<crate::obstruction_engine::algebra::homological::transition_scorer::AlgebraicAudit>,
}

// ---------------------------------------------------------------------------
// Evaluation Graph
// ---------------------------------------------------------------------------

/// Directed graph of the evaluation structure.
///
/// Nodes are evaluation steps, edges are logical dependencies.
/// Topology classification: "linear", "branching_dag", "cyclic", etc.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvaluationGraph {
    pub num_nodes: usize,
    pub edges: Vec<(usize, usize)>,
    pub node_labels: Vec<NodeLabel>,
    pub topology: String,
    pub branch_points: Vec<usize>,
    pub merge_points: Vec<usize>,
    pub dead_ends: Vec<usize>,
    pub graph_hash: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NodeLabel {
    pub index: usize,
    pub label: String,
}

// ---------------------------------------------------------------------------
// Pipeline Stage
// ---------------------------------------------------------------------------

/// A single stage in the pipeline execution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceStage {
    pub stage: String,
    pub code_origin: String,
    pub phi_before: Option<f64>,
    pub phi_after: Option<f64>,
    pub invariants: serde_json::Value,
    pub details: serde_json::Value,
}

// ---------------------------------------------------------------------------
// Pharmacy Integration
// ---------------------------------------------------------------------------

/// A motif detected during this run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MotifDetected {
    pub subgraph_signature: String,
    pub motif_score: f64,
    pub primary_trap_detector: String,
}

/// A pharmacy action applied during this run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PharmacyAction {
    pub action_type: String,
    pub anti_morphism_id: String,
    pub phi_reduction: Option<f64>,
    pub success: bool,
}

// ---------------------------------------------------------------------------
// Builder
// ---------------------------------------------------------------------------

impl RunTrace {
    /// Create a new trace with minimal required fields.
    /// All optional fields default to None/empty.
    pub fn new(
        run_id: String,
        timestamp_utc: String,
        test_name: String,
        model: String,
        fingerprint: String,
        prompt_length: usize,
        prompt_text: String,
    ) -> Self {
        Self {
            run_id,
            timestamp_utc,
            test_name,
            model,
            fingerprint,
            prompt_length,
            prompt_text,
            perception: PerceptionSnapshot::default(),
            forge_sbe: None,
            sieve_sbe: None,
            quip_sbe: None,
            step_sbe_snapshots: Vec::new(),
            stages: Vec::new(),
            verdict: VerdictRecord::default(),
            evaluation_graph: None,
            system_version: None,
            antibody_set_hash: None,
            tower_hash: None,
            tower_lambda_count: None,
            immune_ref: None,
            immune_status: None,
            immune_anomaly_count: None,
            immune_antibodies_fired: None,
            immune_antibodies_names: None,
            derived_operators: None,
            structural_phi_1: None,
            structural_c2: None,
            structural_b_score: None,
            structural_coercion_events: None,
            structural_fabrication_detected: None,
            structural_declared_repairs: None,
            structural_lifts_used: None,
            structural_b_types: None,
            obstruction_diagnostics: None,
            cot_step_texts: Vec::new(),
            success: false,
        }
    }

    /// Set the perception snapshot.
    pub fn with_perception(mut self, perception: PerceptionSnapshot) -> Self {
        self.perception = perception;
        self
    }

    /// Set the forge (input prompt) SBE checkpoint.
    pub fn with_forge_sbe(mut self, sbe: SbeSnapshot) -> Self {
        self.forge_sbe = Some(sbe);
        self
    }

    /// Set the sieve main (output post-validation) SBE checkpoint.
    pub fn with_sieve_sbe(mut self, sbe: SbeSnapshot) -> Self {
        self.sieve_sbe = Some(sbe);
        self
    }

    /// Set the QUIP SBE checkpoint.
    pub fn with_quip_sbe(mut self, sbe: SbeSnapshot) -> Self {
        self.quip_sbe = Some(sbe);
        self
    }

    /// Set the verdict.
    pub fn with_verdict(mut self, verdict: VerdictRecord) -> Self {
        self.success = verdict.verdict == "PROMOTED"
            || verdict.verdict == "CRYSTALLIZED"
            || verdict.verdict == "DIAMOND";
        self.verdict = verdict;
        self
    }

    /// Set the evaluation graph.
    pub fn with_evaluation_graph(mut self, graph: EvaluationGraph) -> Self {
        self.evaluation_graph = Some(graph);
        self
    }

    /// Add a pipeline stage.
    pub fn push_stage(&mut self, stage: TraceStage) {
        self.stages.push(stage);
    }

    /// Link this RunTrace to its UISTS ImmuneTrace by run_id.
    pub fn with_immune_ref(mut self, immune_run_id: impl Into<String>) -> Self {
        self.immune_ref = Some(immune_run_id.into());
        self
    }

    /// Set the obstruction diagnostics (Φ₁ / Γ₂ / Ξ metrics).
    pub fn with_obstruction_diagnostics(mut self, diag: ObstructionDiagnostics) -> Self {
        self.obstruction_diagnostics = Some(diag);
        self
    }
}
