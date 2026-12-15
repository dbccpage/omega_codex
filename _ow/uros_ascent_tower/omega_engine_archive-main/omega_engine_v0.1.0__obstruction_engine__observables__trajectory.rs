//! Trajectory diagnostics.
//!
//! Signal-only. MUST NOT be used for candidate acceptance,
//! ranking, reward, pruning, or descent.
//!
//! Descent is governed only by Φ₁ and Ξ.

#[derive(Debug, Clone)]
pub struct TrajectoryDiagnostic {
    pub n_states: usize,

    pub step_trace_distances: Vec<f64>,
    pub step_bures_distances: Vec<f64>,
    pub step_fidelities: Vec<f64>,
    pub step_qfi_speeds: Vec<f64>,

    pub qfi_path_length: f64,

    pub purities: Vec<f64>,
    pub entropies: Vec<f64>,
    pub purity_drift: Vec<f64>,
    pub entropy_drift: Vec<f64>,

    pub commutator_magnitudes: Vec<f64>,

    pub total_trace_drift: f64,
    pub total_bures_drift: f64,
    pub path_length_trace: f64,
    pub path_length_bures: f64,

    pub geodesic_curvature: f64,
    pub curvature_ratio: f64,

    /// Diagnostic flag only. MUST NOT be used for acceptance,
    /// rejection, ranking, or branching.
    pub has_collapse: bool,

    pub max_step_index: usize,
    pub max_step_distance: f64,
}

#[deprecated(note = "Use TrajectoryDiagnostic; diagnostics only.")]
pub type TrajectoryAnalysis = TrajectoryDiagnostic;
