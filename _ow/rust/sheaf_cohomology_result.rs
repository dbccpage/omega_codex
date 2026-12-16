use serde::{Deserialize, Serialize};

/// Result of sheaf cohomology analysis via SVD computation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafCohomologyResult {
    /// Dimension of C⁰ (zero-cochains: all valid output assignments)
    pub c0_dim: usize,
    /// Dimension of C¹ (one-cochains: edge output choices)
    pub c1_dim: usize,
    /// Dimension of ker(D) — the zeroth cohomology group H⁰
    pub h0_dim: usize,
    /// Whether the space is topologically disconnected/separated (H⁰ > 1).
    pub is_separated: bool,
    /// Singular values of the coboundary matrix (for diagnostics)
    pub singular_values: Vec<f64>,
    /// Whether the numerical SVD completed and produced the rank witness.
    pub converged: bool,
    /// Largest singular value treated as part of the numerical kernel.
    pub residual: f64,
    /// Rank cutoff tolerance used by the SVD solver.
    pub tolerance_used: f64,
}
