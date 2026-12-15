//! Graph diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - reward
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BipartiteGraphDiagnostic {
    /// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
    pub is_bipartite: bool,

    pub cycle_rank: usize,
    pub connected_components: usize,
    pub n_edges: usize,

    pub same_color_edge_count: usize,

    /// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
    pub bipartite_quality_diagnostic: f64,

    /// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
    pub frustration_ratio_diagnostic: f64,
}

#[deprecated(note = "Use BipartiteGraphDiagnostic; diagnostics only.")]
pub type BipartiteGraphSummary = BipartiteGraphDiagnostic;
