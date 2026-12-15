//! Graph topology diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

// Re-export the canonical definition to avoid duplication.
pub use super::graph_topology::GraphTopologyDiagnostic;

#[deprecated(note = "Use GraphTopologyDiagnostic; integer homology is diagnostic only.")]
pub type GraphHomology = GraphTopologyDiagnostic;

#[derive(Debug, Clone, Default)]
pub struct DirectedCycleDiagnostic {
    /// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
    pub has_cycles_flag: bool,
    pub scc_count: usize,
    pub cyclic_nodes: Vec<usize>,
}

impl DirectedCycleDiagnostic {
    pub fn new(has_cycles_flag: bool, scc_count: usize, cyclic_nodes: Vec<usize>) -> Self {
        Self {
            has_cycles_flag,
            scc_count,
            cyclic_nodes,
        }
    }
}

#[deprecated(note = "Use DirectedCycleDiagnostic; diagnostics only.")]
pub type DirectedCycleMetrics = DirectedCycleDiagnostic;
