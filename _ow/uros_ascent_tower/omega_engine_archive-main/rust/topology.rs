// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__topology.rs bytes=2034 sha256=a4dbb52c154a5264995eab3647beb6c6575e7da6e16bbf88916326cd8a41389c
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::FinitePosetGraph;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Topology {
    Independent { edge_count: usize },
    Graph(FinitePosetGraph),
}

impl Sealed for Topology {}
impl BaseType for Topology {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl From<FinitePosetGraph> for Topology {
    fn from(graph: FinitePosetGraph) -> Self {
        Self::Graph(graph)
    }
}

impl Topology {
    pub fn edge_count(&self) -> usize {
        match self {
            Self::Independent { edge_count } => *edge_count,
            Self::Graph(graph) => graph.num_edges(),
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            Self::Independent { .. } => 0,
            Self::Graph(graph) => graph.num_nodes(),
        }
    }

    pub fn edges(&self) -> &[(usize, usize)] {
        match self {
            Self::Independent { .. } => &[],
            Self::Graph(graph) => graph.edges(),
        }
    }

    pub fn graph(&self) -> Option<&FinitePosetGraph> {
        match self {
            Self::Independent { .. } => None,
            Self::Graph(graph) => Some(graph),
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__topology.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__render__topology.rs bytes=1198 sha256=5e9fe18b29399015d3a473f73c1657ed5af78048f2b46f8c024fa8da9fb92abe
//! Topological rendering utilities.
//!
//! Converts diagnostic topology classifications into human-readable descriptions.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Phi_1 and Xi.

use crate::obstruction_engine::observables::topology_lift::TopologicalSpace;

/// Render a human-readable description of a topology basis.
///
/// Diagnostic only.
pub fn render_basis_description(space_type: &TopologicalSpace) -> String {
    match space_type {
        TopologicalSpace::Discrete => "All singleton sets".to_string(),
        TopologicalSpace::Metric => "Open balls B(x, r) = { y : d(x,y) < r }".to_string(),
        TopologicalSpace::Hausdorff => "Separating neighborhoods for distinct points".to_string(),
        TopologicalSpace::CompactHausdorff => {
            "Finite subcover exists for every open cover".to_string()
        }
        _ => "Standard basis".to_string(),
    }
}

#[deprecated(note = "Use render_basis_description; rendering only.")]
pub fn get_basis_description(space_type: &TopologicalSpace) -> String {
    render_basis_description(space_type)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__render__topology.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__topology.rs bytes=1086 sha256=68bef6495ed14b59c634d13f509d36ecb9e18d11eb491989a08aa2341f89e80f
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__topology.rs
