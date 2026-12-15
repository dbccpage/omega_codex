use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TopologyValidationWitness {
    Independent { edge_count: usize },
    Graph { num_nodes: usize, num_edges: usize },
}

impl ValidationWitness for TopologyValidationWitness {
    fn property(&self) -> &'static str {
        "topology_structural_admissibility"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum TopologyValidationViolation {
    InvalidIndependentEdgeCount { edge_count: usize },
    GraphNodeCountMismatch,
    GraphInvalidNodeIndex,
    GraphIndexOutOfRange,
    GraphSelfLoop,
    GraphDuplicateEdge,
}

impl ValidationViolation for TopologyValidationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidIndependentEdgeCount { .. } => "InvalidIndependentEdgeCount",
            Self::GraphNodeCountMismatch => "GraphNodeCountMismatch",
            Self::GraphInvalidNodeIndex => "GraphInvalidNodeIndex",
            Self::GraphIndexOutOfRange => "GraphIndexOutOfRange",
            Self::GraphSelfLoop => "GraphSelfLoop",
            Self::GraphDuplicateEdge => "GraphDuplicateEdge",
        }
    }
}
