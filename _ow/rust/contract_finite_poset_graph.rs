use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FinitePosetGraphValidityWitness {
    pub num_nodes: usize,
    pub num_edges: usize,
}

impl ValidationWitness for FinitePosetGraphValidityWitness {
    fn property(&self) -> &'static str {
        "finite_poset_graph_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum FinitePosetGraphValidityViolation {
    NodeCountMismatch,
    InvalidNodeIndex,
    IndexOutOfRange { node: usize, limit: usize },
    SelfLoop { node: usize },
    DuplicateEdge { source: usize, target: usize },
}

impl ValidationViolation for FinitePosetGraphValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NodeCountMismatch => "NODE_COUNT_MISMATCH",
            Self::InvalidNodeIndex => "INVALID_NODE_INDEX",
            Self::IndexOutOfRange { .. } => "INDEX_OUT_OF_RANGE",
            Self::SelfLoop { .. } => "SELF_LOOP",
            Self::DuplicateEdge { .. } => "DUPLICATE_EDGE",
        }
    }
}
