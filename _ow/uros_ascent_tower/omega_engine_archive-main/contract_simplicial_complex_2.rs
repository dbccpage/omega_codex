use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialComplex2ValidityWitness {
    pub num_nodes: usize,
    pub num_edges: usize,
    pub num_faces: usize,
}

impl ValidationWitness for SimplicialComplex2ValidityWitness {
    fn property(&self) -> &'static str {
        "simplicial_complex_2_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum SimplicialComplex2ValidityViolation {
    VertexOutOfRange {
        vertex: usize,
        limit: usize,
    },
    DegenerateFace {
        v0: usize,
        v1: usize,
        v2: usize,
    },
    DuplicateFace {
        v0: usize,
        v1: usize,
        v2: usize,
    },
    MissingEdge {
        v0: usize,
        v1: usize,
        v2: usize,
        edge_u: usize,
        edge_v: usize,
    },
    GraphValidityError,
}

impl ValidationViolation for SimplicialComplex2ValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::VertexOutOfRange { .. } => "VERTEX_OUT_OF_RANGE",
            Self::DegenerateFace { .. } => "DEGENERATE_FACE",
            Self::DuplicateFace { .. } => "DUPLICATE_FACE",
            Self::MissingEdge { .. } => "MISSING_EDGE",
            Self::GraphValidityError => "GRAPH_VALIDITY_ERROR",
        }
    }
}
