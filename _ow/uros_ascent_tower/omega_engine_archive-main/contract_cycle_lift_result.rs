use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleLiftResultValidityWitness;

impl ValidationWitness for CycleLiftResultValidityWitness {
    fn property(&self) -> &'static str {
        "structural_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum CycleLiftResultValidityViolation {
    ZeroAddedNodes,
    ZeroAddedEdges,
    CreatedNodeNamesLengthMismatch,
}

impl ValidationViolation for CycleLiftResultValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::ZeroAddedNodes => "ZERO_ADDED_NODES",
            Self::ZeroAddedEdges => "ZERO_ADDED_EDGES",
            Self::CreatedNodeNamesLengthMismatch => "CREATED_NODE_NAMES_LENGTH_MISMATCH",
        }
    }
}
