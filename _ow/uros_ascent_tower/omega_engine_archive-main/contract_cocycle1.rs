use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Cocycle1ValidityWitness {
    pub dimension: usize,
    pub l1_norm: f64,
}

impl ValidationWitness for Cocycle1ValidityWitness {
    fn property(&self) -> &'static str {
        "cocycle1_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Cocycle1ValidityViolation {
    InvalidInnerCochain,
}

impl ValidationViolation for Cocycle1ValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidInnerCochain => "INVALID_INNER_COCHAIN",
        }
    }
}
