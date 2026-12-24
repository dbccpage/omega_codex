use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Cycle1ValidityWitness {
    pub dimension: usize,
    pub l1_norm: f64,
}

impl ValidationWitness for Cycle1ValidityWitness {
    fn property(&self) -> &'static str {
        "cycle1_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Cycle1ValidityViolation {
    InvalidInnerChain,
}

impl ValidationViolation for Cycle1ValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidInnerChain => "INVALID_INNER_CHAIN",
        }
    }
}
