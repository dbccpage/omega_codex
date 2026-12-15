use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CochainValidityWitness {
    pub dimension: usize,
}

impl ValidationWitness for CochainValidityWitness {
    fn property(&self) -> &'static str {
        "cochain_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CochainValidityViolation {
    DimensionMismatch { expected: usize, actual: usize },
    NonFiniteCoefficient { index: usize },
}

impl ValidationViolation for CochainValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::DimensionMismatch { .. } => "DIMENSION_MISMATCH",
            Self::NonFiniteCoefficient { .. } => "NON_FINITE_COEFFICIENT",
        }
    }
}
