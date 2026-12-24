use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleLiftSpecValidityWitness;

impl ValidationWitness for CycleLiftSpecValidityWitness {
    fn property(&self) -> &'static str {
        "structural_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum CycleLiftSpecValidityViolation {
    CycleTooShort,
    NonFiniteLiftScale,
}

impl ValidationViolation for CycleLiftSpecValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::CycleTooShort => "CYCLE_TOO_SHORT",
            Self::NonFiniteLiftScale => "NON_FINITE_LIFT_SCALE",
        }
    }
}
