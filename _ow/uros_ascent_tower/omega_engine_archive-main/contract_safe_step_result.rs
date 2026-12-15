use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SafeStepResultWitness;
impl ValidationWitness for SafeStepResultWitness {
    fn property(&self) -> &'static str {
        "safe_step_result_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum SafeStepResultViolation {
    NonFiniteStep,
    NonFiniteMaxSv,
    NegativeMaxSv,
    ZeroDimension,
    StepOutOfRange,
}

impl ValidationViolation for SafeStepResultViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteStep => "NON_FINITE_STEP",
            Self::NonFiniteMaxSv => "NON_FINITE_MAX_SV",
            Self::NegativeMaxSv => "NEGATIVE_MAX_SV",
            Self::ZeroDimension => "ZERO_DIMENSION",
            Self::StepOutOfRange => "STEP_OUT_OF_RANGE",
        }
    }
}
