use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceConfigWitness;
impl ValidationWitness for TraceConfigWitness {
    fn property(&self) -> &'static str {
        "trace_config_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TraceConfigViolation {
    EmptyBaseDir,
    NoOutputsEnabled,
}
impl ValidationViolation for TraceConfigViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyBaseDir => "EMPTY_BASE_DIR",
            Self::NoOutputsEnabled => "NO_OUTPUTS_ENABLED",
        }
    }
}
