use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TracePathsWitness;
impl ValidationWitness for TracePathsWitness {
    fn property(&self) -> &'static str {
        "trace_paths_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TracePathsViolation {
    TraceNotJson,
    NarrativeNotMd,
}
impl ValidationViolation for TracePathsViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::TraceNotJson => "TRACE_NOT_JSON",
            Self::NarrativeNotMd => "NARRATIVE_NOT_MD",
        }
    }
}
