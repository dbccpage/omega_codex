use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceArtifactIdWitness;
impl ValidationWitness for TraceArtifactIdWitness {
    fn property(&self) -> &'static str {
        "trace_artifact_id_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TraceArtifactIdViolation {
    EmptyTestName,
    EmptyRunId,
    InvalidVerdict,
}
impl ValidationViolation for TraceArtifactIdViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyTestName => "EMPTY_TEST_NAME",
            Self::EmptyRunId => "EMPTY_RUN_ID",
            Self::InvalidVerdict => "INVALID_VERDICT",
        }
    }
}
