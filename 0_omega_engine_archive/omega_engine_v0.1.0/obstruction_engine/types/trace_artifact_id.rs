use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceArtifactIdError {
    #[error("test_name must be non-empty")]
    EmptyTestName,
    #[error("run id must be non-empty")]
    EmptyRunId,
    #[error("verdict must be satisfied or failed")]
    InvalidVerdict,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceArtifactId {
    pub(crate) test_name: String,
    pub(crate) run_id_short: String,
    pub(crate) verdict: String,
}

impl TraceArtifactId {
    pub fn new(
        test_name: String,
        run_id_short: String,
        verdict: String,
    ) -> Result<Self, TraceArtifactIdError> {
        if test_name.is_empty() {
            return Err(TraceArtifactIdError::EmptyTestName);
        }
        if run_id_short.is_empty() {
            return Err(TraceArtifactIdError::EmptyRunId);
        }
        if verdict != "satisfied" && verdict != "failed" {
            return Err(TraceArtifactIdError::InvalidVerdict);
        }

        Ok(Self {
            test_name,
            run_id_short,
            verdict,
        })
    }

    pub fn test_name(&self) -> &str {
        &self.test_name
    }
    pub fn run_id_short(&self) -> &str {
        &self.run_id_short
    }
    pub fn verdict(&self) -> &str {
        &self.verdict
    }

    pub fn filename_base(&self) -> String {
        format!(
            "{}__{}__{}",
            self.test_name, self.verdict, self.run_id_short
        )
    }
}

impl Sealed for TraceArtifactId {}
impl BaseType for TraceArtifactId {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
