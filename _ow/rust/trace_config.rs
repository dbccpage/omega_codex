use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceConfigError {
    #[error("target_base_dir cannot be empty")]
    EmptyBaseDir,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceConfig {
    pub(crate) trace_enabled: bool,
    pub(crate) narrative_enabled: bool,
    pub(crate) target_base_dir: PathBuf,
}

impl TraceConfig {
    pub fn new(
        trace_enabled: bool,
        narrative_enabled: bool,
        target_base_dir: PathBuf,
    ) -> Result<Self, TraceConfigError> {
        if target_base_dir.as_os_str().is_empty() {
            return Err(TraceConfigError::EmptyBaseDir);
        }
        Ok(Self {
            trace_enabled,
            narrative_enabled,
            target_base_dir,
        })
    }

    pub fn trace_enabled(&self) -> bool {
        self.trace_enabled
    }
    pub fn narrative_enabled(&self) -> bool {
        self.narrative_enabled
    }
    pub fn target_base_dir(&self) -> &PathBuf {
        &self.target_base_dir
    }
}

impl Sealed for TraceConfig {}
impl BaseType for TraceConfig {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
