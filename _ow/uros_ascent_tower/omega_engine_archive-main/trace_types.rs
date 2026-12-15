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
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef =
            crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(
        &self,
    ) -> Result<
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness,
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation,
    > {
        Ok(
            crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness {
                validation_id: "default_stub",
            },
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceArtifactIdError {
    #[error("test_name must be non-empty")]
    EmptyTestName,
    #[error("timestamp must contain underscore separator")]
    InvalidTimestamp,
    #[error("run id must be non-empty")]
    EmptyRunId,
    #[error("verdict must be satisfied or failed")]
    InvalidVerdict,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceArtifactId {
    pub(crate) test_name: String,
    pub(crate) timestamp_compact: String,
    pub(crate) run_id_short: String,
    pub(crate) verdict: String,
}

impl TraceArtifactId {
    pub fn new(
        test_name: String,
        timestamp_compact: String,
        run_id_short: String,
        verdict: String,
    ) -> Result<Self, TraceArtifactIdError> {
        if test_name.is_empty() {
            return Err(TraceArtifactIdError::EmptyTestName);
        }
        if !timestamp_compact.contains('_') {
            return Err(TraceArtifactIdError::InvalidTimestamp);
        }
        if run_id_short.is_empty() {
            return Err(TraceArtifactIdError::EmptyRunId);
        }
        if verdict != "satisfied" && verdict != "failed" {
            return Err(TraceArtifactIdError::InvalidVerdict);
        }

        Ok(Self {
            test_name,
            timestamp_compact,
            run_id_short,
            verdict,
        })
    }

    pub fn test_name(&self) -> &str {
        &self.test_name
    }
    pub fn timestamp_compact(&self) -> &str {
        &self.timestamp_compact
    }
    pub fn run_id_short(&self) -> &str {
        &self.run_id_short
    }
    pub fn verdict(&self) -> &str {
        &self.verdict
    }

    pub fn filename_base(&self) -> String {
        format!(
            "uns_{}__{}__{}__{}",
            self.test_name, self.verdict, self.timestamp_compact, self.run_id_short
        )
    }
}

impl Sealed for TraceArtifactId {}
impl BaseType for TraceArtifactId {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef =
            crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(
        &self,
    ) -> Result<
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness,
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation,
    > {
        Ok(
            crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness {
                validation_id: "default_stub",
            },
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TracePathsError {
    #[error("trace path must have .json extension")]
    TraceNotJson,
    #[error("narrative path must have .md extension")]
    NarrativeNotMd,
    #[error("paths must share the same base directory")]
    BaseDirMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TracePaths {
    pub(crate) trace_path: PathBuf,
    pub(crate) narrative_path: PathBuf,
}

impl TracePaths {
    pub fn new(trace_path: PathBuf, narrative_path: PathBuf) -> Result<Self, TracePathsError> {
        if trace_path.extension().and_then(|s| s.to_str()) != Some("json") {
            return Err(TracePathsError::TraceNotJson);
        }
        if narrative_path.extension().and_then(|s| s.to_str()) != Some("md") {
            return Err(TracePathsError::NarrativeNotMd);
        }
        Ok(Self {
            trace_path,
            narrative_path,
        })
    }

    pub fn trace_path(&self) -> &PathBuf {
        &self.trace_path
    }
    pub fn narrative_path(&self) -> &PathBuf {
        &self.narrative_path
    }
}

impl Sealed for TracePaths {}
impl BaseType for TracePaths {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef =
            crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(
        &self,
    ) -> Result<
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness,
        crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation,
    > {
        Ok(
            crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness {
                validation_id: "default_stub",
            },
        )
    }
}
