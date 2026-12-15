use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TracePathsError {
    #[error("trace path must have .json extension")]
    TraceNotJson,
    #[error("narrative path must have .md extension")]
    NarrativeNotMd,
    #[error("paths must share the same base directory")]
    BaseDirMismatch,
    #[error("trace path must start with trace_")]
    MissingTracePrefix,
    #[error("narrative path must start with uns_")]
    MissingNarrativePrefix,
    #[error("basenames must match exactly")]
    BasenameMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceArtifactPair {
    pub(crate) trace_path: PathBuf,
    pub(crate) narrative_path: PathBuf,
}

impl TraceArtifactPair {
    pub fn new(trace_path: PathBuf, narrative_path: PathBuf) -> Result<Self, TracePathsError> {
        if trace_path.extension().and_then(|s| s.to_str()) != Some("json") {
            return Err(TracePathsError::TraceNotJson);
        }
        if narrative_path.extension().and_then(|s| s.to_str()) != Some("md") {
            return Err(TracePathsError::NarrativeNotMd);
        }
        if trace_path.parent() != narrative_path.parent() {
            return Err(TracePathsError::BaseDirMismatch);
        }

        let trace_stem = trace_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        let narrative_stem = narrative_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");

        if !trace_stem.starts_with("trace_") {
            return Err(TracePathsError::MissingTracePrefix);
        }
        if !narrative_stem.starts_with("uns_") {
            return Err(TracePathsError::MissingNarrativePrefix);
        }

        if trace_stem[6..] != narrative_stem[4..] {
            return Err(TracePathsError::BasenameMismatch);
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

impl Sealed for TraceArtifactPair {}
impl BaseType for TraceArtifactPair {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
