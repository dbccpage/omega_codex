use crate::obstruction_engine::runtime::narrative::render_narrative;
use crate::obstruction_engine::runtime::trace::RunTrace;
use crate::obstruction_engine::runtime::trace_policy::{build_trace_artifact_id, build_trace_paths};
use crate::obstruction_engine::types::trace_artifact_id::TraceArtifactIdError;
use crate::obstruction_engine::types::trace_config::TraceConfig;
use crate::obstruction_engine::types::trace_paths::TracePathsError;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, thiserror::Error)]
pub enum TraceWriteError {
    #[error("io error: {0}")]
    Io(#[from] std::io::Error),

    #[error("serialization error: {0}")]
    Serde(#[from] serde_json::Error),

    #[error("artifact id policy error: {0}")]
    ArtifactId(#[from] TraceArtifactIdError),

    #[error("trace paths policy error: {0}")]
    Paths(#[from] TracePathsError),
}

pub fn write_bytes(path: &PathBuf, bytes: &[u8]) -> Result<(), std::io::Error> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, bytes)
}

/// Render the trace as pretty-printed JSON.
pub fn render_trace_json(trace: &RunTrace) -> Result<Vec<u8>, serde_json::Error> {
    serde_json::to_vec_pretty(trace)
}

/// Render the trace as a single-line JSONL entry (for appending to unified_oe_trace.jsonl).
pub fn render_trace_jsonl(trace: &RunTrace) -> Result<Vec<u8>, serde_json::Error> {
    let mut bytes = serde_json::to_vec(trace)?;
    bytes.push(b'\n');
    Ok(bytes)
}

/// Write both the JSON trace and the Markdown narrative to disk.
pub fn write_trace(trace: &RunTrace, config: &TraceConfig) -> Result<(), TraceWriteError> {
    if !config.trace_enabled() && !config.narrative_enabled() {
        return Ok(());
    }

    let artifact_id = build_trace_artifact_id(trace)?;
    let pair = build_trace_paths(config, &artifact_id)?;

    let json_bytes = if config.trace_enabled() {
        render_trace_json(trace)?
    } else {
        vec![]
    };

    let md_string = if config.narrative_enabled() {
        render_narrative(trace)?
    } else {
        "".to_string()
    };

    let mut trace_written = false;

    if config.trace_enabled() {
        write_bytes(pair.trace_path(), &json_bytes)?;
        trace_written = true;
    }

    if config.narrative_enabled() {
        if let Err(e) = write_bytes(pair.narrative_path(), md_string.as_bytes()) {
            if trace_written {
                let _ = std::fs::remove_file(pair.trace_path());
            }
            return Err(e.into());
        }
    }

    Ok(())
}

/// Append a JSONL line to the unified trace file.
pub fn append_to_unified_trace(
    trace: &RunTrace,
    unified_trace_path: &PathBuf,
) -> Result<(), TraceWriteError> {
    use std::io::Write;

    if let Some(parent) = unified_trace_path.parent() {
        fs::create_dir_all(parent)?;
    }

    let jsonl_bytes = render_trace_jsonl(trace)?;

    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(unified_trace_path)?;

    file.write_all(&jsonl_bytes)?;

    Ok(())
}
