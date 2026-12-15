use crate::obstruction_engine::runtime::trace::RunTrace;
use crate::obstruction_engine::types::trace_artifact_id::{TraceArtifactId, TraceArtifactIdError};
use crate::obstruction_engine::types::trace_config::TraceConfig;
use crate::obstruction_engine::types::trace_paths::{TraceArtifactPair, TracePathsError};

pub fn sanitize_filename_component(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut prev_underscore = false;

    for ch in input.chars() {
        let mapped = if ch.is_ascii_alphanumeric() {
            ch.to_ascii_lowercase()
        } else {
            '_'
        };
        if mapped == '_' {
            if !prev_underscore {
                out.push('_');
                prev_underscore = true;
            }
        } else {
            out.push(mapped);
            prev_underscore = false;
        }
    }

    out.trim_matches('_').to_string()
}

pub fn build_trace_artifact_id(trace: &RunTrace) -> Result<TraceArtifactId, TraceArtifactIdError> {
    let verdict = if trace.success { "satisfied" } else { "failed" }.to_string();
    let test_name = sanitize_filename_component(&trace.test_name);
    // Use last 16 chars to capture hash+GUID suffix for uniqueness
    let id_len = trace.run_id.len();
    let short_id = if id_len > 16 {
        trace.run_id[id_len - 16..].to_string()
    } else {
        trace.run_id.clone()
    };

    TraceArtifactId::new(test_name, short_id, verdict)
}

pub fn build_trace_paths(
    config: &TraceConfig,
    artifact_id: &TraceArtifactId,
) -> Result<TraceArtifactPair, TracePathsError> {
    let filename_base = artifact_id.filename_base();

    // As per user feedback, place them all in the same folder (.intelligence/.traces)
    let dir = config
        .target_base_dir()
        .join(".intelligence")
        .join(".traces");

    let trace_path = dir.join(format!("trace_{}.json", filename_base));
    let narrative_path = dir.join(format!("uns_{}.md", filename_base));

    TraceArtifactPair::new(trace_path, narrative_path)
}
