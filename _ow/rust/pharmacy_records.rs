//! Append-only JSONL-serializable observation records for the Pharmacy mining surface.
//!
//! Runtime QUIP/PIIS writes only to `.compost` and `.mines`.
//! Promoted artifacts live in `.library`, `.knowledge`, `.structural_antibodies`
//! and are populated offline, never by runtime.

use serde::{Deserialize, Serialize};

// ─── Compost Observations (failed / obstructed / unstable runs) ──────────────

/// A raw observation record written to `.pharmacy/.compost/` when a pipeline
/// run produces a non-Diamond verdict (Coal, Goo, Void) or triggers PIIS anomalies.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptCompostObservation {
    pub run_id: String,
    pub prompt_id: String,
    pub timestamp_utc: String,
    pub domain_tag: Option<String>,
    pub geometry_signature: GeometrySignature,
    pub quip_metrics: QuipMetricsSnapshot,
    pub failure_class: FailureClass,
    pub source_subsystem: String,
}

/// Compact geometry fingerprint for a prompt run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeometrySignature {
    pub node_count: usize,
    pub edge_count: usize,
    pub phi: f64,
    pub verdict: String,
}

/// QUIP density-matrix metrics at observation time.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuipMetricsSnapshot {
    pub purity: Option<f64>,
    pub entropy: Option<f64>,
    pub l1_coherence: Option<f64>,
    pub fidelity: Option<f64>,
    pub spectral_gap: Option<f64>,
    pub dimension: usize,
}

/// Classification of why this run was composted.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum FailureClass {
    /// Φ > 0 but no repair path (Coal that never resolved).
    UnresolvedObstruction,
    /// Pipeline reached Goo — stuck with no progress.
    Stagnation,
    /// Ill-formed inputs or topology (Void).
    IllFormed,
    /// PIIS anomaly detected (divergence, interference).
    ImmuneAnomaly { anomaly_count: usize },
    /// Antibody guard fired.
    AntibodyTriggered { antibody_count: usize },
}

// ─── Motif / Anomaly Observations (node-failure or trajectory-failure) ───────

/// A raw observation record written to `.pharmacy/.mines/` when PIIS detects
/// a trajectory anomaly (divergence, interference, coherence spike).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NodeFailureMotifObservation {
    pub run_id: String,
    pub prompt_id: String,
    pub timestamp_utc: String,
    pub step_idx: usize,
    pub anomaly_kind: String,
    pub node_labels: Vec<String>,
    pub density_delta: DensityDelta,
    pub source_subsystem: String,
}

/// Change in density metrics that triggered the motif observation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DensityDelta {
    pub entropy_delta: f64,
    pub purity_delta: f64,
    pub coherence_delta: Option<f64>,
}

// ─── Read-side References (promoted assets, loaded at runtime) ───────────────

/// Reference to a promoted structural antibody from `.structural_antibodies/`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructuralAntibodyRef {
    pub antibody_id: String,
    pub source_observation: Option<String>,
}

/// Reference to a promoted prompt from `.knowledge/promoted_prompts/`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromotedPromptRef {
    pub prompt_id: String,
    pub variant_hash: Option<String>,
}

/// Reference to a motif match from the structural evaluation motif library.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RuntimeMotifMatchRef {
    pub motif_id: String,
    pub confidence: f64,
    pub match_step: usize,
}

// ─── JSONL Append Writer ─────────────────────────────────────────────────────

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;

/// Append a single JSONL record to the given file path.
/// Creates parent dirs and the file if they don't exist.
pub fn append_jsonl<T: Serialize>(path: &Path, record: &T) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("Failed to create pharmacy dir: {e}"))?;
    }
    let line =
        serde_json::to_string(record).map_err(|e| format!("Failed to serialize record: {e}"))?;
    let mut file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("Failed to open pharmacy file: {e}"))?;
    writeln!(file, "{}", line).map_err(|e| format!("Failed to write record: {e}"))?;
    Ok(())
}

// ─── Pharmacy Antibody Types (.pharmacy/.antibodies/*.json) ─────────────────

/// A structural antibody loaded from `.pharmacy/.antibodies/*.json`.
/// Matches the JSON schema used by both legacy courage and omega_core.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PharmacyAntibody {
    pub category: String,
    #[serde(rename = "type")]
    pub ab_type: String, // "suppress" | "enforce"
    pub compact: String,
    pub verbose: String,
    #[serde(default)]
    pub source: String,
    #[serde(default = "default_frequency")]
    pub frequency: u32,
    #[serde(default)]
    pub severity: u32,
    pub mutation_rule: Option<MutationRule>,
    #[serde(default)]
    pub created: String,
}

fn default_frequency() -> u32 {
    1
}

/// A mutation rule attached to an antibody that rewrites prompts structurally.
/// This is the Gödel Loop: when a failure pattern triggers, the mutation_rule
/// surgically injects constraints into the prompt.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MutationRule {
    pub description: String,
    #[serde(default = "default_threshold")]
    pub trigger_threshold: u32,
    #[serde(default)]
    pub injection_location: String, // "prepend" | "before_output_spec" | "after_intent"
    #[serde(default)]
    pub injection_text: String,
    #[serde(default)]
    pub poison_phrases: Vec<String>,
}

fn default_threshold() -> u32 {
    3
}

/// Load all pharmacy antibodies from a directory of JSON files.
///
/// Scans `antibodies_dir/*.json` and deserializes each file.
/// Silently skips files that fail to parse.
pub fn load_pharmacy_antibodies(antibodies_dir: &Path) -> Vec<PharmacyAntibody> {
    let mut antibodies = Vec::new();
    if !antibodies_dir.is_dir() {
        return antibodies;
    }

    let mut entries: Vec<_> = match fs::read_dir(antibodies_dir) {
        Ok(rd) => rd.filter_map(|e| e.ok()).collect(),
        Err(_) => return antibodies,
    };
    entries.sort_by_key(|e| e.file_name());

    for entry in entries {
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }
        match fs::read_to_string(&path) {
            Ok(content) => match serde_json::from_str::<PharmacyAntibody>(&content) {
                Ok(ab) => antibodies.push(ab),
                Err(e) => eprintln!("WARN: Failed to parse antibody {:?}: {}", path, e),
            },
            Err(e) => eprintln!("WARN: Failed to read antibody {:?}: {}", path, e),
        }
    }

    antibodies
}

/// Result of matching antibodies against a trace's Φ₁ analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntibodyMatchResult {
    pub matched: Vec<PharmacyAntibody>,
    pub immune_block: String,
    pub total_severity: u32,
}

/// Match loaded antibodies against trace failure indicators.
///
/// This is the Φ₁-driven equivalent of solve.py's frequency-based matching:
/// instead of counting past failures, we structurally derive which antibodies
/// apply based on the current trace's obstruction characteristics.
pub fn match_antibodies_for_trace(
    antibodies: &[PharmacyAntibody],
    phi: f64,
    verdict: &str,
    has_empty_response: bool,
    has_continuous_frame: bool,
) -> AntibodyMatchResult {
    let mut matched = Vec::new();

    for ab in antibodies {
        let applies = match ab.category.as_str() {
            "discrete_continuous_tear" => phi > 0.0 || has_empty_response,
            "obstruction_collapse" => has_empty_response,
            "continuous_frame_hallucination" => has_continuous_frame,
            // Generic: apply if phi > 0 and verdict is not Diamond
            _ => phi > 0.0 && verdict != "Diamond",
        };

        if applies {
            matched.push(ab.clone());
        }
    }

    let total_severity: u32 = matched.iter().map(|ab| ab.severity).sum();
    let immune_block = format_immune_block(&matched);

    AntibodyMatchResult {
        matched,
        immune_block,
        total_severity,
    }
}

/// Format matched antibodies as a compact `<IMMUNE>` XML block.
///
/// ~30 tokens total. LLMs parse XML tags natively.
/// Mirrors the format from solve.py::_format_antibodies_for_llm.
pub fn format_immune_block(antibodies: &[PharmacyAntibody]) -> String {
    if antibodies.is_empty() {
        return String::new();
    }

    let suppress: Vec<&str> = antibodies
        .iter()
        .filter(|ab| ab.ab_type == "suppress")
        .map(|ab| ab.compact.as_str())
        .collect();

    let enforce: Vec<&str> = antibodies
        .iter()
        .filter(|ab| ab.ab_type == "enforce")
        .map(|ab| ab.compact.as_str())
        .collect();

    let mut lines = vec!["<IMMUNE>".to_string()];
    if !suppress.is_empty() {
        lines.push(format!("SUPPRESS: {}", suppress.join(", ")));
    }
    if !enforce.is_empty() {
        lines.push(format!("ENFORCE: {}", enforce.join(", ")));
    }
    lines.push("</IMMUNE>".to_string());
    lines.join("\n")
}
