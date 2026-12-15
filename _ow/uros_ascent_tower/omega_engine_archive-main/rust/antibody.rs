// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__antibody.rs bytes=22992 sha256=cd6e0034cd32fcb060276885f9bc1a443a05ce36d5b2957c91afef75ce21b880
//! --- yaml
//! title: antibody
//! file_name: antibody.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/antibody.rs
//! status: Coal
//! invariance_level: Tier 9 (Biological Physics)
//! logic_system: Subobject Classifier (Omega) with Sheaf Coherence
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.antibody
//! version: 1
//! content_hash: 47f07e60952fd577e437422e815e19f7a146aea8f9e2677813abfd4c078d7524
//! version: 1
//! ---
//!
//! # Typed Antibody Enums
//!
//! Replaces verbose English-string antibodies with typed enums that
//! compress to terse prompt tokens. ~10x token reduction per antibody.
//!
//! Encoding scheme:
//!   Rule       → `R:{code}:s{sev}:f{freq}`
//!   Topology   → `T:{topo}:n{nodes}:e{edges}:{occ}x|{dom_fail}`
//!   NodeFail   → `N:{label}|{mode}`
//!   Geometric  → `G:{kind}|{pattern}`

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Severity
// ---------------------------------------------------------------------------

/// Severity levels for antibody constraints.
/// Numeric values used in score computation: score = frequency * severity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Severity {
    Low = 1,
    Medium = 2,
    High = 3,
    Critical = 5,
}

impl Severity {
    pub fn from_u32(v: u32) -> Self {
        match v {
            0 | 1 => Severity::Low,
            2 => Severity::Medium,
            3 => Severity::High,
            _ => Severity::Critical,
        }
    }

    pub fn as_u32(self) -> u32 {
        self as u32
    }

    pub fn code(self) -> &'static str {
        match self {
            Severity::Low => "s1",
            Severity::Medium => "s2",
            Severity::High => "s3",
            Severity::Critical => "s5",
        }
    }
}

// ---------------------------------------------------------------------------
// FailureCategory
// ---------------------------------------------------------------------------

/// Canonical failure categories + legacy Lean variants.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FailureCategory {
    // Core 7 canonical categories
    NumericError,
    UnitMismatch,
    FormulaMisuse,
    IncompleteCode,
    SyntaxFailure,
    LogicalContradiction,
    DerivationGap,
    // Legacy Lean 4 categories
    TypeclassSynthesisFailure,
    ElaborationError,
    IncompleteProof,
    MathematicalInaccuracy,
    MissingImport,
    UniverseMismatch,
    MissingProof,
    DummyDefinitions,
    FragmentedSubmission,
    TypeclassResolutionError,
    TrivialCounterexample,
    SorryUsed,
    MissingAssumption,
    TypeError,
    NoCode,
    FormatViolation,
    ParseError,
    FalseLemma,
    TautologicalLemma,
    // Cohomological categories
    H1SemanticDetachment,
    H2FormalBoundViolation,
    // Catch-all
    Custom(String),
}

impl FailureCategory {
    /// Short code for prompt compression.
    pub fn code(&self) -> &str {
        match self {
            Self::NumericError => "arith",
            Self::UnitMismatch => "units",
            Self::FormulaMisuse => "formula",
            Self::IncompleteCode => "complete",
            Self::SyntaxFailure => "syntax",
            Self::LogicalContradiction => "logic",
            Self::DerivationGap => "derive",
            Self::TypeclassSynthesisFailure => "tc_synth",
            Self::ElaborationError => "elab",
            Self::IncompleteProof => "proof",
            Self::MathematicalInaccuracy => "math_acc",
            Self::MissingImport => "import",
            Self::UniverseMismatch => "universe",
            Self::MissingProof => "no_proof",
            Self::DummyDefinitions => "no_shim",
            Self::FragmentedSubmission => "frag",
            Self::TypeclassResolutionError => "tc_res",
            Self::TrivialCounterexample => "trivial",
            Self::SorryUsed => "sorry",
            Self::MissingAssumption => "hyp",
            Self::TypeError => "type",
            Self::NoCode => "no_code",
            Self::FormatViolation => "format",
            Self::ParseError => "parse",
            Self::FalseLemma => "false_lem",
            Self::TautologicalLemma => "taut_lem",
            Self::H1SemanticDetachment => "h1_sem",
            Self::H2FormalBoundViolation => "h2_bound",
            Self::Custom(s) => s.as_str(),
        }
    }

    /// Parse from category string (as found in antibody JSON files).
    pub fn from_str(s: &str) -> Self {
        // Try CATEGORY_CODES first (maps category name -> short code)
        // We need the reverse: category name -> enum variant
        match s {
            "NumericError" => Self::NumericError,
            "UnitMismatch" => Self::UnitMismatch,
            "FormulaMisuse" => Self::FormulaMisuse,
            "IncompleteCode" => Self::IncompleteCode,
            "SyntaxFailure" => Self::SyntaxFailure,
            "LogicalContradiction" => Self::LogicalContradiction,
            "DerivationGap" => Self::DerivationGap,
            "typeclass_synthesis_failure" => Self::TypeclassSynthesisFailure,
            "elaboration_error" => Self::ElaborationError,
            "incomplete_proof" => Self::IncompleteProof,
            "mathematical_inaccuracy" => Self::MathematicalInaccuracy,
            "missing_import" => Self::MissingImport,
            "universe_mismatch" => Self::UniverseMismatch,
            "missing_proof" => Self::MissingProof,
            "dummy_definitions" => Self::DummyDefinitions,
            "fragmented_submission" => Self::FragmentedSubmission,
            "typeclass_resolution_error" => Self::TypeclassResolutionError,
            "trivial_counterexample" => Self::TrivialCounterexample,
            "sorry_used" => Self::SorryUsed,
            "missing_assumption" => Self::MissingAssumption,
            "type_error" => Self::TypeError,
            "NO_CODE" => Self::NoCode,
            "FORMAT_VIOLATION" => Self::FormatViolation,
            "parse_error" => Self::ParseError,
            "false_lemma" => Self::FalseLemma,
            "tautological_lemma" => Self::TautologicalLemma,
            "H^1 semantic detachment" => Self::H1SemanticDetachment,
            "H^2 formal bound violation" => Self::H2FormalBoundViolation,
            // Also handle the short codes
            "arith" => Self::NumericError,
            "units" => Self::UnitMismatch,
            "formula" => Self::FormulaMisuse,
            "complete" => Self::IncompleteCode,
            "syntax" => Self::SyntaxFailure,
            "logic" => Self::LogicalContradiction,
            "derive" => Self::DerivationGap,
            "mathematical_error" => Self::MathematicalInaccuracy,
            "incomplete_testing" => Self::IncompleteCode,
            other => Self::Custom(other.to_string()),
        }
    }
}

// ---------------------------------------------------------------------------
// Antibody Enum
// ---------------------------------------------------------------------------

/// Typed antibody — one of four variants, each with structured fields.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Antibody {
    /// Rule-based antibody: derived from failure category frequency.
    Rule {
        category: FailureCategory,
        severity: Severity,
        frequency: u32,
        score: u32,
    },

    /// Topology ban: a recurring graph structure that consistently fails.
    TopologyBan {
        signature: String,
        topology: String,
        occurrences: u32,
        dominant_failure: String,
        severity: Severity,
        n_nodes: u32,
        n_branches: u32,
    },

    /// Node-level failure: a specific reasoning step that fails.
    NodeFailure { label: String, failure_mode: String },

    /// Geometric antibody: extracted from forensics blocks in prompts.
    Geometric { kind: String, pattern: String },
}

impl Antibody {
    /// Compress to terse prompt token.
    pub fn to_prompt(&self) -> String {
        match self {
            Antibody::Rule {
                category,
                severity,
                frequency,
                ..
            } => {
                format!("R:{}:{}:f{}", category.code(), severity.code(), frequency)
            }
            Antibody::TopologyBan {
                signature: _,
                topology,
                occurrences,
                dominant_failure,
                severity,
                n_nodes,
                ..
            } => {
                let dom_short: String = dominant_failure.chars().take(12).collect();
                format!(
                    "T:{}:n{}:{}x|{}|{}",
                    topology,
                    n_nodes,
                    occurrences,
                    dom_short,
                    severity.code()
                )
            }
            Antibody::NodeFailure {
                label,
                failure_mode,
            } => {
                let label_short: String = label.chars().take(20).collect();
                let mode_short: String = failure_mode.chars().take(20).collect();
                format!("N:{}|{}", label_short, mode_short)
            }
            Antibody::Geometric { kind, pattern } => {
                let pat_short: String = pattern.chars().take(30).collect();
                format!("G:{}|{}", kind, pat_short)
            }
        }
    }

    /// Parse a structured dict (from JSON) into a typed Antibody.
    pub fn from_dict(data: &serde_json::Value) -> Option<Self> {
        let kind = data.get("kind")?.as_str()?;
        match kind {
            "rule" => {
                let category = FailureCategory::from_str(data.get("category")?.as_str()?);
                let sev_val = data.get("severity").and_then(|v| v.as_u64()).unwrap_or(2) as u32;
                let severity = Severity::from_u32(sev_val);
                let frequency = data.get("frequency").and_then(|v| v.as_u64()).unwrap_or(1) as u32;
                let score = data
                    .get("score")
                    .and_then(|v| v.as_u64())
                    .unwrap_or((frequency as u64) * (sev_val as u64))
                    as u32;
                Some(Antibody::Rule {
                    category,
                    severity,
                    frequency,
                    score,
                })
            }
            "topology_ban" => {
                let signature = data.get("signature")?.as_str()?.to_string();
                let topology = data
                    .get("topology")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let occurrences = data
                    .get("occurrences")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(1) as u32;
                let dominant_failure = data
                    .get("dominant_failure")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let sev_val = data.get("severity").and_then(|v| v.as_u64()).unwrap_or(2) as u32;
                let severity = Severity::from_u32(sev_val);
                let n_nodes = data.get("n_nodes").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                let n_branches =
                    data.get("n_branches").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                Some(Antibody::TopologyBan {
                    signature,
                    topology,
                    occurrences,
                    dominant_failure,
                    severity,
                    n_nodes,
                    n_branches,
                })
            }
            "node_failure" => {
                let label = data.get("label")?.as_str()?.to_string();
                let failure_mode = data.get("failure_mode")?.as_str()?.to_string();
                Some(Antibody::NodeFailure {
                    label,
                    failure_mode,
                })
            }
            "geometric" => {
                let geo_kind = data
                    .get("geo_kind")
                    .and_then(|v| v.as_str())
                    .unwrap_or("fp")
                    .to_string();
                let pattern = data.get("pattern")?.as_str()?.to_string();
                Some(Antibody::Geometric {
                    kind: geo_kind,
                    pattern,
                })
            }
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// PyO3 Entry Point
// ---------------------------------------------------------------------------

/// Encode a JSON array of antibody dicts into a terse YAML block.
///
/// Input: JSON string containing an array of antibody dicts, each with a "kind" field.
/// Output: Compact YAML block suitable for LLM prompt injection.
///
/// Python: `from anomalon_core import encode_antibodies_rs`
#[pyfunction]
pub fn encode_antibodies_rs(antibodies_json: &str) -> PyResult<String> {
    let items: Vec<serde_json::Value> = serde_json::from_str(antibodies_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}")))?;

    if items.is_empty() {
        return Ok(String::new());
    }

    let mut rules: Vec<String> = Vec::new();
    let mut topo_bans: Vec<String> = Vec::new();
    let mut nodes: Vec<String> = Vec::new();
    let mut geometrics: Vec<String> = Vec::new();

    for item in &items {
        if let Some(ab) = Antibody::from_dict(item) {
            let prompt = ab.to_prompt();
            match ab {
                Antibody::Rule { .. } => rules.push(prompt),
                Antibody::TopologyBan { .. } => topo_bans.push(prompt),
                Antibody::NodeFailure { .. } => nodes.push(prompt),
                Antibody::Geometric { .. } => geometrics.push(prompt),
            }
        }
    }

    let mut lines = vec!["```yaml".to_string(), "antibodies:".to_string()];

    if !rules.is_empty() {
        lines.push(format!("  rules: [{}]", rules.join(", ")));
    }

    if !topo_bans.is_empty() {
        lines.push("  topology_bans:".to_string());
        for tb in &topo_bans {
            lines.push(format!("    - {tb}"));
        }
    }

    if !nodes.is_empty() {
        lines.push("  node_failures:".to_string());
        for n in &nodes {
            lines.push(format!("    - {n}"));
        }
    }

    if !geometrics.is_empty() {
        lines.push("  geometric:".to_string());
        for g in &geometrics {
            lines.push(format!("    - {g}"));
        }
    }

    lines.push("```".to_string());
    Ok(lines.join("\n"))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_severity_roundtrip() {
        assert_eq!(Severity::from_u32(1).as_u32(), 1);
        assert_eq!(Severity::from_u32(2).as_u32(), 2);
        assert_eq!(Severity::from_u32(3).as_u32(), 3);
        assert_eq!(Severity::from_u32(5).as_u32(), 5);
        assert_eq!(Severity::from_u32(99).as_u32(), 5); // clamps to Critical
    }

    #[test]
    fn test_severity_codes() {
        assert_eq!(Severity::Low.code(), "s1");
        assert_eq!(Severity::Medium.code(), "s2");
        assert_eq!(Severity::High.code(), "s3");
        assert_eq!(Severity::Critical.code(), "s5");
    }

    #[test]
    fn test_failure_category_from_str() {
        assert_eq!(
            FailureCategory::from_str("NumericError"),
            FailureCategory::NumericError
        );
        assert_eq!(
            FailureCategory::from_str("parse_error"),
            FailureCategory::ParseError
        );
        assert_eq!(
            FailureCategory::from_str("H^1 semantic detachment"),
            FailureCategory::H1SemanticDetachment
        );
        assert_eq!(
            FailureCategory::from_str("something_new"),
            FailureCategory::Custom("something_new".to_string())
        );
    }

    #[test]
    fn test_failure_category_codes() {
        assert_eq!(FailureCategory::NumericError.code(), "arith");
        assert_eq!(FailureCategory::SyntaxFailure.code(), "syntax");
        assert_eq!(FailureCategory::H2FormalBoundViolation.code(), "h2_bound");
    }

    #[test]
    fn test_rule_antibody_to_prompt() {
        let ab = Antibody::Rule {
            category: FailureCategory::ParseError,
            severity: Severity::Low,
            frequency: 3,
            score: 3,
        };
        assert_eq!(ab.to_prompt(), "R:parse:s1:f3");
    }

    #[test]
    fn test_topology_ban_to_prompt() {
        let ab = Antibody::TopologyBan {
            signature: "linear:n5:e4:b2:m3:d2".to_string(),
            topology: "linear".to_string(),
            occurrences: 5,
            dominant_failure: "logical error".to_string(),
            severity: Severity::High,
            n_nodes: 5,
            n_branches: 2,
        };
        let prompt = ab.to_prompt();
        assert!(prompt.starts_with("T:linear:n5:5x|"));
        assert!(prompt.contains("logical erro"));
        assert!(prompt.contains("s3"));
    }

    #[test]
    fn test_node_failure_to_prompt() {
        let ab = Antibody::NodeFailure {
            label: "step3".to_string(),
            failure_mode: "chain rule error".to_string(),
        };
        assert_eq!(ab.to_prompt(), "N:step3|chain rule error");
    }

    #[test]
    fn test_geometric_to_prompt() {
        let ab = Antibody::Geometric {
            kind: "fp".to_string(),
            pattern: "recurring sign flip".to_string(),
        };
        assert_eq!(ab.to_prompt(), "G:fp|recurring sign flip");
    }

    #[test]
    fn test_antibody_from_dict_rule() {
        let data = serde_json::json!({
            "kind": "rule",
            "category": "NumericError",
            "severity": 5,
            "frequency": 3,
            "score": 15
        });
        let ab = Antibody::from_dict(&data).unwrap();
        match ab {
            Antibody::Rule {
                category,
                severity,
                frequency,
                score,
            } => {
                assert_eq!(category, FailureCategory::NumericError);
                assert_eq!(severity, Severity::Critical);
                assert_eq!(frequency, 3);
                assert_eq!(score, 15);
            }
            _ => panic!("Expected Rule variant"),
        }
    }

    #[test]
    fn test_antibody_from_dict_topology() {
        let data = serde_json::json!({
            "kind": "topology_ban",
            "signature": "linear:n5:e4",
            "topology": "linear",
            "occurrences": 5,
            "dominant_failure": "parse_error",
            "severity": 3,
            "n_nodes": 5,
            "n_branches": 0
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert!(matches!(ab, Antibody::TopologyBan { .. }));
    }

    #[test]
    fn test_antibody_from_dict_node_failure() {
        let data = serde_json::json!({
            "kind": "node_failure",
            "label": "compute_derivative",
            "failure_mode": "chain rule"
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert_eq!(ab.to_prompt(), "N:compute_derivative|chain rule");
    }

    #[test]
    fn test_antibody_from_dict_geometric() {
        let data = serde_json::json!({
            "kind": "geometric",
            "geo_kind": "pp",
            "pattern": "sign flip at boundary"
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert_eq!(ab.to_prompt(), "G:pp|sign flip at boundary");
    }

    #[test]
    fn test_encode_antibodies_rs_empty() {
        let result = encode_antibodies_rs("[]").unwrap();
        assert_eq!(result, "");
    }

    #[test]
    fn test_encode_antibodies_rs_mixed() {
        let input = serde_json::json!([
            {"kind": "rule", "category": "NumericError", "severity": 5, "frequency": 3, "score": 15},
            {"kind": "rule", "category": "parse_error", "severity": 1, "frequency": 3, "score": 3},
            {"kind": "node_failure", "label": "step3", "failure_mode": "chain rule"},
            {"kind": "geometric", "geo_kind": "fp", "pattern": "sign flip"}
        ]);
        let result = encode_antibodies_rs(&input.to_string()).unwrap();

        assert!(result.contains("```yaml"));
        assert!(result.contains("rules: [R:arith:s5:f3, R:parse:s1:f3]"));
        assert!(result.contains("node_failures:"));
        assert!(result.contains("N:step3|chain rule"));
        assert!(result.contains("geometric:"));
        assert!(result.contains("G:fp|sign flip"));
    }

    #[test]
    fn test_encode_antibodies_rs_backward_compat() {
        // Old-format antibody JSON (from existing .antibodies/ files)
        // should still work when wrapped with "kind" field by Python
        let input = serde_json::json!([
            {
                "kind": "rule",
                "category": "H^1 semantic detachment",
                "severity": 5,
                "frequency": 3,
                "score": 15
            }
        ]);
        let result = encode_antibodies_rs(&input.to_string()).unwrap();
        assert!(result.contains("R:h1_sem:s5:f3"));
    }

    #[test]
    fn test_encode_antibodies_rs_invalid_json() {
        let result = encode_antibodies_rs("not json");
        assert!(result.is_err());
    }

    #[test]
    fn test_token_reduction() {
        // Compare old verbose string vs new terse encoding
        let verbose = "RULE (auto-synthesized from 3\u{d7} failures): Avoid pattern 'parse_error'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.";
        let terse = "R:parse:s1:f3";

        // Rough token estimate: ~1 token per 4 chars
        let verbose_tokens = verbose.len() / 4;
        let terse_tokens = terse.len() / 4;

        assert!(
            terse_tokens * 5 < verbose_tokens,
            "Expected >5x token reduction: verbose={verbose_tokens}, terse={terse_tokens}"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__antibody.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__antibody.rs bytes=19561 sha256=cc0e9ee85bb10bf5ce2ac1720dff8b9c3f47c1922b34a8d95e54dea1bb53cd64

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Severity {
    Low = 1,
    Medium = 2,
    High = 3,
    Critical = 5,
}

impl Severity {
    pub fn from_u32(v: u32) -> Self {
        match v {
            0 | 1 => Severity::Low,
            2 => Severity::Medium,
            3 => Severity::High,
            _ => Severity::Critical,
        }
    }

    pub fn as_u32(self) -> u32 {
        self as u32
    }

    pub fn code(self) -> &'static str {
        match self {
            Severity::Low => "s1",
            Severity::Medium => "s2",
            Severity::High => "s3",
            Severity::Critical => "s5",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FailureCategory {
    NumericError,
    UnitMismatch,
    FormulaMisuse,
    IncompleteCode,
    SyntaxFailure,
    LogicalContradiction,
    DerivationGap,
    TypeclassSynthesisFailure,
    ElaborationError,
    IncompleteProof,
    MathematicalInaccuracy,
    MissingImport,
    UniverseMismatch,
    MissingProof,
    DummyDefinitions,
    FragmentedSubmission,
    TypeclassResolutionError,
    TrivialCounterexample,
    SorryUsed,
    MissingAssumption,
    TypeError,
    NoCode,
    FormatViolation,
    ParseError,
    FalseLemma,
    TautologicalLemma,
    H1SemanticDetachment,
    H2FormalBoundViolation,
    Custom(String),
}

impl FailureCategory {
    pub fn code(&self) -> &str {
        match self {
            Self::NumericError => "arith",
            Self::UnitMismatch => "units",
            Self::FormulaMisuse => "formula",
            Self::IncompleteCode => "complete",
            Self::SyntaxFailure => "syntax",
            Self::LogicalContradiction => "logic",
            Self::DerivationGap => "derive",
            Self::TypeclassSynthesisFailure => "tc_synth",
            Self::ElaborationError => "elab",
            Self::IncompleteProof => "proof",
            Self::MathematicalInaccuracy => "math_acc",
            Self::MissingImport => "import",
            Self::UniverseMismatch => "universe",
            Self::MissingProof => "no_proof",
            Self::DummyDefinitions => "no_shim",
            Self::FragmentedSubmission => "frag",
            Self::TypeclassResolutionError => "tc_res",
            Self::TrivialCounterexample => "trivial",
            Self::SorryUsed => "sorry",
            Self::MissingAssumption => "hyp",
            Self::TypeError => "type",
            Self::NoCode => "no_code",
            Self::FormatViolation => "format",
            Self::ParseError => "parse",
            Self::FalseLemma => "false_lem",
            Self::TautologicalLemma => "taut_lem",
            Self::H1SemanticDetachment => "h1_sem",
            Self::H2FormalBoundViolation => "h2_bound",
            Self::Custom(s) => s.as_str(),
        }
    }

    pub fn from_str(s: &str) -> Self {
        match s {
            "NumericError" => Self::NumericError,
            "UnitMismatch" => Self::UnitMismatch,
            "FormulaMisuse" => Self::FormulaMisuse,
            "IncompleteCode" => Self::IncompleteCode,
            "SyntaxFailure" => Self::SyntaxFailure,
            "LogicalContradiction" => Self::LogicalContradiction,
            "DerivationGap" => Self::DerivationGap,
            "typeclass_synthesis_failure" => Self::TypeclassSynthesisFailure,
            "elaboration_error" => Self::ElaborationError,
            "incomplete_proof" => Self::IncompleteProof,
            "mathematical_inaccuracy" => Self::MathematicalInaccuracy,
            "missing_import" => Self::MissingImport,
            "universe_mismatch" => Self::UniverseMismatch,
            "missing_proof" => Self::MissingProof,
            "dummy_definitions" => Self::DummyDefinitions,
            "fragmented_submission" => Self::FragmentedSubmission,
            "typeclass_resolution_error" => Self::TypeclassResolutionError,
            "trivial_counterexample" => Self::TrivialCounterexample,
            "sorry_used" => Self::SorryUsed,
            "missing_assumption" => Self::MissingAssumption,
            "type_error" => Self::TypeError,
            "NO_CODE" => Self::NoCode,
            "FORMAT_VIOLATION" => Self::FormatViolation,
            "parse_error" => Self::ParseError,
            "false_lemma" => Self::FalseLemma,
            "tautological_lemma" => Self::TautologicalLemma,
            "H^1 semantic detachment" => Self::H1SemanticDetachment,
            "H^2 formal bound violation" => Self::H2FormalBoundViolation,
            "arith" => Self::NumericError,
            "units" => Self::UnitMismatch,
            "formula" => Self::FormulaMisuse,
            "complete" => Self::IncompleteCode,
            "syntax" => Self::SyntaxFailure,
            "logic" => Self::LogicalContradiction,
            "derive" => Self::DerivationGap,
            "mathematical_error" => Self::MathematicalInaccuracy,
            "incomplete_testing" => Self::IncompleteCode,
            other => Self::Custom(other.to_string()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Antibody {
    Rule {
        category: FailureCategory,
        severity: Severity,
        frequency: u32,
        score: u32,
    },

    TopologyBan {
        signature: String,
        topology: String,
        occurrences: u32,
        dominant_failure: String,
        severity: Severity,
        n_nodes: u32,
        n_branches: u32,
    },

    NodeFailure { label: String, failure_mode: String },

    Geometric { kind: String, pattern: String },
}

impl Antibody {
    pub fn to_prompt(&self) -> String {
        match self {
            Antibody::Rule {
                category,
                severity,
                frequency,
                ..
            } => {
                format!("R:{}:{}:f{}", category.code(), severity.code(), frequency)
            }
            Antibody::TopologyBan {
                signature: _,
                topology,
                occurrences,
                dominant_failure,
                severity,
                n_nodes,
                ..
            } => {
                let dom_short: String = dominant_failure.chars().take(12).collect();
                format!(
                    "T:{}:n{}:{}x|{}|{}",
                    topology,
                    n_nodes,
                    occurrences,
                    dom_short,
                    severity.code()
                )
            }
            Antibody::NodeFailure {
                label,
                failure_mode,
            } => {
                let label_short: String = label.chars().take(20).collect();
                let mode_short: String = failure_mode.chars().take(20).collect();
                format!("N:{}|{}", label_short, mode_short)
            }
            Antibody::Geometric { kind, pattern } => {
                let pat_short: String = pattern.chars().take(30).collect();
                format!("G:{}|{}", kind, pat_short)
            }
        }
    }

    pub fn from_dict(data: &serde_json::Value) -> Option<Self> {
        let kind = data.get("kind")?.as_str()?;
        match kind {
            "rule" => {
                let category = FailureCategory::from_str(data.get("category")?.as_str()?);
                let sev_val = data.get("severity").and_then(|v| v.as_u64()).unwrap_or(2) as u32;
                let severity = Severity::from_u32(sev_val);
                let frequency = data.get("frequency").and_then(|v| v.as_u64()).unwrap_or(1) as u32;
                let score = data
                    .get("score")
                    .and_then(|v| v.as_u64())
                    .unwrap_or((frequency as u64) * (sev_val as u64))
                    as u32;
                Some(Antibody::Rule {
                    category,
                    severity,
                    frequency,
                    score,
                })
            }
            "topology_ban" => {
                let signature = data.get("signature")?.as_str()?.to_string();
                let topology = data
                    .get("topology")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let occurrences = data
                    .get("occurrences")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(1) as u32;
                let dominant_failure = data
                    .get("dominant_failure")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let sev_val = data.get("severity").and_then(|v| v.as_u64()).unwrap_or(2) as u32;
                let severity = Severity::from_u32(sev_val);
                let n_nodes = data.get("n_nodes").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                let n_branches =
                    data.get("n_branches").and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                Some(Antibody::TopologyBan {
                    signature,
                    topology,
                    occurrences,
                    dominant_failure,
                    severity,
                    n_nodes,
                    n_branches,
                })
            }
            "node_failure" => {
                let label = data.get("label")?.as_str()?.to_string();
                let failure_mode = data.get("failure_mode")?.as_str()?.to_string();
                Some(Antibody::NodeFailure {
                    label,
                    failure_mode,
                })
            }
            "geometric" => {
                let geo_kind = data
                    .get("geo_kind")
                    .and_then(|v| v.as_str())
                    .unwrap_or("fp")
                    .to_string();
                let pattern = data.get("pattern")?.as_str()?.to_string();
                Some(Antibody::Geometric {
                    kind: geo_kind,
                    pattern,
                })
            }
            _ => None,
        }
    }
}

#[pyfunction]
pub fn encode_antibodies_rs(antibodies_json: &str) -> PyResult<String> {
    let items: Vec<serde_json::Value> = serde_json::from_str(antibodies_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}")))?;

    if items.is_empty() {
        return Ok(String::new());
    }

    let mut rules: Vec<String> = Vec::new();
    let mut topo_bans: Vec<String> = Vec::new();
    let mut nodes: Vec<String> = Vec::new();
    let mut geometrics: Vec<String> = Vec::new();

    for item in &items {
        if let Some(ab) = Antibody::from_dict(item) {
            let prompt = ab.to_prompt();
            match ab {
                Antibody::Rule { .. } => rules.push(prompt),
                Antibody::TopologyBan { .. } => topo_bans.push(prompt),
                Antibody::NodeFailure { .. } => nodes.push(prompt),
                Antibody::Geometric { .. } => geometrics.push(prompt),
            }
        }
    }

    let mut lines = vec!["```yaml".to_string(), "antibodies:".to_string()];

    if !rules.is_empty() {
        lines.push(format!("  rules: [{}]", rules.join(", ")));
    }

    if !topo_bans.is_empty() {
        lines.push("  topology_bans:".to_string());
        for tb in &topo_bans {
            lines.push(format!("    - {tb}"));
        }
    }

    if !nodes.is_empty() {
        lines.push("  node_failures:".to_string());
        for n in &nodes {
            lines.push(format!("    - {n}"));
        }
    }

    if !geometrics.is_empty() {
        lines.push("  geometric:".to_string());
        for g in &geometrics {
            lines.push(format!("    - {g}"));
        }
    }

    lines.push("```".to_string());
    Ok(lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_severity_roundtrip() {
        assert_eq!(Severity::from_u32(1).as_u32(), 1);
        assert_eq!(Severity::from_u32(2).as_u32(), 2);
        assert_eq!(Severity::from_u32(3).as_u32(), 3);
        assert_eq!(Severity::from_u32(5).as_u32(), 5);
        assert_eq!(Severity::from_u32(99).as_u32(), 5); // clamps to Critical
    }

    #[test]
    fn test_severity_codes() {
        assert_eq!(Severity::Low.code(), "s1");
        assert_eq!(Severity::Medium.code(), "s2");
        assert_eq!(Severity::High.code(), "s3");
        assert_eq!(Severity::Critical.code(), "s5");
    }

    #[test]
    fn test_failure_category_from_str() {
        assert_eq!(
            FailureCategory::from_str("NumericError"),
            FailureCategory::NumericError
        );
        assert_eq!(
            FailureCategory::from_str("parse_error"),
            FailureCategory::ParseError
        );
        assert_eq!(
            FailureCategory::from_str("H^1 semantic detachment"),
            FailureCategory::H1SemanticDetachment
        );
        assert_eq!(
            FailureCategory::from_str("something_new"),
            FailureCategory::Custom("something_new".to_string())
        );
    }

    #[test]
    fn test_failure_category_codes() {
        assert_eq!(FailureCategory::NumericError.code(), "arith");
        assert_eq!(FailureCategory::SyntaxFailure.code(), "syntax");
        assert_eq!(FailureCategory::H2FormalBoundViolation.code(), "h2_bound");
    }

    #[test]
    fn test_rule_antibody_to_prompt() {
        let ab = Antibody::Rule {
            category: FailureCategory::ParseError,
            severity: Severity::Low,
            frequency: 3,
            score: 3,
        };
        assert_eq!(ab.to_prompt(), "R:parse:s1:f3");
    }

    #[test]
    fn test_topology_ban_to_prompt() {
        let ab = Antibody::TopologyBan {
            signature: "linear:n5:e4:b2:m3:d2".to_string(),
            topology: "linear".to_string(),
            occurrences: 5,
            dominant_failure: "logical error".to_string(),
            severity: Severity::High,
            n_nodes: 5,
            n_branches: 2,
        };
        let prompt = ab.to_prompt();
        assert!(prompt.starts_with("T:linear:n5:5x|"));
        assert!(prompt.contains("logical erro"));
        assert!(prompt.contains("s3"));
    }

    #[test]
    fn test_node_failure_to_prompt() {
        let ab = Antibody::NodeFailure {
            label: "step3".to_string(),
            failure_mode: "chain rule error".to_string(),
        };
        assert_eq!(ab.to_prompt(), "N:step3|chain rule error");
    }

    #[test]
    fn test_geometric_to_prompt() {
        let ab = Antibody::Geometric {
            kind: "fp".to_string(),
            pattern: "recurring sign flip".to_string(),
        };
        assert_eq!(ab.to_prompt(), "G:fp|recurring sign flip");
    }

    #[test]
    fn test_antibody_from_dict_rule() {
        let data = serde_json::json!({
            "kind": "rule",
            "category": "NumericError",
            "severity": 5,
            "frequency": 3,
            "score": 15
        });
        let ab = Antibody::from_dict(&data).unwrap();
        match ab {
            Antibody::Rule {
                category,
                severity,
                frequency,
                score,
            } => {
                assert_eq!(category, FailureCategory::NumericError);
                assert_eq!(severity, Severity::Critical);
                assert_eq!(frequency, 3);
                assert_eq!(score, 15);
            }
            _ => panic!("Expected Rule variant"),
        }
    }

    #[test]
    fn test_antibody_from_dict_topology() {
        let data = serde_json::json!({
            "kind": "topology_ban",
            "signature": "linear:n5:e4",
            "topology": "linear",
            "occurrences": 5,
            "dominant_failure": "parse_error",
            "severity": 3,
            "n_nodes": 5,
            "n_branches": 0
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert!(matches!(ab, Antibody::TopologyBan { .. }));
    }

    #[test]
    fn test_antibody_from_dict_node_failure() {
        let data = serde_json::json!({
            "kind": "node_failure",
            "label": "compute_derivative",
            "failure_mode": "chain rule"
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert_eq!(ab.to_prompt(), "N:compute_derivative|chain rule");
    }

    #[test]
    fn test_antibody_from_dict_geometric() {
        let data = serde_json::json!({
            "kind": "geometric",
            "geo_kind": "pp",
            "pattern": "sign flip at boundary"
        });
        let ab = Antibody::from_dict(&data).unwrap();
        assert_eq!(ab.to_prompt(), "G:pp|sign flip at boundary");
    }

    #[test]
    fn test_encode_antibodies_rs_empty() {
        let result = encode_antibodies_rs("[]").unwrap();
        assert_eq!(result, "");
    }

    #[test]
    fn test_encode_antibodies_rs_mixed() {
        let input = serde_json::json!([
            {"kind": "rule", "category": "NumericError", "severity": 5, "frequency": 3, "score": 15},
            {"kind": "rule", "category": "parse_error", "severity": 1, "frequency": 3, "score": 3},
            {"kind": "node_failure", "label": "step3", "failure_mode": "chain rule"},
            {"kind": "geometric", "geo_kind": "fp", "pattern": "sign flip"}
        ]);
        let result = encode_antibodies_rs(&input.to_string()).unwrap();

        assert!(result.contains("```yaml"));
        assert!(result.contains("rules: [R:arith:s5:f3, R:parse:s1:f3]"));
        assert!(result.contains("node_failures:"));
        assert!(result.contains("N:step3|chain rule"));
        assert!(result.contains("geometric:"));
        assert!(result.contains("G:fp|sign flip"));
    }

    #[test]
    fn test_encode_antibodies_rs_backward_compat() {
        let input = serde_json::json!([
            {
                "kind": "rule",
                "category": "H^1 semantic detachment",
                "severity": 5,
                "frequency": 3,
                "score": 15
            }
        ]);
        let result = encode_antibodies_rs(&input.to_string()).unwrap();
        assert!(result.contains("R:h1_sem:s5:f3"));
    }

    #[test]
    fn test_encode_antibodies_rs_invalid_json() {
        let result = encode_antibodies_rs("not json");
        assert!(result.is_err());
    }

    #[test]
    fn test_token_reduction() {
        let verbose = "RULE (auto-synthesized from 3\u{d7} failures): Avoid pattern 'parse_error'. Previous attempts with this failure mode were composted. Adjust your approach to prevent this specific issue.";
        let terse = "R:parse:s1:f3";

        let verbose_tokens = verbose.len() / 4;
        let terse_tokens = terse.len() / 4;

        assert!(
            terse_tokens * 5 < verbose_tokens,
            "Expected >5x token reduction: verbose={verbose_tokens}, terse={terse_tokens}"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__antibody.rs
