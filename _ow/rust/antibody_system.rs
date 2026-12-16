// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__antibody_system.rs bytes=29540 sha256=85e2ff521adbd3e21e3ce06187d59c7c2e92941ccb23f1056593be4206c0954c
//! --- yaml
//! title: antibody_system
//! file_name: antibody_system.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/antibody_system.rs
//! status: Coal
//! invariance_level: Tier 9 (Biological Physics)
//! logic_system: Subobject Classifier (Omega) with Sheaf Coherence
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.antibody_system
//! content_hash: f8c297e91148e2974df33e90fb9e6ae25f4cbc2a6c08fb754acc7b7cce7d0361
//! version: 2
//! ---
//!
//! # Antibody System
//!
//! Rust port of `anomalon_kernel/omega_py/engines/antibody_system.py`.
//!
//! Owns:
//! - `CANONICAL_FAILURE_CATEGORIES` - Failure family classification
//! - `ANTIBODY_MAP` - Constraint rules per failure category
//! - `OPPOSITION_PAIRS` - Sheaf coherence gate for constraint compatibility
//! - `classify_failure` / `classify_failure_modes` - Classification functions
//! - `compress_constraints` - Token-efficient constraint encoding
//! - `curvature_energy` - Pairwise incompatibility computation
//!
//! File I/O functions (`load_antibodies`, `load_promoted_guidance`, `seed_genealogy`)
//! remain in Python since they involve filesystem access patterns better suited
//! to Python's pathlib.

use pyo3::prelude::*;
use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::sync::LazyLock;

// ---------------------------------------------------------------------------
// Canonical Failure Categories
// ---------------------------------------------------------------------------

/// Top-level failure families for motif mining epidemiology.
/// Raw failure_modes from the Master are classified into these canonical
/// categories, enabling cross-run statistical analysis.
pub static CANONICAL_FAILURE_CATEGORIES: LazyLock<HashMap<&'static str, Vec<&'static str>>> =
    LazyLock::new(|| {
        let mut m = HashMap::new();
        m.insert(
            "NumericError",
            vec![
                "numerical calculation error",
                "arithmetic",
                "numeric",
                "calculation error",
                "incorrect computation",
                "rounding",
            ],
        );
        m.insert(
            "UnitMismatch",
            vec![
                "unit",
                "conversion",
                "mismatch",
                "dimensional",
                "mhz",
                "hz",
                "radians",
                "degrees",
            ],
        );
        m.insert(
            "FormulaMisuse",
            vec![
                "formula",
                "misapplication",
                "wrong substitution",
                "misuse",
                "incorrect formula",
                "mathematical inaccuracy",
                "false_lemma",
                "tautological_lemma",
            ],
        );
        m.insert(
            "IncompleteCode",
            vec![
                "incomplete",
                "missing",
                "skeleton",
                "no_code",
                "empty",
                "stub",
                "unfinished",
                "incomplete_proof",
                "missing_proof",
                "dummy_definitions",
                "fragmented",
            ],
        );
        m.insert(
            "SyntaxFailure",
            vec![
                "syntax",
                "parse",
                "compilation",
                "type error",
                "parse_error",
                "elaboration_error",
                "type_error",
            ],
        );
        m.insert(
            "LogicalContradiction",
            vec![
                "contradiction",
                "logical",
                "inconsist",
                "hallucination",
                "narrative",
                "incorrect problem solution",
                "flawed",
            ],
        );
        m.insert(
            "DerivationGap",
            vec![
                "derivation",
                "explanation",
                "presentation",
                "missing derivation",
                "insufficient",
            ],
        );
        m
    });

// ---------------------------------------------------------------------------
// Antibody Map
// ---------------------------------------------------------------------------

/// Terse one-liners -- the model should FOLLOW these, not REASON about them.
pub static ANTIBODY_MAP: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut m = HashMap::new();

    // Rust output mode antibodies
    m.insert(
        "NumericError",
        "RULE: verify all arithmetic \u{2014} compute Omega*t step by step, check units match",
    );
    m.insert(
        "UnitMismatch",
        "RULE: 10 MHz = 10e6 Hz, 25 ns = 25e-9 s \u{2014} always convert to SI base units first",
    );
    m.insert(
        "FormulaMisuse",
        "RULE: P(|1>) = sin^2(Omega*t/2) \u{2014} the /2 goes INSIDE the sin argument, not outside",
    );
    m.insert(
        "IncompleteCode",
        "RULE: output must be complete compilable Rust code with fn main() and all implementations",
    );
    m.insert(
        "SyntaxFailure",
        "RULE: output valid Rust \u{2014} use std::f64::consts::PI, proper fn signatures, type annotations",
    );
    m.insert(
        "LogicalContradiction",
        "RULE: if you state a numerical result, verify it matches your formula computation",
    );
    m.insert(
        "DerivationGap",
        "RULE: show the derivation steps, not just the final formula",
    );

    // Legacy Lean 4 antibodies (kept for backward compat with old compost)
    m.insert(
        "typeclass_synthesis_failure",
        "RULE: named instances only (haveI/letI), never anonymous typeclass binders in \u{2203}",
    );
    m.insert(
        "elaboration_error",
        "RULE: all implicits must be inferrable; use @ for explicit application",
    );
    m.insert(
        "incomplete_proof",
        "RULE: complete proof required, never use sorry",
    );
    m.insert(
        "mathematical_inaccuracy",
        "RULE: verify every numerical computation step by step",
    );
    m.insert(
        "missing_import",
        "RULE: include all required imports at the top of the file",
    );
    m.insert(
        "universe_mismatch",
        "RULE: explicit universe declarations, consistent across all structures",
    );
    m.insert(
        "missing_proof",
        "RULE: every theorem and lemma must have a proof body",
    );
    m.insert(
        "dummy_definitions",
        "RULE: no axiomatized shims \u{2014} use real types or build from primitives",
    );
    m.insert(
        "fragmented_submission",
        "RULE: output one complete file, no meta-commentary or self-reflection",
    );
    m.insert(
        "typeclass_resolution_error",
        "RULE: register instances properly in the type system",
    );
    m.insert(
        "trivial_counterexample",
        "RULE: ensure injectivity constraints are preserved",
    );
    m.insert(
        "sorry_used",
        "RULE: never use sorry \u{2014} provide complete proof terms",
    );
    m.insert(
        "missing_assumption",
        "RULE: include all required hypotheses",
    );
    m.insert(
        "type_error",
        "RULE: use correct type signatures for all declarations",
    );
    m.insert(
        "NO_CODE",
        "RULE: output must be valid code, no prose or commentary",
    );
    m.insert(
        "FORMAT_VIOLATION",
        "RULE: single complete file with imports at top",
    );
    m.insert(
        "parse_error",
        "RULE: output syntactically valid code that compiles",
    );
    m.insert(
        "false_lemma",
        "RULE: every lemma must state a non-trivially-true proposition",
    );
    m.insert(
        "tautological_lemma",
        "RULE: lemmas must prove substance, not restate axioms",
    );

    m
});

// ---------------------------------------------------------------------------
// Opposition Pairs for Sheaf Coherence Gate
// ---------------------------------------------------------------------------

/// Opposition pairs for sheaf coherence gate.
/// Each pair represents semantically opposing concepts that create curvature
/// when both appear in the constraint set.
pub static OPPOSITION_PAIRS: LazyLock<Vec<(&'static str, &'static str)>> = LazyLock::new(|| {
    vec![
        ("branching", "linear"),
        ("decompose", "focused"),
        ("branch", "single approach"),
        ("break", "follow it deeply"),
        ("sub-problems", "pick one"),
        ("more steps", "concise"),
        ("shallow", "deep"),
        ("multiple", "single"),
        ("verbose", "terse"),
        ("speculation", "hypothes"),
    ]
});

// ---------------------------------------------------------------------------
// Category Short Codes for Compression
// ---------------------------------------------------------------------------

/// Short codes for ANTIBODY_MAP categories (stable, human-readable).
static CATEGORY_CODES: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut m = HashMap::new();
    m.insert("NumericError", "arith");
    m.insert("UnitMismatch", "units");
    m.insert("FormulaMisuse", "formula");
    m.insert("IncompleteCode", "complete");
    m.insert("SyntaxFailure", "syntax");
    m.insert("LogicalContradiction", "logic");
    m.insert("DerivationGap", "derive");
    m.insert("typeclass_synthesis_failure", "tc_synth");
    m.insert("elaboration_error", "elab");
    m.insert("incomplete_proof", "proof");
    m.insert("mathematical_inaccuracy", "math_acc");
    m.insert("missing_import", "import");
    m.insert("universe_mismatch", "universe");
    m.insert("missing_proof", "no_proof");
    m.insert("dummy_definitions", "no_shim");
    m.insert("fragmented_submission", "frag");
    m.insert("typeclass_resolution_error", "tc_res");
    m.insert("trivial_counterexample", "trivial");
    m.insert("sorry_used", "sorry");
    m.insert("missing_assumption", "hyp");
    m.insert("type_error", "type");
    m.insert("NO_CODE", "no_code");
    m.insert("FORMAT_VIOLATION", "format");
    m.insert("parse_error", "parse");
    m.insert("false_lemma", "false_lem");
    m.insert("tautological_lemma", "taut_lem");
    m
});

/// Reverse lookup: constraint text -> short code
static CONSTRAINT_TO_CODE: LazyLock<HashMap<String, &'static str>> = LazyLock::new(|| {
    CATEGORY_CODES
        .iter()
        .filter_map(|(cat, code)| ANTIBODY_MAP.get(cat).map(|rule| (rule.to_string(), *code)))
        .collect()
});

// ---------------------------------------------------------------------------
// Classification Functions
// ---------------------------------------------------------------------------

/// Classify a raw failure mode string into a canonical category.
///
/// Returns the canonical category name, or "Uncategorized" if no match.
/// Case-insensitive, with underscore-to-space normalization.
pub fn classify_failure(raw_mode: &str) -> String {
    let raw_lower = raw_mode.to_lowercase().replace('_', " ");

    CANONICAL_FAILURE_CATEGORIES
        .iter()
        .find(|(_, keywords)| {
            keywords
                .iter()
                .any(|kw| raw_lower.contains(&kw.to_lowercase()))
        })
        .map(|(category, _)| (*category).to_string())
        .unwrap_or_else(|| "Uncategorized".to_string())
}

/// Classify a list of raw failure modes into canonical categories.
///
/// Returns a HashMap: {canonical_category: count}
pub fn classify_failure_modes(failure_modes: &[String]) -> HashMap<String, usize> {
    failure_modes.iter().fold(HashMap::new(), |mut counts, fm| {
        let cat = classify_failure(fm);
        *counts.entry(cat).or_insert(0) += 1;
        counts
    })
}

// ---------------------------------------------------------------------------
// Curvature Energy (Sheaf Coherence Gate)
// ---------------------------------------------------------------------------

/// Conflict record for sheaf coherence gate.
/// Represents a pairwise incompatibility between two constraints.
#[derive(Debug, Clone, PartialEq)]
pub struct ConflictRecord {
    pub index_i: usize,
    pub index_j: usize,
    pub keyword_a: String,
    pub keyword_b: String,
}

/// Compute l1 curvature energy: sum of pairwise incompatibilities.
///
/// For each pair of constraints, checks if they contain opposing keywords
/// from OPPOSITION_PAIRS. Returns the total energy and a list of conflicts.
pub fn curvature_energy(constraints_list: &[String]) -> (f64, Vec<ConflictRecord>) {
    let conflicts: Vec<ConflictRecord> = constraints_list
        .iter()
        .enumerate()
        .flat_map(|(i, ci)| {
            let ci_lower = ci.to_lowercase();
            constraints_list
                .iter()
                .enumerate()
                .skip(i + 1)
                .filter_map(move |(j, cj)| {
                    let cj_lower = cj.to_lowercase();
                    OPPOSITION_PAIRS.iter().find_map(|(a, b)| {
                        let a_in_ci = ci_lower.contains(*a);
                        let b_in_cj = cj_lower.contains(*b);
                        let b_in_ci = ci_lower.contains(*b);
                        let a_in_cj = cj_lower.contains(*a);

                        if (a_in_ci && b_in_cj) || (b_in_ci && a_in_cj) {
                            Some(ConflictRecord {
                                index_i: i,
                                index_j: j,
                                keyword_a: a.to_string(),
                                keyword_b: b.to_string(),
                            })
                        } else {
                            None
                        }
                    })
                })
        })
        .collect();

    let energy = conflicts.len() as f64;
    (energy, conflicts)
}

// ---------------------------------------------------------------------------
// Constraint Compression
// ---------------------------------------------------------------------------

/// Compress a list of constraint strings into compact YAML.
///
/// Transforms verbose RULE/TOPOLOGY CONSTRAINT strings into a terse
/// YAML block that preserves semantics while reducing token count ~3x.
///
/// Returns a YAML string suitable for direct injection into system prompts.
pub fn compress_constraints(constraints: &[String]) -> String {
    if constraints.is_empty() {
        return String::new();
    }

    // Regex for TOPOLOGY CONSTRAINT pattern
    // Note: \u{d7} is the multiplication sign (x)
    let topo_re = Regex::new(
        r"TOPOLOGY CONSTRAINT \[(\d+)\u{d7} failures\]: Do NOT use '([^']+)' reasoning shape \(dominant failure: ([^)]+)\)\. INSTEAD: (.+)"
    ).unwrap();

    // Regex for NODE FAILURE pattern
    let node_re =
        Regex::new(r"NODE FAILURE \[([^\]]+)\]: (.+)\. Do NOT repeat this reasoning step").unwrap();

    // Classify each constraint into either coded rules or topology entries
    enum ConstraintClass {
        Coded(String),
        Topo(String),
    }

    let classified: Vec<ConstraintClass> = constraints
        .iter()
        .map(|c| {
            // Known antibody rules -> short code
            if let Some(code) = CONSTRAINT_TO_CODE.get(c) {
                return ConstraintClass::Coded((*code).to_string());
            }

            // Structural topology constraints -> compressed form
            if let Some(caps) = topo_re.captures(c) {
                let occ = &caps[1];
                let sig = &caps[2];
                let dom = &caps[3];
                let rx = &caps[4];

                // Extract the prescription verb (first sentence)
                let rx_short: String = rx
                    .split('.')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .chars()
                    .take(60)
                    .collect();

                return ConstraintClass::Topo(format!("{sig}: {occ}x|{dom}|{rx_short}"));
            }

            // Node-level failure warnings -> compact form
            if let Some(caps) = node_re.captures(c) {
                let label = &caps[1];
                let failure = &caps[2];

                let label_short: String = label.chars().take(20).collect();
                let failure_short: String = failure.chars().take(30).collect();

                return ConstraintClass::Coded(format!("node:{label_short}={failure_short}"));
            }

            // Unknown constraint -- hash-fingerprint it to keep it short
            let mut hasher = Sha256::new();
            hasher.update(c.as_bytes());
            let hash = hasher.finalize();
            let fp: String = hex::encode(&hash[..3]); // 6 hex chars

            let text_short: String = c.chars().take(40).collect();
            ConstraintClass::Coded(format!("custom:{fp}={text_short}"))
        })
        .collect();

    let (coded, topo_entries): (Vec<_>, Vec<_>) =
        classified
            .into_iter()
            .fold((Vec::new(), Vec::new()), |(mut coded, mut topo), item| {
                match item {
                    ConstraintClass::Coded(s) => coded.push(s),
                    ConstraintClass::Topo(s) => topo.push(s),
                }
                (coded, topo)
            });

    let mut lines = vec!["```yaml".to_string(), "antibodies:".to_string()];

    if !coded.is_empty() {
        lines.push(format!("  rules: [{}]", coded.join(", ")));
    }

    if !topo_entries.is_empty() {
        lines.push("  topology_bans:".to_string());
        let topo_lines: Vec<String> = topo_entries
            .into_iter()
            .map(|te| format!("    - {te}"))
            .collect();
        lines.extend(topo_lines);
    }

    lines.push("```".to_string());
    lines.join("\n")
}

// ---------------------------------------------------------------------------
// PyO3 Bridge Functions
// ---------------------------------------------------------------------------

/// Classify a raw failure mode string into a canonical category.
///
/// Python: `from anomalon_core import classify_failure_rs`
#[pyfunction]
pub fn classify_failure_rs(raw_mode: &str) -> String {
    classify_failure(raw_mode)
}

/// Batch classify failure modes. Returns {category: count} as JSON.
///
/// Python: `from anomalon_core import classify_failure_modes_rs`
#[pyfunction]
pub fn classify_failure_modes_rs(failure_modes: Vec<String>) -> PyResult<String> {
    let counts = classify_failure_modes(&failure_modes);
    serde_json::to_string(&counts)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

/// Compress constraint strings into compact YAML block.
/// ~3x token reduction for LLM prompt injection.
///
/// Python: `from anomalon_core import compress_constraints_rs`
#[pyfunction]
pub fn compress_constraints_rs(constraints: Vec<String>) -> String {
    compress_constraints(&constraints)
}

/// Compute l1 curvature energy between constraints.
/// Returns JSON: {"energy": f64, "conflicts": [[i, j, a, b], ...]}
///
/// Python: `from anomalon_core import curvature_energy_rs`
#[pyfunction]
pub fn curvature_energy_rs(constraints: Vec<String>) -> PyResult<String> {
    let (energy, conflicts) = curvature_energy(&constraints);

    let conflict_tuples: Vec<(usize, usize, String, String)> = conflicts
        .into_iter()
        .map(|c| (c.index_i, c.index_j, c.keyword_a, c.keyword_b))
        .collect();

    let result = serde_json::json!({
        "energy": energy,
        "conflicts": conflict_tuples,
    });

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

/// Get the canonical failure categories as JSON.
///
/// Python: `from anomalon_core import get_canonical_categories_rs`
#[pyfunction]
pub fn get_canonical_categories_rs() -> PyResult<String> {
    let categories: HashMap<String, Vec<String>> = CANONICAL_FAILURE_CATEGORIES
        .iter()
        .map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect()))
        .collect();

    serde_json::to_string(&categories)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

/// Get the antibody map as JSON.
///
/// Python: `from anomalon_core import get_antibody_map_rs`
#[pyfunction]
pub fn get_antibody_map_rs() -> PyResult<String> {
    let map: HashMap<String, String> = ANTIBODY_MAP
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();

    serde_json::to_string(&map)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // ----- classify_failure tests -----

    #[test]
    fn test_classify_failure_numeric_error() {
        assert_eq!(
            classify_failure("numerical calculation error"),
            "NumericError"
        );
    }

    #[test]
    fn test_classify_failure_syntax() {
        assert_eq!(classify_failure("syntax"), "SyntaxFailure");
    }

    #[test]
    fn test_classify_failure_unknown() {
        assert_eq!(
            classify_failure("completely unknown issue"),
            "Uncategorized"
        );
    }

    #[test]
    fn test_classify_failure_case_insensitive() {
        assert_eq!(
            classify_failure("NUMERICAL CALCULATION ERROR"),
            "NumericError"
        );
        assert_eq!(classify_failure("Arithmetic"), "NumericError");
    }

    #[test]
    fn test_classify_failure_underscore_normalization() {
        assert_eq!(classify_failure("type_error"), "SyntaxFailure");
        assert_eq!(classify_failure("parse_error"), "SyntaxFailure");
    }

    #[test]
    fn test_classify_failure_partial_match() {
        // "inconsist" is a keyword for LogicalContradiction
        assert_eq!(
            classify_failure("inconsistent reasoning"),
            "LogicalContradiction"
        );
    }

    // ----- classify_failure_modes tests -----

    #[test]
    fn test_classify_failure_modes_batch() {
        let modes = vec![
            "arithmetic error".to_string(),
            "syntax".to_string(),
            "arithmetic problem".to_string(),
            "unknown stuff".to_string(),
        ];

        let counts = classify_failure_modes(&modes);

        assert_eq!(counts.get("NumericError"), Some(&2));
        assert_eq!(counts.get("SyntaxFailure"), Some(&1));
        assert_eq!(counts.get("Uncategorized"), Some(&1));
    }

    #[test]
    fn test_classify_failure_modes_empty() {
        let modes: Vec<String> = vec![];
        let counts = classify_failure_modes(&modes);
        assert!(counts.is_empty());
    }

    // ----- compress_constraints tests -----

    #[test]
    fn test_compress_constraints_known_rules() {
        // Test with actual ANTIBODY_MAP rules
        let constraints = vec![
            ANTIBODY_MAP.get("NumericError").unwrap().to_string(),
            ANTIBODY_MAP.get("SyntaxFailure").unwrap().to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("arith"));
        assert!(compressed.contains("syntax"));
        assert!(compressed.contains("```yaml"));
        assert!(compressed.contains("rules:"));
    }

    #[test]
    fn test_compress_constraints_topology_warnings() {
        let constraints = vec![
            "TOPOLOGY CONSTRAINT [5\u{d7} failures]: Do NOT use 'n5:e4:b2:m3:d2' reasoning shape (dominant failure: logical error). INSTEAD: Use BRANCHING reasoning. Break the problem into 2-3 independent sub-problems.".to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("topology_bans:"));
        assert!(compressed.contains("n5:e4:b2:m3:d2"));
        assert!(compressed.contains("5x"));
        assert!(compressed.contains("logical error"));
    }

    #[test]
    fn test_compress_constraints_node_failure() {
        let constraints = vec![
            "NODE FAILURE [compute_derivative]: Failed to apply chain rule correctly. Do NOT repeat this reasoning step without structural changes.".to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("node:"));
        assert!(compressed.contains("compute_derivative"));
    }

    #[test]
    fn test_compress_constraints_empty() {
        let constraints: Vec<String> = vec![];
        let compressed = compress_constraints(&constraints);
        assert!(compressed.is_empty());
    }

    #[test]
    fn test_compress_constraints_unknown() {
        let constraints =
            vec!["Some completely custom constraint that is not recognized".to_string()];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("custom:"));
        // Should have a 6-char hex hash
        assert!(compressed.contains("Some completely custom constraint"));
    }

    // ----- curvature_energy tests -----

    #[test]
    fn test_curvature_energy_opposing_constraints() {
        let constraints = vec![
            "Use BRANCHING reasoning to solve this".to_string(),
            "Follow a LINEAR path through the problem".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        assert!(
            energy > 0.0,
            "Expected positive energy for opposing constraints"
        );
        assert_eq!(conflicts.len(), 1);
        assert_eq!(conflicts[0].index_i, 0);
        assert_eq!(conflicts[0].index_j, 1);
    }

    #[test]
    fn test_curvature_energy_compatible_constraints() {
        let constraints = vec![
            "verify arithmetic step by step".to_string(),
            "check unit conversions carefully".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(
            energy, 0.0,
            "Expected zero energy for compatible constraints"
        );
        assert!(conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_multiple_oppositions() {
        let constraints = vec![
            "Use BRANCHING and VERBOSE explanations".to_string(),
            "Stay LINEAR and TERSE".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        // Should find at least one opposition pair
        assert!(energy >= 1.0);
        assert!(!conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_empty() {
        let constraints: Vec<String> = vec![];
        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(energy, 0.0);
        assert!(conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_single_constraint() {
        let constraints = vec!["Just one constraint".to_string()];
        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(energy, 0.0);
        assert!(conflicts.is_empty());
    }

    // ----- Integration tests -----

    #[test]
    fn test_all_categories_have_antibodies() {
        // Every canonical category should have an antibody rule
        let missing: Vec<_> = CANONICAL_FAILURE_CATEGORIES
            .keys()
            .filter(|category| !ANTIBODY_MAP.contains_key(*category))
            .collect();
        assert!(
            missing.is_empty(),
            "Categories missing from ANTIBODY_MAP: {:?}",
            missing
        );
    }

    #[test]
    fn test_category_codes_match_antibody_map() {
        // Every category code should map to a valid antibody
        let missing: Vec<_> = CATEGORY_CODES
            .keys()
            .filter(|category| !ANTIBODY_MAP.contains_key(*category))
            .collect();
        assert!(
            missing.is_empty(),
            "Category codes not in ANTIBODY_MAP: {:?}",
            missing
        );
    }

    #[test]
    fn test_opposition_pairs_symmetric_detection() {
        // Both orderings should be detected
        let constraints1 = vec![
            "branching approach".to_string(),
            "linear method".to_string(),
        ];
        let constraints2 = vec![
            "linear method".to_string(),
            "branching approach".to_string(),
        ];

        let (e1, _) = curvature_energy(&constraints1);
        let (e2, _) = curvature_energy(&constraints2);

        assert_eq!(e1, e2, "Energy should be symmetric");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__antibody_system.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__antibody_system.rs bytes=22877 sha256=e9ba9b0b7194a36a373b5223d01770e7ffab70ad65030c04ef378b18145c6a6f

use pyo3::prelude::*;
use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::sync::LazyLock;

pub static CANONICAL_FAILURE_CATEGORIES: LazyLock<HashMap<&'static str, Vec<&'static str>>> =
    LazyLock::new(|| {
        let mut m = HashMap::new();
        m.insert(
            "NumericError",
            vec![
                "numerical calculation error",
                "arithmetic",
                "numeric",
                "calculation error",
                "incorrect computation",
                "rounding",
            ],
        );
        m.insert(
            "UnitMismatch",
            vec![
                "unit",
                "conversion",
                "mismatch",
                "dimensional",
                "mhz",
                "hz",
                "radians",
                "degrees",
            ],
        );
        m.insert(
            "FormulaMisuse",
            vec![
                "formula",
                "misapplication",
                "wrong substitution",
                "misuse",
                "incorrect formula",
                "mathematical inaccuracy",
                "false_lemma",
                "tautological_lemma",
            ],
        );
        m.insert(
            "IncompleteCode",
            vec![
                "incomplete",
                "missing",
                "skeleton",
                "no_code",
                "empty",
                "stub",
                "unfinished",
                "incomplete_proof",
                "missing_proof",
                "dummy_definitions",
                "fragmented",
            ],
        );
        m.insert(
            "SyntaxFailure",
            vec![
                "syntax",
                "parse",
                "compilation",
                "type error",
                "parse_error",
                "elaboration_error",
                "type_error",
            ],
        );
        m.insert(
            "LogicalContradiction",
            vec![
                "contradiction",
                "logical",
                "inconsist",
                "hallucination",
                "narrative",
                "incorrect problem solution",
                "flawed",
            ],
        );
        m.insert(
            "DerivationGap",
            vec![
                "derivation",
                "explanation",
                "presentation",
                "missing derivation",
                "insufficient",
            ],
        );
        m
    });

pub static ANTIBODY_MAP: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut m = HashMap::new();

    m.insert(
        "NumericError",
        "RULE: verify all arithmetic \u{2014} compute Omega*t step by step, check units match",
    );
    m.insert(
        "UnitMismatch",
        "RULE: 10 MHz = 10e6 Hz, 25 ns = 25e-9 s \u{2014} always convert to SI base units first",
    );
    m.insert(
        "FormulaMisuse",
        "RULE: P(|1>) = sin^2(Omega*t/2) \u{2014} the /2 goes INSIDE the sin argument, not outside",
    );
    m.insert(
        "IncompleteCode",
        "RULE: output must be complete compilable Rust code with fn main() and all implementations",
    );
    m.insert(
        "SyntaxFailure",
        "RULE: output valid Rust \u{2014} use std::f64::consts::PI, proper fn signatures, type annotations",
    );
    m.insert(
        "LogicalContradiction",
        "RULE: if you state a numerical result, verify it matches your formula computation",
    );
    m.insert(
        "DerivationGap",
        "RULE: show the derivation steps, not just the final formula",
    );

    m.insert(
        "typeclass_synthesis_failure",
        "RULE: named instances only (haveI/letI), never anonymous typeclass binders in \u{2203}",
    );
    m.insert(
        "elaboration_error",
        "RULE: all implicits must be inferrable; use @ for explicit application",
    );
    m.insert(
        "incomplete_proof",
        "RULE: complete proof required, never use sorry",
    );
    m.insert(
        "mathematical_inaccuracy",
        "RULE: verify every numerical computation step by step",
    );
    m.insert(
        "missing_import",
        "RULE: include all required imports at the top of the file",
    );
    m.insert(
        "universe_mismatch",
        "RULE: explicit universe declarations, consistent across all structures",
    );
    m.insert(
        "missing_proof",
        "RULE: every theorem and lemma must have a proof body",
    );
    m.insert(
        "dummy_definitions",
        "RULE: no axiomatized shims \u{2014} use real types or build from primitives",
    );
    m.insert(
        "fragmented_submission",
        "RULE: output one complete file, no meta-commentary or self-reflection",
    );
    m.insert(
        "typeclass_resolution_error",
        "RULE: register instances properly in the type system",
    );
    m.insert(
        "trivial_counterexample",
        "RULE: ensure injectivity constraints are preserved",
    );
    m.insert(
        "sorry_used",
        "RULE: never use sorry \u{2014} provide complete proof terms",
    );
    m.insert(
        "missing_assumption",
        "RULE: include all required hypotheses",
    );
    m.insert(
        "type_error",
        "RULE: use correct type signatures for all declarations",
    );
    m.insert(
        "NO_CODE",
        "RULE: output must be valid code, no prose or commentary",
    );
    m.insert(
        "FORMAT_VIOLATION",
        "RULE: single complete file with imports at top",
    );
    m.insert(
        "parse_error",
        "RULE: output syntactically valid code that compiles",
    );
    m.insert(
        "false_lemma",
        "RULE: every lemma must state a non-trivially-true proposition",
    );
    m.insert(
        "tautological_lemma",
        "RULE: lemmas must prove substance, not restate axioms",
    );

    m
});

pub static OPPOSITION_PAIRS: LazyLock<Vec<(&'static str, &'static str)>> = LazyLock::new(|| {
    vec![
        ("branching", "linear"),
        ("decompose", "focused"),
        ("branch", "single approach"),
        ("break", "follow it deeply"),
        ("sub-problems", "pick one"),
        ("more steps", "concise"),
        ("shallow", "deep"),
        ("multiple", "single"),
        ("verbose", "terse"),
        ("speculation", "hypothes"),
    ]
});

static CATEGORY_CODES: LazyLock<HashMap<&'static str, &'static str>> = LazyLock::new(|| {
    let mut m = HashMap::new();
    m.insert("NumericError", "arith");
    m.insert("UnitMismatch", "units");
    m.insert("FormulaMisuse", "formula");
    m.insert("IncompleteCode", "complete");
    m.insert("SyntaxFailure", "syntax");
    m.insert("LogicalContradiction", "logic");
    m.insert("DerivationGap", "derive");
    m.insert("typeclass_synthesis_failure", "tc_synth");
    m.insert("elaboration_error", "elab");
    m.insert("incomplete_proof", "proof");
    m.insert("mathematical_inaccuracy", "math_acc");
    m.insert("missing_import", "import");
    m.insert("universe_mismatch", "universe");
    m.insert("missing_proof", "no_proof");
    m.insert("dummy_definitions", "no_shim");
    m.insert("fragmented_submission", "frag");
    m.insert("typeclass_resolution_error", "tc_res");
    m.insert("trivial_counterexample", "trivial");
    m.insert("sorry_used", "sorry");
    m.insert("missing_assumption", "hyp");
    m.insert("type_error", "type");
    m.insert("NO_CODE", "no_code");
    m.insert("FORMAT_VIOLATION", "format");
    m.insert("parse_error", "parse");
    m.insert("false_lemma", "false_lem");
    m.insert("tautological_lemma", "taut_lem");
    m
});

static CONSTRAINT_TO_CODE: LazyLock<HashMap<String, &'static str>> = LazyLock::new(|| {
    CATEGORY_CODES
        .iter()
        .filter_map(|(cat, code)| ANTIBODY_MAP.get(cat).map(|rule| (rule.to_string(), *code)))
        .collect()
});

pub fn classify_failure(raw_mode: &str) -> String {
    let raw_lower = raw_mode.to_lowercase().replace('_', " ");

    CANONICAL_FAILURE_CATEGORIES
        .iter()
        .find(|(_, keywords)| {
            keywords
                .iter()
                .any(|kw| raw_lower.contains(&kw.to_lowercase()))
        })
        .map(|(category, _)| (*category).to_string())
        .unwrap_or_else(|| "Uncategorized".to_string())
}

pub fn classify_failure_modes(failure_modes: &[String]) -> HashMap<String, usize> {
    failure_modes.iter().fold(HashMap::new(), |mut counts, fm| {
        let cat = classify_failure(fm);
        *counts.entry(cat).or_insert(0) += 1;
        counts
    })
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConflictRecord {
    pub index_i: usize,
    pub index_j: usize,
    pub keyword_a: String,
    pub keyword_b: String,
}

pub fn curvature_energy(constraints_list: &[String]) -> (f64, Vec<ConflictRecord>) {
    let conflicts: Vec<ConflictRecord> = constraints_list
        .iter()
        .enumerate()
        .flat_map(|(i, ci)| {
            let ci_lower = ci.to_lowercase();
            constraints_list
                .iter()
                .enumerate()
                .skip(i + 1)
                .filter_map(move |(j, cj)| {
                    let cj_lower = cj.to_lowercase();
                    OPPOSITION_PAIRS.iter().find_map(|(a, b)| {
                        let a_in_ci = ci_lower.contains(*a);
                        let b_in_cj = cj_lower.contains(*b);
                        let b_in_ci = ci_lower.contains(*b);
                        let a_in_cj = cj_lower.contains(*a);

                        if (a_in_ci && b_in_cj) || (b_in_ci && a_in_cj) {
                            Some(ConflictRecord {
                                index_i: i,
                                index_j: j,
                                keyword_a: a.to_string(),
                                keyword_b: b.to_string(),
                            })
                        } else {
                            None
                        }
                    })
                })
        })
        .collect();

    let energy = conflicts.len() as f64;
    (energy, conflicts)
}

pub fn compress_constraints(constraints: &[String]) -> String {
    if constraints.is_empty() {
        return String::new();
    }

    let topo_re = Regex::new(
        r"TOPOLOGY CONSTRAINT \[(\d+)\u{d7} failures\]: Do NOT use '([^']+)' reasoning shape \(dominant failure: ([^)]+)\)\. INSTEAD: (.+)"
    ).unwrap();

    let node_re =
        Regex::new(r"NODE FAILURE \[([^\]]+)\]: (.+)\. Do NOT repeat this reasoning step").unwrap();

    enum ConstraintClass {
        Coded(String),
        Topo(String),
    }

    let classified: Vec<ConstraintClass> = constraints
        .iter()
        .map(|c| {
            if let Some(code) = CONSTRAINT_TO_CODE.get(c) {
                return ConstraintClass::Coded((*code).to_string());
            }

            if let Some(caps) = topo_re.captures(c) {
                let occ = &caps[1];
                let sig = &caps[2];
                let dom = &caps[3];
                let rx = &caps[4];

                let rx_short: String = rx
                    .split('.')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .chars()
                    .take(60)
                    .collect();

                return ConstraintClass::Topo(format!("{sig}: {occ}x|{dom}|{rx_short}"));
            }

            if let Some(caps) = node_re.captures(c) {
                let label = &caps[1];
                let failure = &caps[2];

                let label_short: String = label.chars().take(20).collect();
                let failure_short: String = failure.chars().take(30).collect();

                return ConstraintClass::Coded(format!("node:{label_short}={failure_short}"));
            }

            let mut hasher = Sha256::new();
            hasher.update(c.as_bytes());
            let hash = hasher.finalize();
            let fp: String = hex::encode(&hash[..3]); // 6 hex chars

            let text_short: String = c.chars().take(40).collect();
            ConstraintClass::Coded(format!("custom:{fp}={text_short}"))
        })
        .collect();

    let (coded, topo_entries): (Vec<_>, Vec<_>) =
        classified
            .into_iter()
            .fold((Vec::new(), Vec::new()), |(mut coded, mut topo), item| {
                match item {
                    ConstraintClass::Coded(s) => coded.push(s),
                    ConstraintClass::Topo(s) => topo.push(s),
                }
                (coded, topo)
            });

    let mut lines = vec!["```yaml".to_string(), "antibodies:".to_string()];

    if !coded.is_empty() {
        lines.push(format!("  rules: [{}]", coded.join(", ")));
    }

    if !topo_entries.is_empty() {
        lines.push("  topology_bans:".to_string());
        let topo_lines: Vec<String> = topo_entries
            .into_iter()
            .map(|te| format!("    - {te}"))
            .collect();
        lines.extend(topo_lines);
    }

    lines.push("```".to_string());
    lines.join("\n")
}

#[pyfunction]
pub fn classify_failure_rs(raw_mode: &str) -> String {
    classify_failure(raw_mode)
}

#[pyfunction]
pub fn classify_failure_modes_rs(failure_modes: Vec<String>) -> PyResult<String> {
    let counts = classify_failure_modes(&failure_modes);
    serde_json::to_string(&counts)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

#[pyfunction]
pub fn compress_constraints_rs(constraints: Vec<String>) -> String {
    compress_constraints(&constraints)
}

#[pyfunction]
pub fn curvature_energy_rs(constraints: Vec<String>) -> PyResult<String> {
    let (energy, conflicts) = curvature_energy(&constraints);

    let conflict_tuples: Vec<(usize, usize, String, String)> = conflicts
        .into_iter()
        .map(|c| (c.index_i, c.index_j, c.keyword_a, c.keyword_b))
        .collect();

    let result = serde_json::json!({
        "energy": energy,
        "conflicts": conflict_tuples,
    });

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

#[pyfunction]
pub fn get_canonical_categories_rs() -> PyResult<String> {
    let categories: HashMap<String, Vec<String>> = CANONICAL_FAILURE_CATEGORIES
        .iter()
        .map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect()))
        .collect();

    serde_json::to_string(&categories)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

#[pyfunction]
pub fn get_antibody_map_rs() -> PyResult<String> {
    let map: HashMap<String, String> = ANTIBODY_MAP
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();

    serde_json::to_string(&map)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_failure_numeric_error() {
        assert_eq!(
            classify_failure("numerical calculation error"),
            "NumericError"
        );
    }

    #[test]
    fn test_classify_failure_syntax() {
        assert_eq!(classify_failure("syntax"), "SyntaxFailure");
    }

    #[test]
    fn test_classify_failure_unknown() {
        assert_eq!(
            classify_failure("completely unknown issue"),
            "Uncategorized"
        );
    }

    #[test]
    fn test_classify_failure_case_insensitive() {
        assert_eq!(
            classify_failure("NUMERICAL CALCULATION ERROR"),
            "NumericError"
        );
        assert_eq!(classify_failure("Arithmetic"), "NumericError");
    }

    #[test]
    fn test_classify_failure_underscore_normalization() {
        assert_eq!(classify_failure("type_error"), "SyntaxFailure");
        assert_eq!(classify_failure("parse_error"), "SyntaxFailure");
    }

    #[test]
    fn test_classify_failure_partial_match() {
        assert_eq!(
            classify_failure("inconsistent reasoning"),
            "LogicalContradiction"
        );
    }

    #[test]
    fn test_classify_failure_modes_batch() {
        let modes = vec![
            "arithmetic error".to_string(),
            "syntax".to_string(),
            "arithmetic problem".to_string(),
            "unknown stuff".to_string(),
        ];

        let counts = classify_failure_modes(&modes);

        assert_eq!(counts.get("NumericError"), Some(&2));
        assert_eq!(counts.get("SyntaxFailure"), Some(&1));
        assert_eq!(counts.get("Uncategorized"), Some(&1));
    }

    #[test]
    fn test_classify_failure_modes_empty() {
        let modes: Vec<String> = vec![];
        let counts = classify_failure_modes(&modes);
        assert!(counts.is_empty());
    }

    #[test]
    fn test_compress_constraints_known_rules() {
        let constraints = vec![
            ANTIBODY_MAP.get("NumericError").unwrap().to_string(),
            ANTIBODY_MAP.get("SyntaxFailure").unwrap().to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("arith"));
        assert!(compressed.contains("syntax"));
        assert!(compressed.contains("```yaml"));
        assert!(compressed.contains("rules:"));
    }

    #[test]
    fn test_compress_constraints_topology_warnings() {
        let constraints = vec![
            "TOPOLOGY CONSTRAINT [5\u{d7} failures]: Do NOT use 'n5:e4:b2:m3:d2' reasoning shape (dominant failure: logical error). INSTEAD: Use BRANCHING reasoning. Break the problem into 2-3 independent sub-problems.".to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("topology_bans:"));
        assert!(compressed.contains("n5:e4:b2:m3:d2"));
        assert!(compressed.contains("5x"));
        assert!(compressed.contains("logical error"));
    }

    #[test]
    fn test_compress_constraints_node_failure() {
        let constraints = vec![
            "NODE FAILURE [compute_derivative]: Failed to apply chain rule correctly. Do NOT repeat this reasoning step without structural changes.".to_string(),
        ];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("node:"));
        assert!(compressed.contains("compute_derivative"));
    }

    #[test]
    fn test_compress_constraints_empty() {
        let constraints: Vec<String> = vec![];
        let compressed = compress_constraints(&constraints);
        assert!(compressed.is_empty());
    }

    #[test]
    fn test_compress_constraints_unknown() {
        let constraints =
            vec!["Some completely custom constraint that is not recognized".to_string()];

        let compressed = compress_constraints(&constraints);

        assert!(compressed.contains("custom:"));
        assert!(compressed.contains("Some completely custom constraint"));
    }

    #[test]
    fn test_curvature_energy_opposing_constraints() {
        let constraints = vec![
            "Use BRANCHING reasoning to solve this".to_string(),
            "Follow a LINEAR path through the problem".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        assert!(
            energy > 0.0,
            "Expected positive energy for opposing constraints"
        );
        assert_eq!(conflicts.len(), 1);
        assert_eq!(conflicts[0].index_i, 0);
        assert_eq!(conflicts[0].index_j, 1);
    }

    #[test]
    fn test_curvature_energy_compatible_constraints() {
        let constraints = vec![
            "verify arithmetic step by step".to_string(),
            "check unit conversions carefully".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(
            energy, 0.0,
            "Expected zero energy for compatible constraints"
        );
        assert!(conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_multiple_oppositions() {
        let constraints = vec![
            "Use BRANCHING and VERBOSE explanations".to_string(),
            "Stay LINEAR and TERSE".to_string(),
        ];

        let (energy, conflicts) = curvature_energy(&constraints);

        assert!(energy >= 1.0);
        assert!(!conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_empty() {
        let constraints: Vec<String> = vec![];
        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(energy, 0.0);
        assert!(conflicts.is_empty());
    }

    #[test]
    fn test_curvature_energy_single_constraint() {
        let constraints = vec!["Just one constraint".to_string()];
        let (energy, conflicts) = curvature_energy(&constraints);

        assert_eq!(energy, 0.0);
        assert!(conflicts.is_empty());
    }

    #[test]
    fn test_all_categories_have_antibodies() {
        let missing: Vec<_> = CANONICAL_FAILURE_CATEGORIES
            .keys()
            .filter(|category| !ANTIBODY_MAP.contains_key(*category))
            .collect();
        assert!(
            missing.is_empty(),
            "Categories missing from ANTIBODY_MAP: {:?}",
            missing
        );
    }

    #[test]
    fn test_category_codes_match_antibody_map() {
        let missing: Vec<_> = CATEGORY_CODES
            .keys()
            .filter(|category| !ANTIBODY_MAP.contains_key(*category))
            .collect();
        assert!(
            missing.is_empty(),
            "Category codes not in ANTIBODY_MAP: {:?}",
            missing
        );
    }

    #[test]
    fn test_opposition_pairs_symmetric_detection() {
        let constraints1 = vec![
            "branching approach".to_string(),
            "linear method".to_string(),
        ];
        let constraints2 = vec![
            "linear method".to_string(),
            "branching approach".to_string(),
        ];

        let (e1, _) = curvature_energy(&constraints1);
        let (e2, _) = curvature_energy(&constraints2);

        assert_eq!(e1, e2, "Energy should be symmetric");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__antibody_system.rs
