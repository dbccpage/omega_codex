//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-7 Pedagogy: Magic Gap, scaffold coherence, prerequisite coverage.
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/meta7_pedagogy.py`.
//! Types: ConceptType, MagicGapScore, ScaffoldSpec, ContentEvaluation.
//! Validators: RULE_M7_001 (magic gap), RULE_M7_002 (scaffold coherence),
//!             RULE_M7_003 (prerequisite coverage).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

/// Thresholds from meta7_pedagogy codex.
pub const MAGIC_GAP_THRESHOLD: f64 = 0.4;
pub const PREREQUISITE_COVERAGE_THRESHOLD: f64 = 0.8;

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[pyclass(frozen, eq, eq_int)]
pub enum ConceptType {
    #[pyo3(name = "CLASSICAL")]
    Classical,
    #[pyo3(name = "PROTOTYPE")]
    Prototype,
    #[pyo3(name = "COMPOSITIONAL")]
    Compositional,
}

#[pymethods]
impl ConceptType {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            ConceptType::Classical => "classical",
            ConceptType::Prototype => "prototype",
            ConceptType::Compositional => "compositional",
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ConceptType.{}",
            match self {
                ConceptType::Classical => "CLASSICAL",
                ConceptType::Prototype => "PROTOTYPE",
                ConceptType::Compositional => "COMPOSITIONAL",
            }
        )
    }

    fn __str__(&self) -> &'static str {
        self.value()
    }
}

// ---------------------------------------------------------------------------
// Data types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct MagicGapScore {
    #[pyo3(get)]
    pub intrinsic: f64,
    #[pyo3(get)]
    pub extrinsic: f64,
    #[pyo3(get)]
    pub score: f64,
    #[pyo3(get)]
    pub verdict: String,
}

#[pymethods]
impl MagicGapScore {
    #[new]
    fn py_new(intrinsic: f64, extrinsic: f64, score: f64, verdict: String) -> Self {
        Self {
            intrinsic,
            extrinsic,
            score,
            verdict,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "MagicGapScore(score={:.2}, verdict='{}')",
            self.score, self.verdict
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ScaffoldSpec {
    #[pyo3(get)]
    pub concept_type: ConceptType,
    #[pyo3(get)]
    pub scaffold_template: String,
    #[pyo3(get)]
    pub bloom_level: String,
}

#[pymethods]
impl ScaffoldSpec {
    #[new]
    fn py_new(concept_type: ConceptType, scaffold_template: String, bloom_level: String) -> Self {
        Self {
            concept_type,
            scaffold_template,
            bloom_level,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ScaffoldSpec(type={:?}, template='{}', bloom='{}')",
            self.concept_type, self.scaffold_template, self.bloom_level
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ContentEvaluation {
    #[pyo3(get)]
    pub magic_gap: MagicGapScore,
    #[pyo3(get)]
    pub scaffold_coherence: f64,
    #[pyo3(get)]
    pub prerequisite_coverage: f64,
}

#[pymethods]
impl ContentEvaluation {
    #[new]
    fn py_new(
        magic_gap: MagicGapScore,
        scaffold_coherence: f64,
        prerequisite_coverage: f64,
    ) -> Self {
        Self {
            magic_gap,
            scaffold_coherence,
            prerequisite_coverage,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ContentEvaluation(gap={:.2}, scaffold={:.2}, prereqs={:.2})",
            self.magic_gap.score, self.scaffold_coherence, self.prerequisite_coverage
        )
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn compute_magic_gap(intrinsic: f64, extrinsic: f64) -> f64 {
    let total = intrinsic + extrinsic;
    if total <= 0.0 {
        return 0.0;
    }
    intrinsic / total
}

/// Scaffold templates allowed per concept type.
fn allowed_templates(ct: ConceptType) -> &'static [&'static str] {
    match ct {
        ConceptType::Classical => &["definition_example_practice", "definition_example"],
        ConceptType::Prototype => &["exemplar_contrast_boundary", "exemplar_contrast"],
        ConceptType::Compositional => &["build_up_from_parts", "compositional"],
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M7_001: Flag when M_gap > threshold (Magic State / bullshit risk).
pub fn validate_magic_gap(content: &str, evidence_count: u32, intrinsic_weight: f64) -> Vec<Issue> {
    let mut issues = Vec::new();
    let i_val = if content.is_empty() {
        0.0
    } else {
        (content.len() as f64 / 5000.0 * intrinsic_weight).min(1.0)
    };
    let s_val = (evidence_count as f64 / 10.0).min(1.0);
    let score = compute_magic_gap(i_val, s_val);
    if score > MAGIC_GAP_THRESHOLD {
        issues.push(Issue {
            code: "RULE_M7_001".into(),
            message: format!(
                "Magic Gap {:.2} above threshold {}; content may be Magic State (unsupported assertion)",
                score, MAGIC_GAP_THRESHOLD
            ),
            subject: "content".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "score": score,
                "evidence_count": evidence_count,
            })),
        });
    }
    issues
}

/// RULE_M7_002: concept_type must map to correct scaffold_template.
pub fn validate_scaffold_coherence(spec: &ScaffoldSpec) -> Vec<Issue> {
    let mut issues = Vec::new();
    let allowed = allowed_templates(spec.concept_type);
    let normalized = spec
        .scaffold_template
        .trim()
        .to_lowercase()
        .replace('-', "_");
    if !allowed.is_empty() && !allowed.contains(&normalized.as_str()) {
        issues.push(Issue {
            code: "RULE_M7_002".into(),
            message: format!(
                "Scaffold template '{}' does not match concept_type {}; expected one of {:?}",
                spec.scaffold_template,
                spec.concept_type.value(),
                allowed
            ),
            subject: "scaffold_spec".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "concept_type": spec.concept_type.value(),
            })),
        });
    }
    issues
}

/// RULE_M7_003: coverage ratio must be >= threshold.
pub fn validate_prerequisite_coverage(
    concept_graph_size: u32,
    concepts_tested: u32,
    threshold: f64,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if concept_graph_size == 0 {
        return issues;
    }
    let coverage = concepts_tested as f64 / concept_graph_size as f64;
    if coverage < threshold {
        issues.push(Issue {
            code: "RULE_M7_003".into(),
            message: format!(
                "Prerequisite coverage {:.2} below threshold {}; tested {} of {} concepts",
                coverage, threshold, concepts_tested, concept_graph_size
            ),
            subject: "prerequisite_coverage".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "concept_graph_size": concept_graph_size,
                "concepts_tested": concepts_tested,
                "coverage": coverage,
            })),
        });
    }
    issues
}

/// Run all Meta7 rules.
pub fn validate_meta7(
    content: &str,
    evidence_count: u32,
    scaffold_spec: Option<&ScaffoldSpec>,
    concept_graph_size: u32,
    concepts_tested: u32,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_magic_gap(content, evidence_count, 1.0));
    if let Some(spec) = scaffold_spec {
        issues.extend(validate_scaffold_coherence(spec));
    }
    if concept_graph_size > 0 {
        issues.extend(validate_prerequisite_coverage(
            concept_graph_size,
            concepts_tested,
            PREREQUISITE_COVERAGE_THRESHOLD,
        ));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_magic_gap")]
#[pyo3(signature = (content, evidence_count, intrinsic_weight=1.0))]
pub fn py_validate_magic_gap(
    content: &str,
    evidence_count: u32,
    intrinsic_weight: f64,
) -> Vec<Issue> {
    validate_magic_gap(content, evidence_count, intrinsic_weight)
}

#[pyfunction]
#[pyo3(name = "validate_scaffold_coherence")]
pub fn py_validate_scaffold_coherence(spec: &ScaffoldSpec) -> Vec<Issue> {
    validate_scaffold_coherence(spec)
}

#[pyfunction]
#[pyo3(name = "validate_prerequisite_coverage")]
#[pyo3(signature = (concept_graph_size, concepts_tested, threshold=0.8))]
pub fn py_validate_prerequisite_coverage(
    concept_graph_size: u32,
    concepts_tested: u32,
    threshold: f64,
) -> Vec<Issue> {
    validate_prerequisite_coverage(concept_graph_size, concepts_tested, threshold)
}

#[pyfunction]
#[pyo3(name = "validate_meta7")]
#[pyo3(signature = (content, evidence_count, scaffold_spec=None, concept_graph_size=0, concepts_tested=0))]
pub fn py_validate_meta7(
    content: &str,
    evidence_count: u32,
    scaffold_spec: Option<&ScaffoldSpec>,
    concept_graph_size: u32,
    concepts_tested: u32,
) -> Vec<Issue> {
    validate_meta7(
        content,
        evidence_count,
        scaffold_spec,
        concept_graph_size,
        concepts_tested,
    )
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<ConceptType>()?;
    m.add_class::<MagicGapScore>()?;
    m.add_class::<ScaffoldSpec>()?;
    m.add_class::<ContentEvaluation>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_magic_gap, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_scaffold_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        py_validate_prerequisite_coverage,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta7, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m7_001_high_gap_flags() {
        // Long content, no evidence → high magic gap
        let content = "a".repeat(6000);
        let issues = validate_magic_gap(&content, 0, 1.0);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_001");
    }

    #[test]
    fn m7_001_balanced_clean() {
        // Short content, high evidence → low magic gap
        let issues = validate_magic_gap("hello", 10, 1.0);
        assert!(issues.is_empty());
    }

    #[test]
    fn m7_002_wrong_template() {
        let spec = ScaffoldSpec {
            concept_type: ConceptType::Classical,
            scaffold_template: "build_up_from_parts".into(),
            bloom_level: "apply".into(),
        };
        let issues = validate_scaffold_coherence(&spec);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_002");
    }

    #[test]
    fn m7_002_correct_template() {
        let spec = ScaffoldSpec {
            concept_type: ConceptType::Classical,
            scaffold_template: "definition_example_practice".into(),
            bloom_level: "remember".into(),
        };
        assert!(validate_scaffold_coherence(&spec).is_empty());
    }

    #[test]
    fn m7_003_low_coverage() {
        let issues = validate_prerequisite_coverage(10, 5, 0.8);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_003");
    }

    #[test]
    fn m7_003_good_coverage() {
        assert!(validate_prerequisite_coverage(10, 9, 0.8).is_empty());
    }
}
