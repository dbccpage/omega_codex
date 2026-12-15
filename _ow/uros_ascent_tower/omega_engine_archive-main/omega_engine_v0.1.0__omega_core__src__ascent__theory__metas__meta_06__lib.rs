//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-6 Supervisor: Field coherence, regime consistency, compression safety.
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/meta6_supervisor.py`.
//! Types: AbstractionField, RegimeSelection, FieldCoherenceReport.
//! Validators: RULE_M6_001 (field coherence), RULE_M6_002 (regime consistency),
//!             RULE_M6_003 (compression safety).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

/// Thresholds aligned with sbe_audit.py.
pub const SYMMETRY_THRESHOLD: f64 = 0.8;
pub const ENTROPY_THRESHOLD: f64 = 0.3;

// ---------------------------------------------------------------------------
// Data types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct AbstractionField {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub stability_score: f64,
    #[pyo3(get)]
    pub entropy_score: f64,
}

#[pymethods]
impl AbstractionField {
    #[new]
    fn py_new(name: String, stability_score: f64, entropy_score: f64) -> Self {
        Self {
            name,
            stability_score,
            entropy_score,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "AbstractionField(name='{}', stability={:.2}, entropy={:.2})",
            self.name, self.stability_score, self.entropy_score
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct RegimeSelection {
    #[pyo3(get)]
    pub selected_field: String,
    #[pyo3(get)]
    pub fallback_field: String,
    #[pyo3(get)]
    pub rationale: String,
}

#[pymethods]
impl RegimeSelection {
    #[new]
    fn py_new(selected_field: String, fallback_field: String, rationale: String) -> Self {
        Self {
            selected_field,
            fallback_field,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "RegimeSelection(selected='{}', fallback='{}', rationale='{}')",
            self.selected_field, self.fallback_field, self.rationale
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct FieldCoherenceReport {
    #[pyo3(get)]
    pub is_coherent: bool,
    #[pyo3(get)]
    pub cross_field_alignment: f64,
    #[pyo3(get)]
    pub magic_gaps: Vec<String>,
}

#[pymethods]
impl FieldCoherenceReport {
    #[new]
    #[pyo3(signature = (is_coherent, cross_field_alignment, magic_gaps=vec![]))]
    fn py_new(is_coherent: bool, cross_field_alignment: f64, magic_gaps: Vec<String>) -> Self {
        Self {
            is_coherent,
            cross_field_alignment,
            magic_gaps,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "FieldCoherenceReport(coherent={}, alignment={:.2}, gaps={:?})",
            self.is_coherent, self.cross_field_alignment, self.magic_gaps
        )
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M6_001: Cross-field coherence check.
/// Flags when symmetry < threshold or entropy > threshold.
pub fn validate_field_coherence(fields: &[AbstractionField]) -> Vec<Issue> {
    let mut issues = Vec::new();
    {
        let mut __iter = (fields).into_iter();
        loop {
            match __iter.next() {
                Some(f) => {
                    if f.stability_score < SYMMETRY_THRESHOLD {
                        issues.push(Issue {
                            code: "RULE_M6_001".into(),
                            message: format!(
                                "Field '{}' stability_score {} below threshold {}",
                                f.name, f.stability_score, SYMMETRY_THRESHOLD
                            ),
                            subject: "field_coherence".into(),
                            severity: Severity::WARN,
                            details: Some(serde_json::json!({
                                "field": f.name,
                                "stability_score": f.stability_score,
                            })),
                        });
                    }
                    if f.entropy_score > ENTROPY_THRESHOLD {
                        issues.push(Issue {
                            code: "RULE_M6_001".into(),
                            message: format!(
                                "Field '{}' entropy_score {} above threshold {}",
                                f.name, f.entropy_score, ENTROPY_THRESHOLD
                            ),
                            subject: "field_coherence".into(),
                            severity: Severity::WARN,
                            details: Some(serde_json::json!({
                                "field": f.name,
                                "entropy_score": f.entropy_score,
                            })),
                        });
                    }
                }
                None => break,
            }
        }
    }
    issues
}

/// RULE_M6_002: Selected regime must exist in fields and be stable.
pub fn validate_regime_consistency(
    selection: &RegimeSelection,
    fields: &[AbstractionField],
) -> Vec<Issue> {
    let mut issues = Vec::new();
    let names: std::collections::HashSet<&str> = fields.iter().map(|f| f.name.as_str()).collect();

    if !names.contains(selection.selected_field.as_str()) {
        issues.push(Issue {
            code: "RULE_M6_002".into(),
            message: format!(
                "Selected field '{}' not in available fields",
                selection.selected_field
            ),
            subject: "regime_selection".into(),
            severity: Severity::ERROR,
            details: Some(serde_json::json!({
                "available": names.iter().collect::<Vec<_>>(),
            })),
        });
    }

    if !selection.fallback_field.is_empty() && !names.contains(selection.fallback_field.as_str()) {
        issues.push(Issue {
            code: "RULE_M6_002".into(),
            message: format!(
                "Fallback field '{}' not in available fields",
                selection.fallback_field
            ),
            subject: "regime_selection".into(),
            severity: Severity::WARN,
            details: None,
        });
    }

    {
        let mut __iter = (fields).into_iter();
        loop {
            match __iter.next() {
                Some(f) => {
                    if f.name == selection.selected_field && f.stability_score < SYMMETRY_THRESHOLD
                    {
                        issues.push(Issue {
                            code: "RULE_M6_002".into(),
                            message: format!(
                                "Selected field '{}' is not stable (score={})",
                                f.name, f.stability_score
                            ),
                            subject: "regime_selection".into(),
                            severity: Severity::ERROR,
                            details: None,
                        });
                    }
                }
                None => break,
            }
        }
    }

    issues
}

/// RULE_M6_003: Compression safety — at least one stable field.
pub fn validate_compression_safety(
    fields: &[AbstractionField],
    min_fields_for_compression: usize,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if fields.len() < min_fields_for_compression {
        return issues;
    }
    let stable_count = fields
        .iter()
        .filter(|f| f.stability_score >= SYMMETRY_THRESHOLD)
        .count();
    if stable_count == 0 {
        issues.push(Issue {
            code: "RULE_M6_003".into(),
            message: "Cannot safely compress fields: no stable field to anchor compression".into(),
            subject: "compression".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "field_count": fields.len(),
            })),
        });
    }
    issues
}

/// Run all Meta6 rules.
pub fn validate_meta6(
    fields: &[AbstractionField],
    selection: Option<&RegimeSelection>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_field_coherence(fields));
    issues.extend(validate_compression_safety(fields, 2));
    if let Some(sel) = selection {
        issues.extend(validate_regime_consistency(sel, fields));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_field_coherence")]
pub fn py_validate_field_coherence(fields: Vec<AbstractionField>) -> Vec<Issue> {
    validate_field_coherence(&fields)
}

#[pyfunction]
#[pyo3(name = "validate_regime_consistency")]
pub fn py_validate_regime_consistency(
    selection: &RegimeSelection,
    fields: Vec<AbstractionField>,
) -> Vec<Issue> {
    validate_regime_consistency(selection, &fields)
}

#[pyfunction]
#[pyo3(name = "validate_compression_safety")]
#[pyo3(signature = (fields, min_fields_for_compression=2))]
pub fn py_validate_compression_safety(
    fields: Vec<AbstractionField>,
    min_fields_for_compression: usize,
) -> Vec<Issue> {
    validate_compression_safety(&fields, min_fields_for_compression)
}

#[pyfunction]
#[pyo3(name = "validate_meta6")]
#[pyo3(signature = (fields, selection=None))]
pub fn py_validate_meta6(
    fields: Vec<AbstractionField>,
    selection: Option<&RegimeSelection>,
) -> Vec<Issue> {
    validate_meta6(&fields, selection)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<AbstractionField>()?;
    m.add_class::<RegimeSelection>()?;
    m.add_class::<FieldCoherenceReport>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_field_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_regime_consistency, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_compression_safety, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta6, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m6_001_low_stability_flags() {
        let fields = vec![AbstractionField {
            name: "algebra".into(),
            stability_score: 0.5,
            entropy_score: 0.1,
        }];
        let issues = validate_field_coherence(&fields);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M6_001");
    }

    #[test]
    fn m6_001_high_entropy_flags() {
        let fields = vec![AbstractionField {
            name: "topology".into(),
            stability_score: 0.9,
            entropy_score: 0.5,
        }];
        let issues = validate_field_coherence(&fields);
        assert_eq!(issues.len(), 1);
        assert!(issues[0].message.contains("entropy_score"));
    }

    #[test]
    fn m6_001_stable_clean() {
        let fields = vec![AbstractionField {
            name: "analysis".into(),
            stability_score: 0.9,
            entropy_score: 0.2,
        }];
        assert!(validate_field_coherence(&fields).is_empty());
    }

    #[test]
    fn m6_002_missing_field() {
        let sel = RegimeSelection {
            selected_field: "missing".into(),
            fallback_field: "".into(),
            rationale: "test".into(),
        };
        let fields = vec![AbstractionField {
            name: "algebra".into(),
            stability_score: 0.9,
            entropy_score: 0.1,
        }];
        let issues = validate_regime_consistency(&sel, &fields);
        assert!(issues
            .iter()
            .any(|i| i.message.contains("not in available")));
    }

    #[test]
    fn m6_003_all_unstable() {
        let fields = vec![
            AbstractionField {
                name: "a".into(),
                stability_score: 0.3,
                entropy_score: 0.1,
            },
            AbstractionField {
                name: "b".into(),
                stability_score: 0.2,
                entropy_score: 0.1,
            },
        ];
        let issues = validate_compression_safety(&fields, 2);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M6_003");
    }

    #[test]
    fn m6_003_has_stable_ok() {
        let fields = vec![
            AbstractionField {
                name: "a".into(),
                stability_score: 0.9,
                entropy_score: 0.1,
            },
            AbstractionField {
                name: "b".into(),
                stability_score: 0.2,
                entropy_score: 0.1,
            },
        ];
        assert!(validate_compression_safety(&fields, 2).is_empty());
    }
}
