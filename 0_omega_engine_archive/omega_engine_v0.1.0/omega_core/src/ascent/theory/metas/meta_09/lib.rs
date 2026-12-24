//! --- yaml
//! title: meta9_rules
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta9_rules/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 5918053523ea09df58b72cc29b3c8917f6bce09db9e7bd555bd2854266dd17e6
//! version: 1
//! ---
use crate::ascent::theory::metas::meta_10::lib::{
    assert_intent_dual_header, assert_signature_shape, CognitionMode, Intent, Signature,
};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "UPPERCASE")]
#[pyclass(frozen, eq, eq_int)]
pub enum Severity {
    #[default]
    #[pyo3(name = "ERROR")]
    ERROR,
    #[pyo3(name = "WARN")]
    WARN,
    #[pyo3(name = "INFO")]
    INFO,
}

#[pymethods]
impl Severity {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            Severity::ERROR => "ERROR",
            Severity::WARN => "WARN",
            Severity::INFO => "INFO",
        }
    }

    fn __repr__(&self) -> String {
        format!("Severity.{}", self.value())
    }

    fn __str__(&self) -> &'static str {
        self.value()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Issue {
    #[pyo3(get)]
    pub code: String,
    #[pyo3(get)]
    pub message: String,
    #[pyo3(get)]
    pub subject: String,
    #[serde(default)]
    #[pyo3(get)]
    pub severity: Severity,
    #[serde(default)]
    pub details: Option<serde_json::Value>,
}

#[pymethods]
impl Issue {
    #[new]
    #[pyo3(signature = (code, message, subject, severity=Severity::ERROR, details_json=None))]
    fn py_new(
        code: String,
        message: String,
        subject: String,
        severity: Severity,
        details_json: Option<&str>,
    ) -> PyResult<Self> {
        let details = match details_json {
            None | Some("") => None,
            Some(s) => Some(serde_json::from_str(s).map_err(|e| {
                pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}"))
            })?),
        };
        Ok(Self {
            code,
            message,
            subject,
            severity,
            details,
        })
    }

    /// Return `details` as JSON string (or None).
    #[getter]
    fn details_json(&self) -> PyResult<Option<String>> {
        match &self.details {
            None => Ok(None),
            Some(v) => serde_json::to_string(v)
                .map(Some)
                .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON: {e}"))),
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "Issue(code='{}', severity={:?}, subject='{}')",
            self.code, self.severity, self.subject
        )
    }
}

impl Default for Issue {
    fn default() -> Self {
        Self {
            code: "GENERIC".into(),
            message: String::new(),
            subject: String::new(),
            severity: Severity::ERROR,
            details: None,
        }
    }
}

/// ---------- RULE 004: Embodiment governance ----------
/// Policy is injected via `tier_to_mode`.
pub fn validate_rule_004(
    sig: &Signature,
    tier_to_mode: &HashMap<u32, CognitionMode>,
) -> Vec<Issue> {
    let mut issues = Vec::new();

    if let Err(e) = assert_signature_shape(sig) {
        issues.push(Issue {
            code: "SHAPE".into(),
            message: format!("Invalid signature shape: {}", e),
            subject: sig.id.clone(),
            severity: Severity::ERROR,
            details: None,
        });
        return issues;
    }

    match tier_to_mode.get(&sig.tier) {
        None => issues.push(Issue {
            code: "RULE_004".into(),
            message: format!("No embodiment policy configured for tier={}", sig.tier),
            subject: sig.id.clone(),
            severity: Severity::WARN,
            details: None,
        }),
        Some(expected) => {
            let actual = sig.embodiment.mode;
            if &actual != expected {
                issues.push(Issue {
                    code: "RULE_004".into(),
                    message: format!(
                        "Embodiment mismatch for tier={}: expected {:?}, got {:?}",
                        sig.tier, expected, actual
                    ),
                    subject: sig.id.clone(),
                    severity: Severity::ERROR,
                    details: Some(serde_json::json!({
                        "expected": format!("{:?}", expected),
                        "actual": format!("{:?}", actual)
                    })),
                });
            }
        }
    }

    issues
}

/// ---------- RULE 009: Dual-Header Protocol ----------
pub fn validate_rule_009(intent_like: &Intent) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Err(e) = assert_intent_dual_header(intent_like) {
        issues.push(Issue {
            code: "RULE_009".into(),
            message: format!("Dual-Header violation: {}", e),
            subject: "intent".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    issues
}

/// ---------- Composite signature validator ----------
pub fn validate_signature(
    sig: &Signature,
    tier_to_mode: &HashMap<u32, CognitionMode>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_rule_004(sig, tier_to_mode));
    // Add more Meta9 rules as they crystallize
    issues
}

// ---- PyO3 function wrappers (JSON boundary for tier_to_mode) ----

/// Validate RULE 004 from Python. `tier_to_mode_json` is a JSON object like
/// `{"7": "ENACTED", "3": "EMBEDDED"}`.
#[pyfunction]
#[pyo3(name = "validate_rule_004")]
pub fn py_validate_rule_004(sig: &Signature, tier_to_mode_json: &str) -> PyResult<Vec<Issue>> {
    let raw: HashMap<String, String> = serde_json::from_str(tier_to_mode_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid tier_to_mode JSON: {e}"))
    })?;
    let policy = parse_tier_to_mode(&raw)?;
    Ok(validate_rule_004(sig, &policy))
}

/// Validate RULE 009 from Python.
#[pyfunction]
#[pyo3(name = "validate_rule_009")]
pub fn py_validate_rule_009(intent: &Intent) -> Vec<Issue> {
    validate_rule_009(intent)
}

/// Composite signature validator from Python.
#[pyfunction]
#[pyo3(name = "validate_signature")]
pub fn py_validate_signature(sig: &Signature, tier_to_mode_json: &str) -> PyResult<Vec<Issue>> {
    let raw: HashMap<String, String> = serde_json::from_str(tier_to_mode_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid tier_to_mode JSON: {e}"))
    })?;
    let policy = parse_tier_to_mode(&raw)?;
    Ok(validate_signature(sig, &policy))
}

fn parse_tier_to_mode(raw: &HashMap<String, String>) -> PyResult<HashMap<u32, CognitionMode>> {
    let mut policy = HashMap::new();
    {
        let mut __iter = (raw).into_iter();
        loop {
            match __iter.next() {
                Some((k, v)) => {
                    let tier: u32 = k.parse().map_err(|_| {
                        pyo3::exceptions::PyValueError::new_err(format!(
                            "Non-integer tier key: {k}"
                        ))
                    })?;
                    let mode: CognitionMode =
                        serde_json::from_str(&format!("\"{v}\"")).map_err(|_| {
                            pyo3::exceptions::PyValueError::new_err(format!(
                                "Unknown CognitionMode: {v}"
                            ))
                        })?;
                    policy.insert(tier, mode);
                }
                None => break,
            }
        }
    }
    Ok(policy)
}

/// Register all Meta9 pyclass types and pyfunctions on a module.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Severity>()?;
    m.add_class::<Issue>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_rule_004, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_rule_009, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_signature, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::theory::metas::meta_10::lib::{
        CognitionMode, EmbodimentAnchor, Signature, TypeRef,
    };

    #[test]
    fn rule004_mismatch_is_error() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef {
                name: "Monad".into(),
                args: vec![],
            }],
            laws: vec![],
            embodiment: EmbodimentAnchor {
                tier: 7,
                mode: CognitionMode::EMBEDDED,
                substrate: String::new(),
                persistence: String::new(),
                ritual_contract: String::new(),
            },
        };
        let mut policy = HashMap::new();
        policy.insert(7u32, CognitionMode::ENACTED);

        let issues = validate_rule_004(&sig, &policy);
        assert!(issues.iter().any(|i| i.severity == Severity::ERROR));
    }
}
