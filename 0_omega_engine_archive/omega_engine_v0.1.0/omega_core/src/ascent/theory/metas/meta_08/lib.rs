//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-8 Cognitive: Abstraction minimality, transfer coherence, cognitive closure.
//!
//! PyO3 bridge fоr `anomalon_kernel/domain/rules/meta8_cognitive.py`.
//! Types: TransferType, AbstractionDesign, TransferSpec, CognitiveRoute.
//! Validators: RULE_M8_001 (minimality), RULE_M8_002 (transfer coherence),
//!             RULE_M8_003 (cognitive closure).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[pyclass(frozen, eq, eq_int)]
pub enum TransferType {
    #[pyo3(name = "NEAR")]
    Near,
    #[pyo3(name = "FAR")]
    Far,
    #[pyo3(name = "ANALOGICAL")]
    Analogical,
}

#[pymethods]
impl TransferType {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            TransferType::Near => "near",
            TransferType::Far => "far",
            TransferType::Analogical => "analogical",
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TransferType.{}",
            match self {
                TransferType::Near => "NEAR",
                TransferType::Far => "FAR",
                TransferType::Analogical => "ANALOGICAL",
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
pub struct AbstractionDesign {
    #[pyo3(get)]
    pub generator_count: u32,
    #[pyo3(get)]
    pub is_minimal: bool,
    #[pyo3(get)]
    pub closure_properties: Vec<String>,
}

#[pymethods]
impl AbstractionDesign {
    #[new]
    #[pyo3(signature = (generator_count, is_minimal, closure_properties=vec![]))]
    fn py_new(generator_count: u32, is_minimal: bool, closure_properties: Vec<String>) -> Self {
        Self {
            generator_count,
            is_minimal,
            closure_properties,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "AbstractionDesign(generator_count={}, is_minimal={}, closure_properties={:?})",
            self.generator_count, self.is_minimal, self.closure_properties
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct TransferSpec {
    #[pyo3(get)]
    pub source_domain: String,
    #[pyo3(get)]
    pub target_domain: String,
    #[pyo3(get)]
    pub transfer_type: TransferType,
}

#[pymethods]
impl TransferSpec {
    #[new]
    fn py_new(source_domain: String, target_domain: String, transfer_type: TransferType) -> Self {
        Self {
            source_domain,
            target_domain,
            transfer_type,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TransferSpec(source='{}', target='{}', type={:?})",
            self.source_domain, self.target_domain, self.transfer_type
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CognitiveRoute {
    #[pyo3(get)]
    pub kernel_path: Vec<String>,
    #[pyo3(get)]
    pub abstraction_level: u32,
    #[pyo3(get)]
    pub rationale: String,
}

#[pymethods]
impl CognitiveRoute {
    #[new]
    fn py_new(kernel_path: Vec<String>, abstraction_level: u32, rationale: String) -> Self {
        Self {
            kernel_path,
            abstraction_level,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CognitiveRoute(path={:?}, level={}, rationale='{}')",
            self.kernel_path, self.abstraction_level, self.rationale
        )
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M8_001: Generators must be minimal (no redundant concepts).
pub fn validate_abstraction_minimality(design: &AbstractionDesign) -> Vec<Issue> {
    let mut issues = Vec::new();
    if design.generator_count > 0 && !design.is_minimal {
        issues.push(Issue {
            code: "RULE_M8_001".into(),
            message: format!(
                "Abstraction design has {} generators but is_minimal=False; possible redundancy",
                design.generator_count
            ),
            subject: "abstraction_design".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "generator_count": design.generator_count,
            })),
        });
    }
    issues
}

/// RULE_M8_002: Source and target domains must share structural mappings.
pub fn validate_transfer_coherence(spec: &TransferSpec) -> Vec<Issue> {
    let mut issues = Vec::new();
    if spec.source_domain.trim().is_empty() {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "TransferSpec source_domain must be non-empty".into(),
            subject: "transfer_spec".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    if spec.target_domain.trim().is_empty() {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "TransferSpec target_domain must be non-empty".into(),
            subject: "transfer_spec".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    if spec.source_domain == spec.target_domain && spec.transfer_type != TransferType::Near {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "Same source and target domain should use transfer_type NEAR".into(),
            subject: "transfer_spec".into(),
            severity: Severity::WARN,
            details: None,
        });
    }
    issues
}

/// RULE_M8_003: Abstraction operations must stay within their closure.
pub fn validate_cognitive_closure(design: &AbstractionDesign) -> Vec<Issue> {
    let mut issues = Vec::new();
    if design.generator_count > 0 && design.closure_properties.is_empty() {
        issues.push(Issue {
            code: "RULE_M8_003".into(),
            message: "Abstraction design has generators but no closure_properties defined".into(),
            subject: "abstraction_design".into(),
            severity: Severity::WARN,
            details: None,
        });
    }
    issues
}

/// Run all Meta8 rules fоr provided design and/or transfer spec.
pub fn validate_meta8(
    design: Option<&AbstractionDesign>,
    transfer_spec: Option<&TransferSpec>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Some(d) = design {
        issues.extend(validate_abstraction_minimality(d));
        issues.extend(validate_cognitive_closure(d));
    }
    if let Some(s) = transfer_spec {
        issues.extend(validate_transfer_coherence(s));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_abstraction_minimality")]
pub fn py_validate_abstraction_minimality(design: &AbstractionDesign) -> Vec<Issue> {
    validate_abstraction_minimality(design)
}

#[pyfunction]
#[pyo3(name = "validate_transfer_coherence")]
pub fn py_validate_transfer_coherence(spec: &TransferSpec) -> Vec<Issue> {
    validate_transfer_coherence(spec)
}

#[pyfunction]
#[pyo3(name = "validate_cognitive_closure")]
pub fn py_validate_cognitive_closure(design: &AbstractionDesign) -> Vec<Issue> {
    validate_cognitive_closure(design)
}

#[pyfunction]
#[pyo3(name = "validate_meta8")]
pub fn py_validate_meta8(
    design: Option<&AbstractionDesign>,
    transfer_spec: Option<&TransferSpec>,
) -> Vec<Issue> {
    validate_meta8(design, transfer_spec)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<TransferType>()?;
    m.add_class::<AbstractionDesign>()?;
    m.add_class::<TransferSpec>()?;
    m.add_class::<CognitiveRoute>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        py_validate_abstraction_minimality,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_transfer_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_cognitive_closure, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta8, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m8_001_flags_non_minimal() {
        let design = AbstractionDesign {
            generator_count: 5,
            is_minimal: false,
            closure_properties: vec!["idempotent".into()],
        };
        let issues = validate_abstraction_minimality(&design);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M8_001");
        assert_eq!(issues[0].severity, Severity::WARN);
    }

    #[test]
    fn m8_001_clean_for_minimal() {
        let design = AbstractionDesign {
            generator_count: 3,
            is_minimal: true,
            closure_properties: vec!["associative".into()],
        };
        assert!(validate_abstraction_minimality(&design).is_empty());
    }

    #[test]
    fn m8_002_empty_source() {
        let spec = TransferSpec {
            source_domain: "".into(),
            target_domain: "math".into(),
            transfer_type: TransferType::Near,
        };
        let issues = validate_transfer_coherence(&spec);
        assert!(issues.iter().any(|i| i.message.contains("source_domain")));
    }

    #[test]
    fn m8_002_same_domain_wrong_type() {
        let spec = TransferSpec {
            source_domain: "physics".into(),
            target_domain: "physics".into(),
            transfer_type: TransferType::Far,
        };
        let issues = validate_transfer_coherence(&spec);
        assert!(issues.iter().any(|i| i.message.contains("NEAR")));
    }

    #[test]
    fn m8_003_missing_closure() {
        let design = AbstractionDesign {
            generator_count: 2,
            is_minimal: true,
            closure_properties: vec![],
        };
        let issues = validate_cognitive_closure(&design);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M8_003");
    }
}
