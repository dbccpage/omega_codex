use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct LocalSection {
    #[pyo3(get)]
    pub scope: String,
    #[pyo3(get)]
    pub content: String,
    #[pyo3(get)]
    pub dependencies: Vec<String>,
}
#[pymethods]
impl LocalSection {
    #[new]
    fn py_new(scope: String, content: String, dependencies: Vec<String>) -> Self {
        Self {
            scope,
            content,
            dependencies,
        }
    }
    fn __repr__(&self) -> String {
        format!(
            "LocalSection(scope='{}', deps={:?})",
            self.scope, self.dependencies
        )
    }
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CoherenceReport {
    #[pyo3(get)]
    pub is_coherent: bool,
    #[pyo3(get)]
    pub conflicts: Vec<String>,
    #[pyo3(get)]
    pub global_section: Option<String>,
}
#[pymethods]
impl CoherenceReport {
    #[new]
    fn py_new(is_coherent: bool, conflicts: Vec<String>, global_section: Option<String>) -> Self {
        Self {
            is_coherent,
            conflicts,
            global_section,
        }
    }
    fn __repr__(&self) -> String {
        format!(
            "CoherenceReport(coherent={}, conflicts={})",
            self.is_coherent,
            self.conflicts.len()
        )
    }
}
pub fn check_gluing(sections: &[LocalSection]) -> CoherenceReport {
    let re_def = Regex::new(r"(?:class|def)\s+([a-zA-Z0-9_]+)").expect("valid regex");
    let (_, conflicts) = sections
        .iter()
        .fold((HashMap::new(), Vec::new()), |acc, section| {
            re_def
                .captures_iter(&section.content)
                .filter_map(|cap| cap.get(1))
                .fold(acc, |(mut dict, mut errs), m| {
                    let symbol = m.as_str().to_string();
                    match dict.get(&symbol) {
                        Some(other_scope) if other_scope != &section.scope => {
                            errs.push(format!(
                                "Symbol '{}' defined in both '{}' and '{}'",
                                symbol, section.scope, other_scope
                            ));
                        }
                        None => {
                            dict.insert(symbol, section.scope.clone());
                        }
                        _ => {}
                    }
                    (dict, errs)
                })
        });
    let is_coherent = conflicts.is_empty();
    let global_section = is_coherent.then(|| "Merged System".to_string());
    CoherenceReport {
        is_coherent,
        conflicts,
        global_section,
    }
}
#[pyfunction]
#[pyo3(name = "check_gluing")]
pub fn py_check_gluing(sections: Vec<LocalSection>) -> CoherenceReport {
    check_gluing(&sections)
}
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<LocalSection>()?;
    m.add_class::<CoherenceReport>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_check_gluing, m)?)?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn coherent_sections() {
        let sections = vec![
            LocalSection {
                scope: "auth".into(),
                content: "class LoginService:\n    pass".into(),
                dependencies: vec![],
            },
            LocalSection {
                scope: "db".into(),
                content: "class UserModel:\n    pass".into(),
                dependencies: vec!["auth".into()],
            },
        ];
        let report = check_gluing(&sections);
        assert!(report.is_coherent);
        assert!(report.conflicts.is_empty());
        assert_eq!(report.global_section, Some("Merged System".to_string()));
    }
    #[test]
    fn conflicting_sections() {
        let sections = vec![
            LocalSection {
                scope: "auth".into(),
                content: "class User:\n    pass".into(),
                dependencies: vec![],
            },
            LocalSection {
                scope: "db".into(),
                content: "class User:\n    pass".into(),
                dependencies: vec![],
            },
        ];
        let report = check_gluing(&sections);
        assert!(!report.is_coherent);
        assert_eq!(report.conflicts.len(), 1);
        assert!(report.conflicts[0].contains("User"));
        assert!(report.global_section.is_none());
    }
    #[test]
    fn empty_sections() {
        let report = check_gluing(&[]);
        assert!(report.is_coherent);
    }
    #[test]
    fn same_scope_no_conflict() {
        let sections = vec![LocalSection {
            scope: "utils".into(),
            content: "def helper:\n    pass\ndef helper:\n    pass".into(),
            dependencies: vec![],
        }];
        let report = check_gluing(&sections);
        assert!(report.is_coherent);
    }
}
