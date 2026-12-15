// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__m5_coherence.rs bytes=7490 sha256=577102c757862666f8e35576531cf528ff0c2814a823e07654f1a5d9a73706f5
//! --- yaml
//! title: m5_coherence
//! file_name: m5_coherence.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/m5_coherence.rs
//! status: Coal
//! invariance_level: Tier 7
//! lambda: L079
//! tower_address: ascent/lambdas/l079/m5_coherence.rs
//! content_hash: 3de6b9dc89249041fb4cebe801d242a7b6e4f89c7bb371994f2cc1052ff3f614
//! version: 1
//! ---
//!
//! LAMBDA M5: Universal Coherence (The Gluing Engine).
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/m5_coherence.py`.
//! Verifies that local sections glue into a coherent global section
//! without contradiction (sheaf gluing axiom).
//!
//! Types: LocalSection, CoherenceReport.
//! Functions: check_gluing.

use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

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

// ---------------------------------------------------------------------------
// Core logic
// ---------------------------------------------------------------------------

/// Check that local sections glue into a coherent global section.
///
/// Interface consistency: search for `class X` or `def X` definitions;
/// flag when the same symbol is defined in multiple scopes.
pub fn check_gluing(sections: &[LocalSection]) -> CoherenceReport {
    let mut conflicts = Vec::new();
    let mut symbol_definitions: HashMap<String, String> = HashMap::new();

    let re_def = Regex::new(r"(?:class|def)\s+([a-zA-Z0-9_]+)").expect("valid regex");

    {
        let mut __iter = (sections).into_iter();
        loop {
            match __iter.next() {
                Some(section) => {
                    let mut __iter = (re_def.captures_iter(&section.content)).into_iter();
                    loop {
                        match __iter.next() {
                            Some(cap) => {
                                if let Some(m) = cap.get(1) {
                                    let symbol = m.as_str().to_string();
                                    if let Some(other_scope) = symbol_definitions.get(&symbol) {
                                        if other_scope != &section.scope {
                                            conflicts.push(format!(
                                                "Symbol '{}' defined in both '{}' and '{}'",
                                                symbol, section.scope, other_scope
                                            ));
                                        }
                                    } else {
                                        symbol_definitions.insert(symbol, section.scope.clone());
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let is_coherent = conflicts.is_empty();
    let global_section = if is_coherent {
        Some("Merged System".to_string())
    } else {
        None
    };

    CoherenceReport {
        is_coherent,
        conflicts,
        global_section,
    }
}

// ---------------------------------------------------------------------------
// PyO3 function wrapper
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "check_gluing")]
pub fn py_check_gluing(sections: Vec<LocalSection>) -> CoherenceReport {
    check_gluing(&sections)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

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
        // Same scope redefining same symbol is okay (updates)
        assert!(report.is_coherent);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__m5_coherence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__m5_coherence.rs bytes=5769 sha256=d368c94fc8c12e55db4c7c917f1c12995b47db9ab728b8bbe377d58e7f2a5c3c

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
    let mut conflicts = Vec::new();
    let mut symbol_definitions: HashMap<String, String> = HashMap::new();

    let re_def = Regex::new(r"(?:class|def)\s+([a-zA-Z0-9_]+)").expect("valid regex");

    {
        let mut __iter = (sections).into_iter();
        loop {
            match __iter.next() {
                Some(section) => {
                    let mut __iter = (re_def.captures_iter(&section.content)).into_iter();
                    loop {
                        match __iter.next() {
                            Some(cap) => {
                                if let Some(m) = cap.get(1) {
                                    let symbol = m.as_str().to_string();
                                    if let Some(other_scope) = symbol_definitions.get(&symbol) {
                                        if other_scope != &section.scope {
                                            conflicts.push(format!(
                                                "Symbol '{}' defined in both '{}' and '{}'",
                                                symbol, section.scope, other_scope
                                            ));
                                        }
                                    } else {
                                        symbol_definitions.insert(symbol, section.scope.clone());
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let is_coherent = conflicts.is_empty();
    let global_section = if is_coherent {
        Some("Merged System".to_string())
    } else {
        None
    };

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__m5_coherence.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__python__m5_coherence.rs bytes=5125 sha256=0c3fa74c7a4f8c104ae3ad3be4e56e254123055ec811c5adf7f6bb90a4a46528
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__python__m5_coherence.rs
