
use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Invariant {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub description: String,
    #[pyo3(get)]
    pub strength: f64,
}

#[pymethods]
impl Invariant {
    #[new]
    #[pyo3(signature = (name, description, strength=1.0))]
    fn py_new(name: String, description: String, strength: f64) -> Self {
        Self {
            name,
            description,
            strength,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "Invariant(name='{}', strength={:.1})",
            self.name, self.strength
        )
    }
}

pub fn extract_invariants(text: &str) -> Vec<Invariant> {
    let mut results = Vec::new();

    let re_must = Regex::new(r"(?i)must (?:be|have|not|conserve|preserve|handle) ([^.,\n]+)")
        .expect("valid regex");
    for cap in re_must.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Constraint: {matched}"),
                    description: format!("The system must {matched}"),
                    strength: 1.0,
                });
            }
        }
    }

    let re_inv = Regex::new(r"(?i)\binvariant\b:?\s*([^.,\n]+)").expect("valid regex");
    for cap in re_inv.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Explicit: {matched}"),
                    description: matched.to_string(),
                    strength: 1.0,
                });
            }
        }
    }

    let re_fixed =
        Regex::new(r"(?i)fixed(?:\s+point)?(?:\s*:\s*)?([^.,\n]+)").expect("valid regex");
    for cap in re_fixed.captures_iter(text) {
        if let Some(m) = cap.get(1) {
            let matched = m.as_str().trim();
            if !matched.is_empty() {
                results.push(Invariant {
                    name: format!("Fixed Point: {matched}"),
                    description: format!("{matched} remains fixed under transformation."),
                    strength: 1.0,
                });
            }
        }
    }

    results
}

#[pyfunction]
#[pyo3(name = "extract_invariants")]
pub fn py_extract_invariants(text: &str) -> Vec<Invariant> {
    extract_invariants(text)
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Invariant>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_extract_invariants, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_must_constraints() {
        let text = "The system must preserve ordering. It must handle errors gracefully.";
        let invs = extract_invariants(text);
        assert_eq!(invs.len(), 2);
        assert!(invs[0].name.contains("Constraint:"));
        assert!(invs[0].name.contains("ordering"));
        assert!(invs[1].name.contains("errors gracefully"));
    }

    #[test]
    fn extracts_invariant_keyword() {
        let text = "Invariant: monotonicity of the sequence";
        let invs = extract_invariants(text);
        assert!(invs.iter().any(|i| i.name.contains("Explicit:")));
    }

    #[test]
    fn extracts_fixed_point() {
        let text = "Fixed Point: the identity element";
        let invs = extract_invariants(text);
        assert!(invs.iter().any(|i| i.name.contains("Fixed Point:")));
    }

    #[test]
    fn empty_text_returns_empty() {
        assert!(extract_invariants("").is_empty());
    }

    #[test]
    fn no_matches_returns_empty() {
        assert!(extract_invariants("This is ordinary text with no patterns.").is_empty());
    }
}
