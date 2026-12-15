//! --- yaml
//! title: k1_invariant
//! file_name: k1_invariant.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/k1_invariant.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use regex::Regex;

/// A single property that must be conserved under transformation.
#[pyclass]
#[derive(Clone, Debug)]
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
    fn new(name: String, description: String, strength: f64) -> Self {
        Invariant {
            name,
            description,
            strength,
        }
    }
    
    fn __repr__(&self) -> String {
        format!("Invariant(name='{}', description='{}', strength={})", self.name, self.description, self.strength)
    }
}

/// Standard implementation of Invariant Extractor.
/// Uses heuristic analysis to find laws.
#[pyclass]
pub struct NoetherEngine {
    must_regex: Regex,
    inv_regex: Regex,
    fixed_regex: Regex,
}

#[pymethods]
impl NoetherEngine {
    #[new]
    fn new() -> PyResult<Self> {
        // Heuristic 1: Explicit "Must" constraints
        let must_regex = Regex::new(r"(?i)must (?:be|have|not|conserve|preserve|handle) ([^.,\n]+)")
            .map_err(|e| PyErr::new::<pyo3::exceptions::PyValueError, _>(e.to_string()))?;
            
        // Heuristic 2: "Invariant" keyword
        let inv_regex = Regex::new(r"(?i)\binvariant\b:?\s*([^.,\n]+)")
            .map_err(|e| PyErr::new::<pyo3::exceptions::PyValueError, _>(e.to_string()))?;
            
        // Heuristic 3: "Fixed" keyword
        let fixed_regex = Regex::new(r"(?i)fixed(?:\s+point)?(?:\s*:\s*)?([^.,\n]+)")
            .map_err(|e| PyErr::new::<pyo3::exceptions::PyValueError, _>(e.to_string()))?;
            
        Ok(NoetherEngine {
            must_regex,
            inv_regex,
            fixed_regex,
        })
    }
    
    fn extract(&self, text: &str) -> Vec<Invariant> {
        let mut invariants = Vec::new();
        
        // Heuristic 1
        for cap in self.must_regex.captures_iter(text) {
            if let Some(match_str) = cap.get(1) {
                let s = match_str.as_str().trim();
                invariants.push(Invariant {
                    name: format!("Constraint: {}", s),
                    description: format!("The system must {}", s),
                    strength: 1.0,
                });
            }
        }
        
        // Heuristic 2
        for cap in self.inv_regex.captures_iter(text) {
            if let Some(match_str) = cap.get(1) {
                let s = match_str.as_str().trim();
                invariants.push(Invariant {
                    name: format!("Explicit: {}", s),
                    description: s.to_string(),
                    strength: 1.0,
                });
            }
        }
        
        // Heuristic 3
        for cap in self.fixed_regex.captures_iter(text) {
            if let Some(match_str) = cap.get(1) {
                let s = match_str.as_str().trim();
                if !s.is_empty() {
                    invariants.push(Invariant {
                        name: format!("Fixed Point: {}", s),
                        description: format!("{} remains fixed under transformation.", s),
                        strength: 1.0,
                    });
                }
            }
        }
        
        invariants
    }
}

/// Helper function to extract invariants directly without creating an engine instance manually if desired.
#[pyfunction]
pub fn extract_invariants(text: &str) -> PyResult<Vec<Invariant>> {
    let engine = NoetherEngine::new()?;
    Ok(engine.extract(text))
}
