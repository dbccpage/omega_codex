// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l334__invariant.rs bytes=6669 sha256=580e79f4fbea90330ce8f3a958c146c47471728a9f44510f5ebf1ec0f2d5417f
//! # L334 — Loom Invariant (Global Section Existence / H¹ Checker)
//!
//! The Loom Invariant checks whether local compositions glue into a
//! globally coherent cloth. This is the H¹ obstruction checker specific
//! to The Loom's composition sheaf.
//!
//! ## Sheaf-theoretic formulation
//! Given a cover {Uᵢ} of the composition space and local sections
//! sᵢ ∈ F(Uᵢ), the gluing condition requires:
//! ```text
//! sᵢ|_{Uᵢ∩Uⱼ} = sⱼ|_{Uᵢ∩Uⱼ} for all i,j
//! ```
//!
//! If this fails, there is an H¹ obstruction — a cohomological tear.
//! The Loom Invariant detects these tears and reports them.
//!
//! ## ℓ¹ obstruction norm
//! ```text
//! ‖δ‖₁ = Σ_{i<j} |sᵢ|_{Uᵢ∩Uⱼ} - sⱼ|_{Uᵢ∩Uⱼ}|
//! ```
//! If ‖δ‖₁ = 0, the local sections glue globally.
//!
//! ## Tower bridges
//! ```text
//! down → L089 (Sheaf Theory), L329 (Shuttle), L330 (Tension)
//! up   → L335 (Cloth)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

/// A local section: a composition defined on a subset of the composition space.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalSection {
    /// The lambdas involved in this local composition.
    pub lambdas: Vec<LambdaId>,
    /// The section values (abstract numerical representation).
    pub values: Vec<f64>,
    /// The open set index this section lives on.
    pub region: usize,
}

/// An overlap between two regions and the measured discrepancy.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OverlapData {
    pub region_i: usize,
    pub region_j: usize,
    /// ℓ¹ discrepancy on the overlap: |sᵢ - sⱼ|.
    pub discrepancy: f64,
}

/// The verdict of the Loom Invariant checker.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LoomVerdict {
    /// Global section exists. ‖δ‖₁ = 0.
    Valid { l1_norm: f64 },
    /// H¹ tear detected. Global section cannot exist.
    H1Tear {
        l1_norm: f64,
        tears: Vec<OverlapData>,
    },
}

/// The Loom Invariant: I: Γ(Comp, U) → {VALID, H¹_TEAR}.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoomInvariant {
    /// Tolerance for numerical zero in overlap discrepancy.
    pub tolerance: f64,
}

impl LoomInvariant {
    pub fn new(tolerance: f64) -> Self {
        Self { tolerance }
    }

    /// Compute the overlap discrepancy between two local sections.
    ///
    /// Uses ℓ¹ norm of the difference of shared values.
    pub fn overlap_discrepancy(&self, s_i: &LocalSection, s_j: &LocalSection) -> f64 {
        // Find shared lambdas (the intersection Uᵢ ∩ Uⱼ)
        let mut discrepancy = 0.0;
        for (idx_i, lambda_i) in s_i.lambdas.iter().enumerate() {
            for (idx_j, lambda_j) in s_j.lambdas.iter().enumerate() {
                if lambda_i == lambda_j {
                    // Same lambda appears in both sections — check values match
                    if idx_i < s_i.values.len() && idx_j < s_j.values.len() {
                        discrepancy += (s_i.values[idx_i] - s_j.values[idx_j]).abs();
                    }
                }
            }
        }
        discrepancy
    }

    /// Check the gluing condition across all pairs of local sections.
    ///
    /// Returns VALID if all overlaps are below tolerance, H1_TEAR otherwise.
    pub fn check(&self, sections: &[LocalSection]) -> LoomVerdict {
        let mut total_norm = 0.0;
        let mut tears = Vec::new();

        for i in 0..sections.len() {
            for j in (i + 1)..sections.len() {
                let disc = self.overlap_discrepancy(&sections[i], &sections[j]);
                total_norm += disc;

                if disc > self.tolerance {
                    tears.push(OverlapData {
                        region_i: sections[i].region,
                        region_j: sections[j].region,
                        discrepancy: disc,
                    });
                }
            }
        }

        if tears.is_empty() {
            LoomVerdict::Valid {
                l1_norm: total_norm,
            }
        } else {
            LoomVerdict::H1Tear {
                l1_norm: total_norm,
                tears,
            }
        }
    }
}

impl Default for LoomInvariant {
    fn default() -> Self {
        Self::new(1e-10)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_gluing() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(5)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(5), LambdaId(10)],
            values: vec![2.0, 3.0], // s2's value for L5 = 2.0 = s1's value for L5
            region: 1,
        };

        match checker.check(&[s1, s2]) {
            LoomVerdict::Valid { l1_norm } => assert!(l1_norm < 1e-9),
            LoomVerdict::H1Tear { .. } => panic!("Expected valid gluing"),
        }
    }

    #[test]
    fn test_h1_tear() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(5)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(5), LambdaId(10)],
            values: vec![999.0, 3.0], // s2's value for L5 ≠ s1's value for L5
            region: 1,
        };

        match checker.check(&[s1, s2]) {
            LoomVerdict::H1Tear { tears, .. } => {
                assert_eq!(tears.len(), 1);
                assert!(tears[0].discrepancy > 0.0);
            }
            LoomVerdict::Valid { .. } => panic!("Expected H¹ tear"),
        }
    }

    #[test]
    fn test_no_overlap() {
        let checker = LoomInvariant::default();
        let s1 = LocalSection {
            lambdas: vec![LambdaId(1), LambdaId(2)],
            values: vec![1.0, 2.0],
            region: 0,
        };
        let s2 = LocalSection {
            lambdas: vec![LambdaId(3), LambdaId(4)],
            values: vec![3.0, 4.0],
            region: 1,
        };

        // No shared lambdas → trivially valid
        match checker.check(&[s1, s2]) {
            LoomVerdict::Valid { .. } => {}
            LoomVerdict::H1Tear { .. } => panic!("Expected valid (no overlap)"),
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l334__invariant.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__invariant.rs bytes=6456 sha256=cc5d0f1034b9c549564c878fd4fd7b1aa3afff0fdf6c35a61000b117eb8914a1
//! --- yaml
//! title: k1_invariant
//! file_name: k1_invariant.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/k1_invariant.rs
//! status: Coal
//! invariance_level: Tier 5
//! lambda: L029
//! tower_address: ascent/lambdas/l029/k1_invariant.rs
//! content_hash: f58b4a62ff515ec0f161b4491e8a78291b340fac25c835b7a2a066944d8bf7d4
//! version: 1
//! ---
//!
//! KERNEL-1: Invariant Extraction (The Noether Engine).
//!
//! # ⚠ MISPLACED MODULE — This is Meta-04 (Problem Formalizer), NOT a Lambda.
//! # ======================================================================
//! # This module takes raw text (&str) and extracts invariants via regex.
//! # Meta Test: Its input is descriptions of systems/lambdas. It OBSERVES
//! # and CLASSIFIES code/problem descriptions to extract "what must not change".
//! # TARGET META: Meta-04 (Problem Formalizer / Hilbert) — "8-dim field
//! # encoding + difficulty estimation". Invariant extraction IS formalization.
//! # Flagged by audit 2026-03-16.
//! # ======================================================================
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/k1_invariant.py`.
//! Extracts "What Must Not Change" from text via regex heuristics.
//!
//! Types: Invariant, InvariantSet.
//! Functions: extract_invariants.

use pyo3::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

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

// ---------------------------------------------------------------------------
// Core logic
// ---------------------------------------------------------------------------

/// Extract invariants from text using regex heuristics.
///
/// Heuristic 1: "must be/have/not/conserve/preserve/handle X"
/// Heuristic 2: "invariant: X"
/// Heuristic 3: "fixed point: X" or "fixed X"
pub fn extract_invariants(text: &str) -> Vec<Invariant> {
    let mut results = Vec::new();

    // Heuristic 1: Explicit "Must" constraints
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

    // Heuristic 2: "Invariant" keyword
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

    // Heuristic 3: "Fixed" keyword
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

// ---------------------------------------------------------------------------
// PyO3 function wrapper
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "extract_invariants")]
pub fn py_extract_invariants(text: &str) -> Vec<Invariant> {
    extract_invariants(text)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__invariant.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__invariant.rs bytes=4048 sha256=4b200a34e79c491a637e8d10b4183a08276bf9c1802f2b2ac5395e6aa2bd6305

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__invariant.rs
