//! --- yaml
//! title: fermion_engine
//! file_name: fermion_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/fermion_engine.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Fermion Engine: Wick's Theorem and Fermionic Magic Gap (ANA000000003)
//
// Distinguishes "Classical" fermions (free / Gaussian) from "Quantum" fermions
// (interacting / magic). Free fermions satisfy Wick's theorem; deviation
// quantifies Fermionic Non-Gaussianity (Sign Problem strength).
//
// Wick: ⟨φ₁φ₂φ₃φ₄⟩ = ⟨φ₁φ₂⟩⟨φ₃φ₄⟩ − ⟨φ₁φ₃⟩⟨φ₂φ₄⟩ + ⟨φ₁φ₄⟩⟨φ₂φ₃⟩ for Gaussian.

use pyo3::prelude::*;
use std::collections::BTreeMap;

const WICK_TOLERANCE: f64 = 1e-9;

/// Two-point correlator type: (i, j) with i < j → value
pub type TwoPointMap = BTreeMap<(usize, usize), f64>;

/// Wick expansion for 4-point correlator (Gaussian limit).
/// Returns ⟨12⟩⟨34⟩ − ⟨13⟩⟨24⟩ + ⟨14⟩⟨23⟩.
#[inline]
fn wick_four_point(two_point: &TwoPointMap, a: usize, b: usize, c: usize, d: usize) -> f64 {
    let key = |i: usize, j: usize| if i < j { (i, j) } else { (j, i) };
    let get = |i: usize, j: usize| *two_point.get(&key(i, j)).unwrap_or(&0.0);

    get(a, b) * get(c, d) - get(a, c) * get(b, d) + get(a, d) * get(b, c)
}

fn triples_to_two_point(triples: &[(i32, i32, f64)]) -> TwoPointMap {
    let mut m = TwoPointMap::new();
    for &(a, b, v) in triples {
        let (i, j) = (a as usize, b as usize);
        let key = if i <= j { (i, j) } else { (j, i) };
        m.insert(key, v);
    }
    m
}

/// Check Wick's theorem: ⟨φ₁φ₂φ₃φ₄⟩ ≈ Wick expansion.
/// two_point_triples: list of (i, j, value) for ⟨φ_i φ_j⟩. Returns (is_gaussian, deviation).
#[pyfunction]
#[pyo3(signature = (four_point_value, two_point_triples, i, j, k, l, tolerance=None))]
pub fn wick_check(
    four_point_value: f64,
    two_point_triples: Vec<(i32, i32, f64)>,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    tolerance: Option<f64>,
) -> (bool, f64) {
    let two_point = triples_to_two_point(&two_point_triples);
    let tol = tolerance.unwrap_or(WICK_TOLERANCE);
    let wick = wick_four_point(&two_point, i, j, k, l);
    let deviation = (four_point_value - wick).abs();
    (deviation <= tol, deviation)
}

/// Fermionic Magic Gap: non-Gaussianity strength when Wick fails.
#[pyfunction]
pub fn fermionic_magic_gap(
    four_point_value: f64,
    two_point_triples: Vec<(i32, i32, f64)>,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
) -> f64 {
    let two_point = triples_to_two_point(&two_point_triples);
    let wick = wick_four_point(&two_point, i, j, k, l);
    (four_point_value - wick).abs()
}

/// Result of the Fermionic Magic detector.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FermionMagicResult {
    /// True if Wick's theorem holds (Gaussian / free fermions, no sign problem).
    pub is_gaussian: bool,
    /// Fermionic Magic Gap (non-Gaussianity). 0 = free; > 0 = interacting/magic.
    pub magic_gap: f64,
    /// Wick expansion value for the 4-point correlator.
    pub wick_value: f64,
    /// Actual 4-point value (input).
    pub four_point_value: f64,
}

#[pymethods]
impl FermionMagicResult {
    #[new]
    fn new(is_gaussian: bool, magic_gap: f64, wick_value: f64, four_point_value: f64) -> Self {
        FermionMagicResult {
            is_gaussian,
            magic_gap,
            wick_value,
            four_point_value,
        }
    }
}

/// Fermion engine: Wick checker + Magic Gap in one call.
#[pyfunction]
#[pyo3(signature = (four_point_value, two_point_triples, i, j, k, l, tolerance=None))]
pub fn fermion_magic_detect(
    four_point_value: f64,
    two_point_triples: Vec<(i32, i32, f64)>,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    tolerance: Option<f64>,
) -> FermionMagicResult {
    let two_point = triples_to_two_point(&two_point_triples);
    let tol = tolerance.unwrap_or(WICK_TOLERANCE);
    let wick = wick_four_point(&two_point, i, j, k, l);
    let magic_gap = (four_point_value - wick).abs();
    let is_gaussian = magic_gap <= tol;
    FermionMagicResult::new(is_gaussian, magic_gap, wick, four_point_value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_wick_gaussian() {
        let triples = vec![
            (0, 1, 0.5),
            (0, 2, 0.3),
            (0, 3, 0.2),
            (1, 2, 0.4),
            (1, 3, 0.1),
            (2, 3, 0.6),
        ];
        let two = triples_to_two_point(&triples);
        let wick = wick_four_point(&two, 0, 1, 2, 3);
        let four = wick; // Gaussian: exact match
        let (is_g, dev) = wick_check(four, triples, 0, 1, 2, 3, Some(1e-10));
        assert!(is_g);
        assert!(dev < 1e-10);
    }

    #[test]
    fn test_wick_non_gaussian() {
        let triples = vec![
            (0, 1, 0.5),
            (0, 2, 0.3),
            (0, 3, 0.2),
            (1, 2, 0.4),
            (1, 3, 0.1),
            (2, 3, 0.6),
        ];
        let two = triples_to_two_point(&triples);
        let wick = wick_four_point(&two, 0, 1, 2, 3);
        let four = wick + 1.0; // Non-Gaussian
        let (is_g, dev) = wick_check(four, triples, 0, 1, 2, 3, Some(1e-10));
        assert!(!is_g);
        assert!((dev - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_fermionic_magic_gap() {
        let triples = vec![
            (0, 1, 0.5),
            (0, 2, 0.3),
            (0, 3, 0.2),
            (1, 2, 0.4),
            (1, 3, 0.1),
            (2, 3, 0.6),
        ];
        let gap = fermionic_magic_gap(1.0, triples, 0, 1, 2, 3);
        assert!(gap > 0.0);
    }
}
