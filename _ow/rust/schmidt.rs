// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_2__schmidt.rs bytes=3470 sha256=7fec5f86b966888b023ea0e1737258f67c710a5142af8cb234a82a08a8430207
//! # L013_2 — Schmidt Decomposition
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Bipartite Entanglement
//! substrate: Rust
//!
//! Extracted from L013. Bipartite decomposition of complex nalgebra vectors via SVD.
//!
//! Tower bridges:
//!   down → l013 (linear algebra / SVD)
//!   up   → l044 (tensor networks / entanglement entropy)

use nalgebra::{DMatrix, DVector};
use num_complex::Complex;

/// Schmidt decomposition for bipartite pure states |ψ⟩ ∈ H_A ⊗ H_B.
///
/// Any pure state in a composite system decomposes as:
///   |ψ⟩ = Σᵢ sᵢ |αᵢ⟩ ⊗ |βᵢ⟩
///
/// The Schmidt rank (number of nonzero sᵢ) measures entanglement:
///   rank = 1  → product state (unentangled)
///   rank > 1  → entangled
pub fn schmidt_decomposition(
    state: &DVector<Complex<f64>>,
    dim_a: usize,
    dim_b: usize,
) -> (Vec<f64>, DMatrix<Complex<f64>>, DMatrix<Complex<f64>>) {
    assert_eq!(state.len(), dim_a * dim_b);
    let mut psi_mat = DMatrix::zeros(dim_a, dim_b);
    for i in 0..dim_a {
        for j in 0..dim_b {
            psi_mat[(i, j)] = state[i * dim_b + j];
        }
    }
    let svd = nalgebra::linalg::SVD::new(psi_mat, true, true);
    let s = svd.singular_values.as_slice().to_vec();
    let u = svd.u.unwrap_or_else(|| DMatrix::zeros(0, 0));
    let v_t = svd.v_t.unwrap_or_else(|| DMatrix::zeros(0, 0));
    (s, u, v_t)
}

/// Schmidt rank: count of nonzero Schmidt coefficients above threshold.
pub fn schmidt_rank(
    state: &DVector<Complex<f64>>,
    dim_a: usize,
    dim_b: usize,
    threshold: f64,
) -> usize {
    let (coeffs, _, _) = schmidt_decomposition(state, dim_a, dim_b);
    coeffs.iter().filter(|&&s| s > threshold).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_product_state_rank_one() {
        // |00⟩ = |0⟩⊗|0⟩ is a product state → Schmidt rank = 1
        let state = DVector::from_vec(vec![c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(0.0, 0.0)]);
        let rank = schmidt_rank(&state, 2, 2, 1e-10);
        assert_eq!(rank, 1);
    }

    #[test]
    fn test_bell_state_rank_two() {
        // Bell state |Φ+⟩ = (|00⟩ + |11⟩)/√2 → Schmidt rank = 2
        let s = 1.0 / 2.0_f64.sqrt();
        let state = DVector::from_vec(vec![c(s, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(s, 0.0)]);
        let rank = schmidt_rank(&state, 2, 2, 1e-10);
        assert_eq!(rank, 2);
    }

    #[test]
    fn test_schmidt_coefficients_sum_to_one() {
        // For a normalized state, Σ sᵢ² = 1
        let s = 1.0 / 2.0_f64.sqrt();
        let state = DVector::from_vec(vec![c(s, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(s, 0.0)]);
        let (coeffs, _, _) = schmidt_decomposition(&state, 2, 2);
        let sum_sq: f64 = coeffs.iter().map(|s| s * s).sum();
        assert!((sum_sq - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_product_state_single_coefficient() {
        // Product state should have exactly one nonzero Schmidt coefficient = 1
        let state = DVector::from_vec(vec![c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(0.0, 0.0)]);
        let (coeffs, _, _) = schmidt_decomposition(&state, 2, 2);
        assert!((coeffs[0] - 1.0).abs() < 1e-10);
        for s in &coeffs[1..] {
            assert!(s.abs() < 1e-10);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_2__schmidt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__schmidt.rs bytes=2393 sha256=01a0ab800e77b4e359a62f4a91a3f695ac9f08f560bdd4fef32e45d9d4a90aba

use nalgebra::{DMatrix, DVector};
use num_complex::Complex;

pub fn schmidt_decomposition(
    state: &DVector<Complex<f64>>,
    dim_a: usize,
    dim_b: usize,
) -> (Vec<f64>, DMatrix<Complex<f64>>, DMatrix<Complex<f64>>) {
    assert_eq!(state.len(), dim_a * dim_b);
    let mut psi_mat = DMatrix::zeros(dim_a, dim_b);
    for i in 0..dim_a {
        for j in 0..dim_b {
            psi_mat[(i, j)] = state[i * dim_b + j];
        }
    }
    let svd = nalgebra::linalg::SVD::new(psi_mat, true, true);
    let s = svd.singular_values.as_slice().to_vec();
    let u = svd.u.unwrap_or_else(|| DMatrix::zeros(0, 0));
    let v_t = svd.v_t.unwrap_or_else(|| DMatrix::zeros(0, 0));
    (s, u, v_t)
}

pub fn schmidt_rank(
    state: &DVector<Complex<f64>>,
    dim_a: usize,
    dim_b: usize,
    threshold: f64,
) -> usize {
    let (coeffs, _, _) = schmidt_decomposition(state, dim_a, dim_b);
    coeffs.iter().filter(|&&s| s > threshold).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_product_state_rank_one() {
        let state = DVector::from_vec(vec![c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(0.0, 0.0)]);
        let rank = schmidt_rank(&state, 2, 2, 1e-10);
        assert_eq!(rank, 1);
    }

    #[test]
    fn test_bell_state_rank_two() {
        let s = 1.0 / 2.0_f64.sqrt();
        let state = DVector::from_vec(vec![c(s, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(s, 0.0)]);
        let rank = schmidt_rank(&state, 2, 2, 1e-10);
        assert_eq!(rank, 2);
    }

    #[test]
    fn test_schmidt_coefficients_sum_to_one() {
        let s = 1.0 / 2.0_f64.sqrt();
        let state = DVector::from_vec(vec![c(s, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(s, 0.0)]);
        let (coeffs, _, _) = schmidt_decomposition(&state, 2, 2);
        let sum_sq: f64 = coeffs.iter().map(|s| s * s).sum();
        assert!((sum_sq - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_product_state_single_coefficient() {
        let state = DVector::from_vec(vec![c(1.0, 0.0), c(0.0, 0.0), c(0.0, 0.0), c(0.0, 0.0)]);
        let (coeffs, _, _) = schmidt_decomposition(&state, 2, 2);
        assert!((coeffs[0] - 1.0).abs() < 1e-10);
        for s in &coeffs[1..] {
            assert!(s.abs() < 1e-10);
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__schmidt.rs
