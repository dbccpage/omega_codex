// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_3__projector.rs bytes=8767 sha256=b9a1b9169ecc44bfb33fc604fb52a9b0a1deb06c7cf2c5157e3c4a45b2dcbde0
//! # L013_3 — Projector Algebra
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Projection Operators
//! substrate: Rust
//!
//! Extracted from L013 to maintain primitive purity.
//! Represents operations on projection operators P satisfying P^2 = P and P^dag = P.
//!
//! ## Physics
//!
//! A projector P onto a state |psi> is P = |psi><psi| (normalized).
//! For a qubit, P = (I + n . sigma) / 2 where n is the Bloch vector with |n| = 1.
//!
//! Key properties:
//!   - P^2 = P (idempotent)
//!   - P^dag = P (Hermitian)
//!   - Tr(P) = rank(P) = 1 for rank-1 projectors
//!   - For Bloch representation: P^2 = (I + n.sigma)^2 / 4 = P when |n| = 1
//!
//! Tower bridges:
//!   down -> l013 (linear algebra / matrix multiplication)
//!   side -> l013_1 (Bloch sphere: pure state rho IS a projector)
//!   up   -> l058 (quantum mechanics: measurement projectors)

use nalgebra::{DMatrix, SMatrix, SVector};
use num_complex::Complex;

// ============================================================================
// Projector Verification
// ============================================================================

/// Check if a complex nalgebra matrix is a projector: P^2 = P.
///
/// Uses Frobenius norm: ||P^2 - P||_F < 1e-10.
pub fn is_projector(m: &DMatrix<Complex<f64>>) -> bool {
    let p2 = m * m;
    (m - p2).norm() < 1e-10
}

/// Check if a matrix is Hermitian: M^dag = M.
///
/// Uses Frobenius norm: ||M - M^dag||_F < 1e-10.
pub fn is_hermitian(m: &DMatrix<Complex<f64>>) -> bool {
    let m_dag = m.adjoint();
    (m - m_dag).norm() < 1e-10
}

/// Check if a matrix is a valid orthogonal projector: P^2 = P and P^dag = P.
pub fn is_orthogonal_projector(m: &DMatrix<Complex<f64>>) -> bool {
    is_projector(m) && is_hermitian(m)
}

// ============================================================================
// Projector Construction
// ============================================================================

/// Construct a rank-1 projector P = |psi><psi| from a state vector (dynamic size).
///
/// The state is automatically normalized: P = |psi><psi| / <psi|psi>.
/// Returns a DMatrix<Complex<f64>> of size n x n.
pub fn construct_projector(state: &[Complex<f64>]) -> DMatrix<Complex<f64>> {
    let n = state.len();
    assert!(n > 0, "state vector must be non-empty");

    // Compute norm^2 for normalization
    let norm_sq: f64 = state.iter().map(|c| c.norm_sqr()).sum();
    assert!(norm_sq > 1e-30, "state vector must be non-zero");
    let inv_norm_sq = 1.0 / norm_sq;

    // P_{ij} = psi_i * conj(psi_j) / <psi|psi>
    let mut p = DMatrix::<Complex<f64>>::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            p[(i, j)] = state[i] * state[j].conj() * inv_norm_sq;
        }
    }
    p
}

/// Construct a rank-1 projector for a qubit (2D) from a state vector.
///
/// Returns a 2x2 SMatrix<Complex<f64>>.
pub fn construct_projector_2x2(state: &SVector<Complex<f64>, 2>) -> SMatrix<Complex<f64>, 2, 2> {
    let norm_sq: f64 = state.iter().map(|c| c.norm_sqr()).sum();
    assert!(norm_sq > 1e-30, "state vector must be non-zero");
    let inv_norm_sq = 1.0 / norm_sq;

    let mut p = SMatrix::<Complex<f64>, 2, 2>::zeros();
    for i in 0..2 {
        for j in 0..2 {
            p[(i, j)] = state[i] * state[j].conj() * inv_norm_sq;
        }
    }
    p
}

/// Compute the rank of a projector (number of eigenvalues close to 1).
///
/// For a projector P: eigenvalues are in {0, 1}, and rank = Tr(P) = number of 1s.
pub fn projector_rank(m: &DMatrix<Complex<f64>>) -> usize {
    // For a projector, Tr(P) = rank(P)
    let trace: f64 = (0..m.nrows()).map(|i| m[(i, i)].re).sum();
    trace.round() as usize
}

/// Compute the completeness defect for a set of projectors.
///
/// Returns ||sum(P_i) - I||_F.
/// For a complete set of orthogonal projectors: sum(P_i) = I.
pub fn completeness_defect(projectors: &[DMatrix<Complex<f64>>]) -> f64 {
    if projectors.is_empty() {
        return f64::INFINITY;
    }
    let n = projectors[0].nrows();

    let mut sum = DMatrix::<Complex<f64>>::zeros(n, n);
    for p in projectors {
        assert_eq!(p.nrows(), n, "all projectors must have same dimension");
        sum += p;
    }

    let identity = DMatrix::<Complex<f64>>::identity(n, n);
    (sum - identity).norm()
}

/// Compute the orthogonality defect for a pair of projectors.
///
/// Returns ||P1 * P2||_F.
/// For orthogonal projectors: P1 * P2 = 0.
pub fn orthogonality_defect(p1: &DMatrix<Complex<f64>>, p2: &DMatrix<Complex<f64>>) -> f64 {
    (p1 * p2).norm()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_is_projector_pure_state() {
        // |0><0| is a projector
        let mut p = DMatrix::zeros(2, 2);
        p[(0, 0)] = c(1.0, 0.0);
        assert!(is_projector(&p), "|0><0| should satisfy P^2 = P");
        assert!(is_hermitian(&p), "|0><0| should be Hermitian");
        assert!(is_orthogonal_projector(&p));
    }

    #[test]
    fn test_is_projector_mixed_state_fails() {
        // I/2 is not a projector (it's the maximally mixed state)
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(0.5, 0.0);
        rho[(1, 1)] = c(0.5, 0.0);
        assert!(!is_projector(&rho), "I/2 is not a projector");
    }

    #[test]
    fn test_construct_projector_ket_zero() {
        // |0> = [1, 0]
        let state = vec![c(1.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);

        assert!(
            is_projector(&p),
            "constructed projector should satisfy P^2 = P"
        );
        assert!((p[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(p[(0, 1)].norm() < 1e-10);
        assert!(p[(1, 0)].norm() < 1e-10);
        assert!(p[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_construct_projector_plus_state() {
        // |+> = [1, 1] / sqrt(2)
        let s = 1.0 / 2.0f64.sqrt();
        let state = vec![c(s, 0.0), c(s, 0.0)];
        let p = construct_projector(&state);

        assert!(
            is_projector(&p),
            "constructed projector should satisfy P^2 = P"
        );
        // All elements should be 1/2
        for i in 0..2 {
            for j in 0..2 {
                assert!((p[(i, j)].re - 0.5).abs() < 1e-10);
                assert!(p[(i, j)].im.abs() < 1e-10);
            }
        }
    }

    #[test]
    fn test_construct_projector_unnormalized() {
        // Unnormalized state [2, 0] should give same projector as [1, 0]
        let state = vec![c(2.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);

        assert!(is_projector(&p));
        assert!((p[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(p[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_construct_projector_2x2() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let p = construct_projector_2x2(&state);

        // Convert to DMatrix for is_projector check
        let p_dyn = DMatrix::from_fn(2, 2, |i, j| p[(i, j)]);
        assert!(is_projector(&p_dyn));
    }

    #[test]
    fn test_projector_rank() {
        // Rank-1 projector
        let state = vec![c(1.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);
        assert_eq!(projector_rank(&p), 1);

        // Rank-2 projector (identity on 2D space)
        let identity = DMatrix::<Complex<f64>>::identity(2, 2);
        assert_eq!(projector_rank(&identity), 2);
    }

    #[test]
    fn test_completeness_relation() {
        // |0><0| + |1><1| = I
        let p0 = construct_projector(&[c(1.0, 0.0), c(0.0, 0.0)]);
        let p1 = construct_projector(&[c(0.0, 0.0), c(1.0, 0.0)]);

        let defect = completeness_defect(&[p0.clone(), p1.clone()]);
        assert!(defect < 1e-10, "|0><0| + |1><1| should equal I");

        // Orthogonality
        let orth_defect = orthogonality_defect(&p0, &p1);
        assert!(
            orth_defect < 1e-10,
            "|0><0| and |1><1| should be orthogonal"
        );
    }

    #[test]
    fn test_incomplete_set() {
        // Just |0><0| is incomplete
        let p0 = construct_projector(&[c(1.0, 0.0), c(0.0, 0.0)]);
        let defect = completeness_defect(&[p0]);
        assert!(defect > 0.5, "single projector should not be complete");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_3__projector.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__projector.rs bytes=5564 sha256=44fe9eff60b4a1c2d6e8273796dee5d568b5c5a39d45bcf99432a8cc06f03bd7

use nalgebra::{DMatrix, SMatrix, SVector};
use num_complex::Complex;

pub fn is_projector(m: &DMatrix<Complex<f64>>) -> bool {
    let p2 = m * m;
    (m - p2).norm() < 1e-10
}

pub fn is_hermitian(m: &DMatrix<Complex<f64>>) -> bool {
    let m_dag = m.adjoint();
    (m - m_dag).norm() < 1e-10
}

pub fn is_orthogonal_projector(m: &DMatrix<Complex<f64>>) -> bool {
    is_projector(m) && is_hermitian(m)
}

pub fn construct_projector(state: &[Complex<f64>]) -> DMatrix<Complex<f64>> {
    let n = state.len();
    assert!(n > 0, "state vector must be non-empty");

    let norm_sq: f64 = state.iter().map(|c| c.norm_sqr()).sum();
    assert!(norm_sq > 1e-30, "state vector must be non-zero");
    let inv_norm_sq = 1.0 / norm_sq;

    let mut p = DMatrix::<Complex<f64>>::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            p[(i, j)] = state[i] * state[j].conj() * inv_norm_sq;
        }
    }
    p
}

pub fn construct_projector_2x2(state: &SVector<Complex<f64>, 2>) -> SMatrix<Complex<f64>, 2, 2> {
    let norm_sq: f64 = state.iter().map(|c| c.norm_sqr()).sum();
    assert!(norm_sq > 1e-30, "state vector must be non-zero");
    let inv_norm_sq = 1.0 / norm_sq;

    let mut p = SMatrix::<Complex<f64>, 2, 2>::zeros();
    for i in 0..2 {
        for j in 0..2 {
            p[(i, j)] = state[i] * state[j].conj() * inv_norm_sq;
        }
    }
    p
}

pub fn projector_rank(m: &DMatrix<Complex<f64>>) -> usize {
    let trace: f64 = (0..m.nrows()).map(|i| m[(i, i)].re).sum();
    trace.round() as usize
}

pub fn completeness_defect(projectors: &[DMatrix<Complex<f64>>]) -> f64 {
    if projectors.is_empty() {
        return f64::INFINITY;
    }
    let n = projectors[0].nrows();

    let mut sum = DMatrix::<Complex<f64>>::zeros(n, n);
    for p in projectors {
        assert_eq!(p.nrows(), n, "all projectors must have same dimension");
        sum += p;
    }

    let identity = DMatrix::<Complex<f64>>::identity(n, n);
    (sum - identity).norm()
}

pub fn orthogonality_defect(p1: &DMatrix<Complex<f64>>, p2: &DMatrix<Complex<f64>>) -> f64 {
    (p1 * p2).norm()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_is_projector_pure_state() {
        let mut p = DMatrix::zeros(2, 2);
        p[(0, 0)] = c(1.0, 0.0);
        assert!(is_projector(&p), "|0><0| should satisfy P^2 = P");
        assert!(is_hermitian(&p), "|0><0| should be Hermitian");
        assert!(is_orthogonal_projector(&p));
    }

    #[test]
    fn test_is_projector_mixed_state_fails() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(0.5, 0.0);
        rho[(1, 1)] = c(0.5, 0.0);
        assert!(!is_projector(&rho), "I/2 is not a projector");
    }

    #[test]
    fn test_construct_projector_ket_zero() {
        let state = vec![c(1.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);

        assert!(
            is_projector(&p),
            "constructed projector should satisfy P^2 = P"
        );
        assert!((p[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(p[(0, 1)].norm() < 1e-10);
        assert!(p[(1, 0)].norm() < 1e-10);
        assert!(p[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_construct_projector_plus_state() {
        let s = 1.0 / 2.0f64.sqrt();
        let state = vec![c(s, 0.0), c(s, 0.0)];
        let p = construct_projector(&state);

        assert!(
            is_projector(&p),
            "constructed projector should satisfy P^2 = P"
        );
        for i in 0..2 {
            for j in 0..2 {
                assert!((p[(i, j)].re - 0.5).abs() < 1e-10);
                assert!(p[(i, j)].im.abs() < 1e-10);
            }
        }
    }

    #[test]
    fn test_construct_projector_unnormalized() {
        let state = vec![c(2.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);

        assert!(is_projector(&p));
        assert!((p[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(p[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_construct_projector_2x2() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let p = construct_projector_2x2(&state);

        let p_dyn = DMatrix::from_fn(2, 2, |i, j| p[(i, j)]);
        assert!(is_projector(&p_dyn));
    }

    #[test]
    fn test_projector_rank() {
        let state = vec![c(1.0, 0.0), c(0.0, 0.0)];
        let p = construct_projector(&state);
        assert_eq!(projector_rank(&p), 1);

        let identity = DMatrix::<Complex<f64>>::identity(2, 2);
        assert_eq!(projector_rank(&identity), 2);
    }

    #[test]
    fn test_completeness_relation() {
        let p0 = construct_projector(&[c(1.0, 0.0), c(0.0, 0.0)]);
        let p1 = construct_projector(&[c(0.0, 0.0), c(1.0, 0.0)]);

        let defect = completeness_defect(&[p0.clone(), p1.clone()]);
        assert!(defect < 1e-10, "|0><0| + |1><1| should equal I");

        let orth_defect = orthogonality_defect(&p0, &p1);
        assert!(
            orth_defect < 1e-10,
            "|0><0| and |1><1| should be orthogonal"
        );
    }

    #[test]
    fn test_incomplete_set() {
        let p0 = construct_projector(&[c(1.0, 0.0), c(0.0, 0.0)]);
        let defect = completeness_defect(&[p0]);
        assert!(defect > 0.5, "single projector should not be complete");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__projector.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__projector.rs bytes=28 sha256=4ae01a87844a36f355de8dd00ba4ba7a5d62162666566c1edd924b8bb5919721
// Stub file: projector.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__projector.rs
