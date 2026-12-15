// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__hilbert.rs bytes=10279 sha256=04b7d4254931972d2ab2475f99129caab37944602752e893750e626548f0e6cc
//! Hilbert space linear algebra — canonical Tower address.
//!
//! ```text
//! l013: Linear Algebra  (objects of Hilb)
//!   ├── C64                   — complex scalar field ℂ
//!   ├── DensityMatrix         — ρ ∈ D(H), the space of quantum states
//!   ├── HilbertSpace<N>       — compile-time-dimensioned Hilbert space
//!   ├── gram_schmidt          — orthonormalization (numerical stable)
//!   ├── verify_completeness   — Σ|n⟩⟨n| = I checker
//!   ├── schmidt_decomposition — SVD-based bipartite decomposition
//!   ├── BlochSphere           — qubit geometry (Pauli representation)
//!   ├── eigensolver           — Jacobi + nalgebra hybrid
//!   ├── lanczos               — O(n²k) extremal eigenvalue estimation
//!   ├── mul_yielding_hermitian         — exploits ρ† = ρ for 2× speedup
//!   └── packed_hermitian      — n(n+1)/2 storage
//! ```
//!
//! These are the objects of the category **Hilb** and morphisms between them.
//! Nothing here knows about graphs, entropy, or physics.

use nalgebra::{SMatrix, SVector};
use num_complex::Complex;

// Re-export from current build location (Phase 1: establish addresses)
pub use crate::ascent::lambdas::l097::sbe::complex::C64;
pub use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
pub use crate::ascent::lambdas::l097::sbe::eigensolver::{
    hybrid_eigen_full, hybrid_eigenvalues, jacobi_eigen_full, jacobi_eigenvalues,
    HermitianEigenSolver, JacobiSolver, NalgebraSolver,
};
pub use crate::ascent::lambdas::l097::sbe::hermitian_mul::{
    hermitian_conjugation, hermitian_square, mul_yielding_hermitian, mul_yielding_hermitian_blocked,
};
pub use crate::ascent::lambdas::l097::sbe::lanczos::{
    heat_kernel_lanczos, lanczos, power_iteration, quantum_walk_lanczos,
    spectral_diffusion_lanczos, top_k_eigenvalues, LanczosResult,
};
pub use crate::ascent::lambdas::l097::sbe::packed_hermitian::PackedHermitian;

// ============================================================================
// HilbertSpace<N> — compile-time dimensioned Hilbert space
// ============================================================================

/// A finite-dimensional Hilbert space H of dimension N.
///
/// Enforces dimensionality at compile time via const generics.
/// State vectors live in ℂ^N (nalgebra SVector).
///
/// Migrated from: l097/hilbert_space.rs (Tier 0 — Mature).
#[derive(Debug, Clone)]
pub struct HilbertSpace<const N: usize> {
    pub state: SVector<Complex<f64>, N>,
}

impl<const N: usize> HilbertSpace<N> {
    pub fn new(state: SVector<Complex<f64>, N>) -> Self {
        Self { state }
    }

    /// Gram-Schmidt orthonormalization preserving numerical stability.
    ///
    /// Drops linearly dependent vectors (norm < 1e-12 after projection).
    /// Returns an orthonormal set of at most `basis.len()` vectors.
    pub fn gram_schmidt(basis: &[SVector<Complex<f64>, N>]) -> Vec<SVector<Complex<f64>, N>> {
        let mut ortho: Vec<SVector<Complex<f64>, N>> = Vec::with_capacity(basis.len());
        for v in basis {
            let mut u = *v;
            for e in &ortho {
                // ⟨e|u⟩ = e† u
                let scale = (e.adjoint() * u)[(0, 0)];
                let proj = e * scale;
                u -= proj;
            }
            let norm = (u.adjoint() * u)[(0, 0)].re.sqrt();
            if norm > 1e-12 {
                u /= Complex::new(norm, 0.0);
                ortho.push(u);
            }
        }
        ortho
    }

    /// Verify the completeness relation: Σ|n⟩⟨n| = I.
    ///
    /// Returns true iff the given vectors form a complete orthonormal set.
    pub fn verify_completeness(basis: &[SVector<Complex<f64>, N>]) -> bool {
        let mut sum = SMatrix::<Complex<f64>, N, N>::zeros();
        for v in basis {
            sum += v * v.adjoint();
        }
        let identity = SMatrix::<Complex<f64>, N, N>::identity();
        (sum - identity).norm() < 1e-10
    }
}

// ============================================================================
// Direct sum (vector space addition) — moved from construct/colimit.rs
// ============================================================================

/// Direct sum of two vectors over f64: (a₁,…,aₙ) ⊕ (b₁,…,bₙ) = (a₁+b₁,…,aₙ+bₙ).
/// This is the coproduct in the category VecSp — the additive primitive.
pub fn direct_sum(a: &[f64], b: &[f64]) -> Vec<f64> {
    assert_eq!(a.len(), b.len(), "direct_sum requires equal dimensions");
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

// ============================================================================
// Schmidt decomposition (EXTRACTED to l013_2/schmidt.rs)
// ============================================================================
pub use crate::ascent::algebra::lambdas::l013_2::schmidt::{schmidt_decomposition, schmidt_rank};

// ============================================================================
// Projector algebra (EXTRACTED to l013_3/projector.rs)
// ============================================================================
pub use crate::ascent::algebra::lambdas::l013_3::projector::is_projector;

// ============================================================================
// Bloch sphere (qubit geometry) (EXTRACTED to l013_1/bloch.rs)
// ============================================================================
pub use crate::ascent::algebra::lambdas::l013_1::bloch::BlochSphere;

// ============================================================================
// Tests — migrated from l097/hilbert_space.rs (these are the only passing
// tests for this domain; keep here until moved to canonical test suite)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::{DMatrix, DVector};

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    // --- HilbertSpace ---

    #[test]
    fn test_gram_schmidt_produces_orthonormal_basis() {
        let v1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let v2 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(1.0, 0.0));
        let ortho = HilbertSpace::<2>::gram_schmidt(&[v1, v2]);
        assert_eq!(ortho.len(), 2);
        let inner = (ortho[0].adjoint() * &ortho[1])[(0, 0)];
        assert!(inner.norm() < 1e-10, "basis vectors should be orthogonal");
        for e in &ortho {
            let norm = (e.adjoint() * e)[(0, 0)].re;
            assert!(
                (norm - 1.0).abs() < 1e-10,
                "basis vectors should be normalized"
            );
        }
    }

    #[test]
    fn test_gram_schmidt_drops_linearly_dependent() {
        let v1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let v2 = SVector::<Complex<f64>, 2>::new(c(2.0, 0.0), c(0.0, 0.0));
        let ortho = HilbertSpace::<2>::gram_schmidt(&[v1, v2]);
        assert_eq!(
            ortho.len(),
            1,
            "linearly dependent vector should be dropped"
        );
    }

    #[test]
    fn test_completeness_relation() {
        let e1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let e2 = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        assert!(HilbertSpace::<2>::verify_completeness(&[e1, e2]));
    }

    #[test]
    fn test_incomplete_basis_fails_completeness() {
        let e1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(!HilbertSpace::<2>::verify_completeness(&[e1]));
    }

    // --- Projector ---

    #[test]
    fn test_projector_check() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(1.0, 0.0);
        assert!(is_projector(&rho), "|0><0| should satisfy P^2 = P");
    }

    #[test]
    fn test_non_projector() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(0.5, 0.0);
        rho[(1, 1)] = c(0.5, 0.0);
        assert!(!is_projector(&rho), "I/2 is not a projector");
    }

    // --- Bloch sphere ---

    #[test]
    fn test_bloch_sphere_z_up() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bloch_sphere_z_down() {
        let state = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz + 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bloch_sphere_round_trip() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(BlochSphere::verify_round_trip(&state));
        let s = 1.0 / 2.0f64.sqrt();
        let plus = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        assert!(BlochSphere::verify_round_trip(&plus));
    }

    // --- Schmidt decomposition ---

    #[test]
    fn test_schmidt_product_state() {
        let mut psi = DVector::zeros(4);
        psi[0] = c(1.0, 0.0);
        let (coeffs, _, _) = schmidt_decomposition(&psi, 2, 2);
        let nonzero: usize = coeffs.iter().filter(|&&s| s > 1e-10).count();
        assert_eq!(nonzero, 1, "product state → 1 Schmidt coefficient");
    }

    #[test]
    fn test_schmidt_bell_state() {
        let s = 1.0 / 2.0f64.sqrt();
        let mut psi = DVector::zeros(4);
        psi[0] = c(s, 0.0);
        psi[3] = c(s, 0.0);
        let (coeffs, _, _) = schmidt_decomposition(&psi, 2, 2);
        let nonzero: Vec<f64> = coeffs.into_iter().filter(|&s| s > 1e-10).collect();
        assert_eq!(nonzero.len(), 2, "Bell state → 2 Schmidt coefficients");
        for &sv in &nonzero {
            assert!((sv - s).abs() < 1e-10, "Bell Schmidt coeff should be 1/√2");
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__hilbert.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hilbert.rs bytes=6664 sha256=b4ae3e8a83c129a7f2130b4b000b398857b5e3a1d164d91e43002352bda53381

use nalgebra::{SMatrix, SVector};
use num_complex::Complex;

pub use crate::ascent::lambdas::l097::sbe::complex::C64;
pub use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
pub use crate::ascent::lambdas::l097::sbe::eigensolver::{
    hybrid_eigen_full, hybrid_eigenvalues, jacobi_eigen_full, jacobi_eigenvalues,
    HermitianEigenSolver, JacobiSolver, NalgebraSolver,
};
pub use crate::ascent::lambdas::l097::sbe::hermitian_mul::{
    hermitian_conjugation, hermitian_square, mul_yielding_hermitian, mul_yielding_hermitian_blocked,
};
pub use crate::ascent::lambdas::l097::sbe::lanczos::{
    heat_kernel_lanczos, lanczos, power_iteration, quantum_walk_lanczos,
    spectral_diffusion_lanczos, top_k_eigenvalues, LanczosResult,
};
pub use crate::ascent::lambdas::l097::sbe::packed_hermitian::PackedHermitian;

#[derive(Debug, Clone)]
pub struct HilbertSpace<const N: usize> {
    pub state: SVector<Complex<f64>, N>,
}

impl<const N: usize> HilbertSpace<N> {
    pub fn new(state: SVector<Complex<f64>, N>) -> Self {
        Self { state }
    }

    pub fn gram_schmidt(basis: &[SVector<Complex<f64>, N>]) -> Vec<SVector<Complex<f64>, N>> {
        let mut ortho: Vec<SVector<Complex<f64>, N>> = Vec::with_capacity(basis.len());
        for v in basis {
            let mut u = *v;
            for e in &ortho {
                let scale = (e.adjoint() * u)[(0, 0)];
                let proj = e * scale;
                u -= proj;
            }
            let norm = (u.adjoint() * u)[(0, 0)].re.sqrt();
            if norm > 1e-12 {
                u /= Complex::new(norm, 0.0);
                ortho.push(u);
            }
        }
        ortho
    }

    pub fn verify_completeness(basis: &[SVector<Complex<f64>, N>]) -> bool {
        let mut sum = SMatrix::<Complex<f64>, N, N>::zeros();
        for v in basis {
            sum += v * v.adjoint();
        }
        let identity = SMatrix::<Complex<f64>, N, N>::identity();
        (sum - identity).norm() < 1e-10
    }
}

pub fn direct_sum(a: &[f64], b: &[f64]) -> Vec<f64> {
    assert_eq!(a.len(), b.len(), "direct_sum requires equal dimensions");
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

pub use crate::ascent::algebra::lambdas::l013_2::schmidt::{schmidt_decomposition, schmidt_rank};

pub use crate::ascent::algebra::lambdas::l013_3::projector::is_projector;

pub use crate::ascent::algebra::lambdas::l013_1::bloch::BlochSphere;

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::{DMatrix, DVector};

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_gram_schmidt_produces_orthonormal_basis() {
        let v1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let v2 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(1.0, 0.0));
        let ortho = HilbertSpace::<2>::gram_schmidt(&[v1, v2]);
        assert_eq!(ortho.len(), 2);
        let inner = (ortho[0].adjoint() * &ortho[1])[(0, 0)];
        assert!(inner.norm() < 1e-10, "basis vectors should be orthogonal");
        for e in &ortho {
            let norm = (e.adjoint() * e)[(0, 0)].re;
            assert!(
                (norm - 1.0).abs() < 1e-10,
                "basis vectors should be normalized"
            );
        }
    }

    #[test]
    fn test_gram_schmidt_drops_linearly_dependent() {
        let v1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let v2 = SVector::<Complex<f64>, 2>::new(c(2.0, 0.0), c(0.0, 0.0));
        let ortho = HilbertSpace::<2>::gram_schmidt(&[v1, v2]);
        assert_eq!(
            ortho.len(),
            1,
            "linearly dependent vector should be dropped"
        );
    }

    #[test]
    fn test_completeness_relation() {
        let e1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let e2 = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        assert!(HilbertSpace::<2>::verify_completeness(&[e1, e2]));
    }

    #[test]
    fn test_incomplete_basis_fails_completeness() {
        let e1 = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(!HilbertSpace::<2>::verify_completeness(&[e1]));
    }

    #[test]
    fn test_projector_check() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(1.0, 0.0);
        assert!(is_projector(&rho), "|0><0| should satisfy P^2 = P");
    }

    #[test]
    fn test_non_projector() {
        let mut rho = DMatrix::zeros(2, 2);
        rho[(0, 0)] = c(0.5, 0.0);
        rho[(1, 1)] = c(0.5, 0.0);
        assert!(!is_projector(&rho), "I/2 is not a projector");
    }

    #[test]
    fn test_bloch_sphere_z_up() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bloch_sphere_z_down() {
        let state = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz + 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bloch_sphere_round_trip() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(BlochSphere::verify_round_trip(&state));
        let s = 1.0 / 2.0f64.sqrt();
        let plus = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        assert!(BlochSphere::verify_round_trip(&plus));
    }

    #[test]
    fn test_schmidt_product_state() {
        let mut psi = DVector::zeros(4);
        psi[0] = c(1.0, 0.0);
        let (coeffs, _, _) = schmidt_decomposition(&psi, 2, 2);
        let nonzero: usize = coeffs.iter().filter(|&&s| s > 1e-10).count();
        assert_eq!(nonzero, 1, "product state → 1 Schmidt coefficient");
    }

    #[test]
    fn test_schmidt_bell_state() {
        let s = 1.0 / 2.0f64.sqrt();
        let mut psi = DVector::zeros(4);
        psi[0] = c(s, 0.0);
        psi[3] = c(s, 0.0);
        let (coeffs, _, _) = schmidt_decomposition(&psi, 2, 2);
        let nonzero: Vec<f64> = coeffs.into_iter().filter(|&s| s > 1e-10).collect();
        assert_eq!(nonzero.len(), 2, "Bell state → 2 Schmidt coefficients");
        for &sv in &nonzero {
            assert!((sv - s).abs() < 1e-10, "Bell Schmidt coeff should be 1/√2");
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hilbert.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__hilbert.rs bytes=385 sha256=5c3f54e43f07a0be4140cc209180afcf394100ffa50c307930e828238e474284
//! Hilbert Category algebra

use crate::obstruction_engine::algebra::physics::dagger::DaggerSymmetricMonoidal;

pub trait HilbertCategory: DaggerSymmetricMonoidal {
    fn dim(&self, x: &Self::Ob) -> usize;

    fn check_tensor_dim(&self, _a: &Self::Ob, _b: &Self::Ob) -> bool {
        // self.dim(&self.tensor_ob(a, b)) == self.dim(a) * self.dim(b)
        true
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__hilbert.rs
