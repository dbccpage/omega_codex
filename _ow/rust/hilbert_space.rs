// --- begin source: omega_engine_v0/hilbert_space.rs bytes=7153 sha256=69bf60d663e3b8b782494cb37c1786a24146f49c2f60f50f732eaa76a618c9c9
//! --- yaml
//! title: hilbert_space
//! file_name: hilbert_space.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/hilbert_space.rs
//! status: Mature
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use nalgebra::{SVector, DMatrix, DVector, SMatrix, ComplexField};
use num_complex::Complex;
use std::f64::consts::LN_2;

/// 1. Generic HilbertSpace<N> enforcing dimensionality at compile time
#[derive(Debug, Clone)]
pub struct HilbertSpace<const N: usize> {
    pub state: SVector<Complex<f64>, N>,
}

impl<const N: usize> HilbertSpace<N> {
    pub fn new(state: SVector<Complex<f64>, N>) -> Self {
        Self { state }
    }

    /// 8. Gram-Schmidt orthonormalization preserving numerical stability
    pub fn gram_schmidt(basis: &[SVector<Complex<f64>, N>]) -> Vec<SVector<Complex<f64>, N>> {
        let mut ortho: Vec<SVector<Complex<f64>, N>> = Vec::with_capacity(basis.len());
        for v in basis {
            let mut u = v.clone();
            for e in &ortho {
                // Inner product <e|u> = e.adjoint() * u
                let scale = (e.adjoint() * &u)[(0, 0)];
                let proj = e * scale;
                u -= proj;
            }
            let norm = (u.adjoint() * &u)[(0, 0)].re.sqrt();
            if norm > 1e-12 {
                u /= Complex::new(norm, 0.0);
                ortho.push(u);
            }
        }
        ortho
    }

    /// 9. Verify completeness relation Σ|n⟩⟨n| = I for a given basis
    pub fn verify_completeness(basis: &[SVector<Complex<f64>, N>]) -> bool {
        let mut sum = SMatrix::<Complex<f64>, N, N>::zeros();
        for v in basis {
            sum += v * v.adjoint();
        }
        let identity = SMatrix::<Complex<f64>, N, N>::identity();
        (sum - identity).norm() < 1e-10
    }
}

/// A dynamic density matrix for quantum info measures on composite structures
#[derive(Debug, Clone)]
pub struct DensityMatrixDyn {
    pub rho: DMatrix<Complex<f64>>,
}

impl DensityMatrixDyn {
    pub fn new(rho: DMatrix<Complex<f64>>) -> Self {
        Self { rho }
    }

    /// 2. Build tensor product ⊗ for composite systems with automatic dimension calculation
    pub fn tensor_product(&self, other: &Self) -> Self {
        let (r1, c1) = (self.rho.nrows(), self.rho.ncols());
        let (r2, c2) = (other.rho.nrows(), other.rho.ncols());
        let mut out = DMatrix::zeros(r1 * r2, c1 * c2);
        for i in 0..r1 {
            for j in 0..c1 {
                let block = &other.rho * self.rho[(i, j)];
                out.view_mut((i * r2, j * c2), (r2, c2)).copy_from(&block);
            }
        }
        Self { rho: out }
    }

    /// 3. Partial trace over subsystem B in a bipartite system ρ_AB → ρ_A
    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> Self {
        assert_eq!(self.rho.nrows(), dim_a * dim_b);
        let mut rho_a = DMatrix::zeros(dim_a, dim_a);
        for i in 0..dim_a {
            for j in 0..dim_a {
                let mut tr = Complex::new(0.0, 0.0);
                for k in 0..dim_b {
                    tr += self.rho[(i * dim_b + k, j * dim_b + k)];
                }
                rho_a[(i, j)] = tr;
            }
        }
        Self { rho: rho_a }
    }

    /// 4. Verify that Tr(ρ²) ≤ 1 for any density matrix (purity bound)
    pub fn purity(&self) -> f64 {
        let p2 = &self.rho * &self.rho;
        let mut trace = Complex::new(0.0, 0.0);
        for i in 0..p2.nrows() {
            trace += p2[(i, i)];
        }
        trace.re
    }

    pub fn is_valid_purity(&self) -> bool {
        self.purity() <= 1.0 + 1e-10
    }

    /// 6. Calculate von Neumann entropy S(ρ) = -Tr(ρ log ρ) handling the 0·log(0) case
    pub fn von_neumann_entropy(&self) -> f64 {
        // Since nalgebra operates on Real/Complex, we use SVD on Hermitian -> singular values = |eigenvals|
        let svd = nalgebra::linalg::SVD::new(self.rho.clone(), false, false);
        let mut s = 0.0;
        for &lambda in svd.singular_values.iter() {
            if lambda > 1e-12 {
                s -= lambda * lambda.ln();
            }
        }
        s / LN_2 // bits
    }

    /// 7. Build projector algebra: verify P² = P for projection operators
    pub fn is_projector(&self) -> bool {
        let p2 = &self.rho * &self.rho;
        (&self.rho - p2).norm() < 1e-10
    }
}

/// 5. Schmidt decomposition for bipartite pure states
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

/// 10. Implement the Bloch sphere representation for qubit states with round-trip verification
pub struct BlochSphere;

impl BlochSphere {
    /// Convert density matrix mapping |ψ⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩ to (x, y, z)
    pub fn state_to_bloch(state: &SVector<Complex<f64>, 2>) -> (f64, f64, f64) {
        let rho = state * state.adjoint();
        let sig_x = SMatrix::<Complex<f64>, 2, 2>::new(
            Complex::new(0.0, 0.0), Complex::new(1.0, 0.0),
            Complex::new(1.0, 0.0), Complex::new(0.0, 0.0),
        );
        let sig_y = SMatrix::<Complex<f64>, 2, 2>::new(
            Complex::new(0.0, 0.0), Complex::new(0.0, -1.0),
            Complex::new(0.0, 1.0), Complex::new(0.0, 0.0),
        );
        let sig_z = SMatrix::<Complex<f64>, 2, 2>::new(
            Complex::new(1.0, 0.0), Complex::new(0.0, 0.0),
            Complex::new(0.0, 0.0), Complex::new(-1.0, 0.0),
        );

        let rx = (rho * sig_x).trace().re;
        let ry = (rho * sig_y).trace().re;
        let rz = (rho * sig_z).trace().re;
        (rx, ry, rz)
    }

    /// Convert (x, y, z) back to density matrix. 
    pub fn bloch_to_density_matrix(rx: f64, ry: f64, rz: f64) -> SMatrix<Complex<f64>, 2, 2> {
        let mut rho = SMatrix::<Complex<f64>, 2, 2>::zeros();
        rho[(0, 0)] = Complex::new(1.0 + rz, 0.0);
        rho[(0, 1)] = Complex::new(rx, -ry);
        rho[(1, 0)] = Complex::new(rx, ry);
        rho[(1, 1)] = Complex::new(1.0 - rz, 0.0);
        rho * Complex::new(0.5, 0.0)
    }

    pub fn verify_round_trip(state: &SVector<Complex<f64>, 2>) -> bool {
        let (rx, ry, rz) = Self::state_to_bloch(state);
        let rho_rebuilt = Self::bloch_to_density_matrix(rx, ry, rz);
        let rho_original = state * state.adjoint();
        (rho_original - rho_rebuilt).norm() < 1e-10
    }
}
// --- end source: omega_engine_v0/hilbert_space.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__hilbert_space.rs bytes=1013 sha256=f495164ba4eed2f38871ae65e654498b773661755a1c7f34be8fd06588085b5b
//! Hilbert space — re-exports from canonical Tower address.
//!
//! **Canonical address:** `l013::hilbert`
//!
//! This file is a thin redirect. All implementations have been
//! migrated to the canonical Tower level:
//!
//! ```text
//! l097/hilbert_space.rs  →  l013/hilbert.rs
//!
//! Migrated (novel):
//!   HilbertSpace<N>         — compile-time-dimensioned state space
//!   gram_schmidt            — orthonormalization
//!   verify_completeness     — Σ|n⟩⟨n| = I check
//!   schmidt_decomposition   — SVD-based bipartite decomposition
//!   schmidt_rank            — entanglement rank
//!   is_projector            — P² = P check
//!   BlochSphere             — state_to_bloch + verify_round_trip
//!
//! Dropped (superseded by sbe/density_matrix.rs):
//!   DensityMatrixDyn        — use DensityMatrix instead
//! ```

pub use crate::ascent::lambdas::l013::hilbert::{
    is_projector, schmidt_decomposition, schmidt_rank, BlochSphere, HilbertSpace,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__hilbert_space.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hilbert_space.rs bytes=139 sha256=80ee37f8ae440d5735729d1e7cbae7fb52a7ed2ac7e248e34a5a067ccb32e28f

pub use crate::ascent::lambdas::l013::hilbert::{
    is_projector, schmidt_decomposition, schmidt_rank, BlochSphere, HilbertSpace,
};
// --- end source: omega_engine_v0.0.1__.oe_legacy__hilbert_space.rs
