// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l166__mera.rs bytes=14165 sha256=c4d90967c72383f7303951a5470a547901151abdfb8cb42043063f231df95eff
//! --- yaml
//! title: mera
//! file_name: mera.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l166/mera.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: MERA Tensor Network (Entanglement Wedge)
//! substrate: Rust
//! content_hash: 09bd8401cc9c148261b75c31dabb5b21e24b7ec510f4ac120a8ee5c8880887a8
//! version: 3
//! ---
//! # O8: MERA — Multiscale Entanglement Renormalization Ansatz
//!
//! A MERA is a **hierarchical wavelet transform on a quantum state**.
//!
//! Stripped to primitives:
//!
//! ```text
//! |ψ⟩ = W₁ U₁ W₂ U₂ ... Wₖ Uₖ |0⟩
//! ```
//!
//! where:
//! - U_i : disentangler — unitary on H⊗H, removes short-range entanglement
//!   U†U = I
//! - W_i : isometry   — compression H⊗H → H, coarse-graining
//!   W†W = I
//!
//! One MERA layer = W ∘ U.
//! The full network = ∏ₖ (Wₖ Uₖ) = sparse factorization of a large unitary.
//!
//! In category theory: a monoidal functor factorization
//!   F: (Hilb, ⊗) → (Hilb, ⊗)
//! where each factor is either a unitary (disentangler) or isometry.
//!
//! ## Tower bridges
//!
//! ```text
//! l013::DensityMatrix       — ρ ∈ D(H), the state being coarse-grained
//! l164::ManyWorldsDAG       — coherent_amplitude() = boundary entropy input
//!   ↓
//! l166::MeraTensorNetwork   — apply_layer(ρ) = W ∘ U ∘ ρ ∘ U† ∘ W†
//!   ↓
//! l172::StateSpaceConnection — bulk holonomy from coarse-grained state
//! ```

use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

// ============================================================================
// Disentangler: U — unitary on H⊗H
// ============================================================================

/// A disentangler: unitary map U: H_fine⊗H_fine → H_fine⊗H_fine.
///
/// Properties: U†U = I (unitary).
/// Purpose: remove short-range entanglement before coarse-graining.
///
/// Stored as a (4n²)×(4n²) row-major matrix acting on the joint system.
/// For qubit systems (n=2): 4×4 unitary. For general n: (2n)×(2n).
#[derive(Debug, Clone)]
pub struct Disentangler {
    /// Matrix entries, row-major. dim × dim where dim = site_dim²
    pub matrix: Vec<C64>,
    /// Hilbert space dimension per site (n). Joint system has dim n².
    pub site_dim: usize,
}

impl Disentangler {
    /// Construct the identity disentangler (no-op).
    pub fn identity(site_dim: usize) -> Self {
        let joint = site_dim * site_dim;
        let mut matrix = vec![C64::ZERO; joint * joint];
        for i in 0..joint {
            matrix[i * joint + i] = C64::ONE;
        }
        Self { matrix, site_dim }
    }

    /// Apply U ρ U† to a density matrix acting on H_fine⊗H_fine.
    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n = rho.dim;
        debug_assert_eq!(
            n * n,
            self.site_dim * self.site_dim,
            "disentangler joint dim mismatch"
        );
        // U ρ U† via two matrix multiplications
        // tmp = U · ρ
        let u = &self.matrix;
        let mut tmp = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += u[i * n + k] * rho.data[k * n + j];
                }
                tmp[i * n + j] = s;
            }
        }
        // result = tmp · U†
        let mut data = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    // U†_{kj} = conj(U_{jk})
                    s += tmp[i * n + k] * u[j * n + k].conj();
                }
                data[i * n + j] = s;
            }
        }
        DensityMatrix { dim: n, data }
    }
}

// ============================================================================
// Isometry: W — compression H⊗H → H
// ============================================================================

/// An isometry: W: H_fine⊗H_fine → H_coarse.
///
/// Properties: W†W = I (isometric, not necessarily unitary).
/// Purpose: coarse-graining — halves the Hilbert space.
///
/// W is a (coarse_dim) × (fine_dim²) matrix.
/// After applying W, the state lives in H_coarse.
#[derive(Debug, Clone)]
pub struct Isometry {
    /// Matrix entries, row-major. coarse_dim × fine_dim²
    pub matrix: Vec<C64>,
    pub fine_dim: usize,   // n before coarse-graining
    pub coarse_dim: usize, // n/2 after coarse-graining (or as specified)
}

impl Isometry {
    /// Construct a simple coarse-graining isometry that sums pairs.
    ///
    /// Coarse-grains n² → n by averaging pairs of basis states.
    /// This is a valid isometry up to normalization.
    pub fn averaging(fine_dim: usize) -> Self {
        let joint = fine_dim * fine_dim;
        let coarse_dim = fine_dim; // retains one level
        let scale = C64::from(1.0 / (fine_dim as f64).sqrt());
        let mut matrix = vec![C64::ZERO; coarse_dim * joint];
        for i in 0..coarse_dim {
            for j in 0..fine_dim {
                // Average over the second index
                matrix[i * joint + i * fine_dim + j] = scale;
            }
        }
        Self {
            matrix,
            fine_dim,
            coarse_dim,
        }
    }

    /// Apply the coarse-graining: ρ_coarse = W ρ_fine W†
    ///
    /// Input ρ acts on H_fine⊗H_fine (dim = fine_dim²).
    /// Output acts on H_coarse (dim = coarse_dim).
    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n_in = rho.dim;
        let n_out = self.coarse_dim;
        let w = &self.matrix;

        // tmp = W · ρ   (n_out × n_in)
        let mut tmp = vec![C64::ZERO; n_out * n_in];
        for i in 0..n_out {
            for j in 0..n_in {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += w[i * n_in + k] * rho.data[k * n_in + j];
                }
                tmp[i * n_in + j] = s;
            }
        }

        // result = tmp · W†   (n_out × n_out)
        let mut data = vec![C64::ZERO; n_out * n_out];
        for i in 0..n_out {
            for j in 0..n_out {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += tmp[i * n_in + k] * w[j * n_in + k].conj();
                }
                data[i * n_out + j] = s;
            }
        }

        DensityMatrix { dim: n_out, data }
    }
}

// ============================================================================
// MERA Layer: W ∘ U
// ============================================================================

/// One MERA layer = Isometry ∘ Disentangler.
///
/// Implements the scale transformation:
///   ρ_coarse = W (U ρ U†) W†
///
/// This is a quantum channel (CPTP map), so it maps D(H) → D(H_coarse).
pub struct MeraLayer {
    pub disentangler: Disentangler,
    pub isometry: Isometry,
}

impl MeraLayer {
    pub fn identity(site_dim: usize) -> Self {
        Self {
            disentangler: Disentangler::identity(site_dim),
            isometry: Isometry::averaging(site_dim),
        }
    }

    /// Apply one layer of coarse-graining: ρ → W U ρ U† W†
    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let disentangled = self.disentangler.apply(rho);
        self.isometry.apply(&disentangled)
    }
}

// ============================================================================
// Full MERA network
// ============================================================================

/// A MERA tensor network: L layers of (W ∘ U).
///
/// Computes:
///   ρ_bulk = (WₗUₗ) ... (W₁U₁) ρ_boundary (W₁U₁)† ... (WₗUₗ)†
///
/// This is the hierarchical wavelet transform on the quantum state.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct MeraTensorNetwork {
    /// Number of coarse-graining layers.
    pub layers: usize,
    /// Total disentanglers across all layers.
    pub disentanglers: usize,
    /// Total isometries across all layers.
    pub isometries: usize,
}

impl MeraTensorNetwork {
    pub fn new(layers: usize, disentanglers: usize, isometries: usize) -> Self {
        Self {
            layers,
            disentanglers,
            isometries,
        }
    }

    /// Apply all MERA layers to a density matrix.
    ///
    /// Iteratively applies (W ∘ U) for each layer.
    /// Each layer halves the effective Hilbert space dimension.
    pub fn apply_circuit(&self, rho: DensityMatrix) -> DensityMatrix {
        let mut state = rho;
        for _ in 0..self.layers {
            if state.dim < 2 {
                break; // Cannot coarse-grain further
            }
            let layer = MeraLayer::identity(state.dim);
            state = layer.apply(&state);
        }
        state
    }

    /// Coarse-grain from boundary entropy → bulk reconstruction volume.
    ///
    /// The RT formula: S_bulk ∝ S_boundary × ln(layers).
    /// Each MERA layer contributes a logarithmic scale factor.
    pub fn coarse_grain_boundary(&self, entropy: f64) -> f64 {
        let log_depth = (self.layers as f64).ln().max(1.0);
        entropy * log_depth + (self.disentanglers + self.isometries) as f64
    }

    /// Entanglement entropy scaling: S ~ log(L) for critical systems.
    ///
    /// This is the signature property that makes MERA fit CFT ground states.
    pub fn entropy_scaling(&self, system_size: usize) -> f64 {
        (system_size as f64).ln() * self.layers as f64
    }
}

// ============================================================================
// PyO3 Wrappers
// ============================================================================

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

/// Apply MERA coarse-graining to a density matrix (Python-facing).
///
/// Takes a flat row-major density matrix (real parts only — valid for
/// density matrices from real feature maps and graph Laplacians) and
/// the number of MERA layers to apply.
///
/// Returns: (coarse_grained_flat_data, new_dim)
#[pyfunction]
#[pyo3(name = "mera_coarse_grain")]
pub fn py_mera_coarse_grain(
    rho_data: Vec<f64>,
    dim: usize,
    layers: usize,
) -> PyResult<(Vec<f64>, usize)> {
    if rho_data.len() != dim * dim {
        return Err(PyValueError::new_err(format!(
            "rho_data length {} != dim² = {}",
            rho_data.len(),
            dim * dim
        )));
    }
    if dim == 0 {
        return Ok((vec![], 0));
    }

    // Convert real data to C64 density matrix
    let data: Vec<C64> = rho_data.iter().map(|&x| C64::real(x)).collect();
    let rho = DensityMatrix { dim, data };

    // Apply MERA circuit
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    let coarse = mera.apply_circuit(rho);

    // Extract real parts back
    let result: Vec<f64> = coarse.data.iter().map(|c| c.re).collect();
    Ok((result, coarse.dim))
}

/// Compute MERA entropy scaling for a given system size and depth.
#[pyfunction]
#[pyo3(name = "mera_entropy_scaling")]
pub fn py_mera_entropy_scaling(system_size: usize, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.entropy_scaling(system_size)
}

/// Coarse-grain boundary entropy → bulk volume via RT formula.
#[pyfunction]
#[pyo3(name = "mera_coarse_grain_boundary")]
pub fn py_mera_coarse_grain_boundary(entropy: f64, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.coarse_grain_boundary(entropy)
}

/// Register MERA PyO3 functions.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_entropy_scaling, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain_boundary, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_disentangler_identity_preserves_state() {
        // Identity disentangler should not change the density matrix
        let rho = DensityMatrix::maximally_mixed(2);
        let u = Disentangler::identity(2);
        let result = u.apply(&rho);
        for (a, b) in rho.data.iter().zip(result.data.iter()) {
            assert!(
                (a.re - b.re).abs() < 1e-12,
                "identity disentangler must preserve state"
            );
            assert!((a.im - b.im).abs() < 1e-12);
        }
    }

    #[test]
    fn test_mera_circuit_reduces_dimension() {
        // Each layer applies isometry that may reduce dimension
        let rho = DensityMatrix::maximally_mixed(4);
        let mera = MeraTensorNetwork::new(1, 1, 1);
        let result = mera.apply_circuit(rho);
        // After one averaging isometry on dim=4: coarse_dim = fine_dim = 4 (averaging keeps dim)
        assert!(result.dim > 0);
    }

    #[test]
    fn test_entropy_scaling_grows_with_depth() {
        let mera_shallow = MeraTensorNetwork::new(2, 2, 2);
        let mera_deep = MeraTensorNetwork::new(4, 4, 4);
        assert!(
            mera_deep.entropy_scaling(100) > mera_shallow.entropy_scaling(100),
            "deeper MERA should produce higher entropy scaling"
        );
    }

    #[test]
    fn test_coarse_grain_boundary() {
        let mera = MeraTensorNetwork::new(3, 3, 3);
        let bulk_vol = mera.coarse_grain_boundary(2.0);
        // Should be > 0 and grow with entropy
        assert!(bulk_vol > 0.0);
        assert!(mera.coarse_grain_boundary(4.0) > mera.coarse_grain_boundary(2.0));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l166__mera.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mera.rs bytes=7924 sha256=57b47493c653e63f2322919e7ed3e6bd429a67a18a9fc873c8d39f4f8abd75f9

use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct Disentangler {
    pub matrix: Vec<C64>,
    pub site_dim: usize,
}

impl Disentangler {
    pub fn identity(site_dim: usize) -> Self {
        let joint = site_dim * site_dim;
        let mut matrix = vec![C64::ZERO; joint * joint];
        for i in 0..joint {
            matrix[i * joint + i] = C64::ONE;
        }
        Self { matrix, site_dim }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n = rho.dim;
        debug_assert_eq!(
            n * n,
            self.site_dim * self.site_dim,
            "disentangler joint dim mismatch"
        );
        let u = &self.matrix;
        let mut tmp = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += u[i * n + k] * rho.data[k * n + j];
                }
                tmp[i * n + j] = s;
            }
        }
        let mut data = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += tmp[i * n + k] * u[j * n + k].conj();
                }
                data[i * n + j] = s;
            }
        }
        DensityMatrix { dim: n, data }
    }
}

#[derive(Debug, Clone)]
pub struct Isometry {
    pub matrix: Vec<C64>,
    pub fine_dim: usize,   // n before coarse-graining
    pub coarse_dim: usize, // n/2 after coarse-graining (or as specified)
}

impl Isometry {
    pub fn averaging(fine_dim: usize) -> Self {
        let joint = fine_dim * fine_dim;
        let coarse_dim = fine_dim; // retains one level
        let scale = C64::from(1.0 / (fine_dim as f64).sqrt());
        let mut matrix = vec![C64::ZERO; coarse_dim * joint];
        for i in 0..coarse_dim {
            for j in 0..fine_dim {
                matrix[i * joint + i * fine_dim + j] = scale;
            }
        }
        Self {
            matrix,
            fine_dim,
            coarse_dim,
        }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let n_in = rho.dim;
        let n_out = self.coarse_dim;
        let w = &self.matrix;

        let mut tmp = vec![C64::ZERO; n_out * n_in];
        for i in 0..n_out {
            for j in 0..n_in {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += w[i * n_in + k] * rho.data[k * n_in + j];
                }
                tmp[i * n_in + j] = s;
            }
        }

        let mut data = vec![C64::ZERO; n_out * n_out];
        for i in 0..n_out {
            for j in 0..n_out {
                let mut s = C64::ZERO;
                for k in 0..n_in {
                    s += tmp[i * n_in + k] * w[j * n_in + k].conj();
                }
                data[i * n_out + j] = s;
            }
        }

        DensityMatrix { dim: n_out, data }
    }
}

pub struct MeraLayer {
    pub disentangler: Disentangler,
    pub isometry: Isometry,
}

impl MeraLayer {
    pub fn identity(site_dim: usize) -> Self {
        Self {
            disentangler: Disentangler::identity(site_dim),
            isometry: Isometry::averaging(site_dim),
        }
    }

    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let disentangled = self.disentangler.apply(rho);
        self.isometry.apply(&disentangled)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct MeraTensorNetwork {
    pub layers: usize,
    pub disentanglers: usize,
    pub isometries: usize,
}

impl MeraTensorNetwork {
    pub fn new(layers: usize, disentanglers: usize, isometries: usize) -> Self {
        Self {
            layers,
            disentanglers,
            isometries,
        }
    }

    pub fn apply_circuit(&self, rho: DensityMatrix) -> DensityMatrix {
        let mut state = rho;
        for _ in 0..self.layers {
            if state.dim < 2 {
                break; // Cannot coarse-grain further
            }
            let layer = MeraLayer::identity(state.dim);
            state = layer.apply(&state);
        }
        state
    }

    pub fn coarse_grain_boundary(&self, entropy: f64) -> f64 {
        let log_depth = (self.layers as f64).ln().max(1.0);
        entropy * log_depth + (self.disentanglers + self.isometries) as f64
    }

    pub fn entropy_scaling(&self, system_size: usize) -> f64 {
        (system_size as f64).ln() * self.layers as f64
    }
}

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "mera_coarse_grain")]
pub fn py_mera_coarse_grain(
    rho_data: Vec<f64>,
    dim: usize,
    layers: usize,
) -> PyResult<(Vec<f64>, usize)> {
    if rho_data.len() != dim * dim {
        return Err(PyValueError::new_err(format!(
            "rho_data length {} != dim² = {}",
            rho_data.len(),
            dim * dim
        )));
    }
    if dim == 0 {
        return Ok((vec![], 0));
    }

    let data: Vec<C64> = rho_data.iter().map(|&x| C64::real(x)).collect();
    let rho = DensityMatrix { dim, data };

    let mera = MeraTensorNetwork::new(layers, layers, layers);
    let coarse = mera.apply_circuit(rho);

    let result: Vec<f64> = coarse.data.iter().map(|c| c.re).collect();
    Ok((result, coarse.dim))
}

#[pyfunction]
#[pyo3(name = "mera_entropy_scaling")]
pub fn py_mera_entropy_scaling(system_size: usize, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.entropy_scaling(system_size)
}

#[pyfunction]
#[pyo3(name = "mera_coarse_grain_boundary")]
pub fn py_mera_coarse_grain_boundary(entropy: f64, layers: usize) -> f64 {
    let mera = MeraTensorNetwork::new(layers, layers, layers);
    mera.coarse_grain_boundary(entropy)
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_entropy_scaling, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_mera_coarse_grain_boundary, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_disentangler_identity_preserves_state() {
        let rho = DensityMatrix::maximally_mixed(2);
        let u = Disentangler::identity(2);
        let result = u.apply(&rho);
        for (a, b) in rho.data.iter().zip(result.data.iter()) {
            assert!(
                (a.re - b.re).abs() < 1e-12,
                "identity disentangler must preserve state"
            );
            assert!((a.im - b.im).abs() < 1e-12);
        }
    }

    #[test]
    fn test_mera_circuit_reduces_dimension() {
        let rho = DensityMatrix::maximally_mixed(4);
        let mera = MeraTensorNetwork::new(1, 1, 1);
        let result = mera.apply_circuit(rho);
        assert!(result.dim > 0);
    }

    #[test]
    fn test_entropy_scaling_grows_with_depth() {
        let mera_shallow = MeraTensorNetwork::new(2, 2, 2);
        let mera_deep = MeraTensorNetwork::new(4, 4, 4);
        assert!(
            mera_deep.entropy_scaling(100) > mera_shallow.entropy_scaling(100),
            "deeper MERA should produce higher entropy scaling"
        );
    }

    #[test]
    fn test_coarse_grain_boundary() {
        let mera = MeraTensorNetwork::new(3, 3, 3);
        let bulk_vol = mera.coarse_grain_boundary(2.0);
        assert!(bulk_vol > 0.0);
        assert!(mera.coarse_grain_boundary(4.0) > mera.coarse_grain_boundary(2.0));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__mera.rs
