// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_2__hodge.rs bytes=2968 sha256=4b7e63deadbc2532d4587d548c503414df75a645b0c91c2f382bd9a9b18d95a9
//! --- yaml
//! title: hodge
//! file_name: hodge.rs
//! status: Goo
//! invariance_level: Tier 8
//! logic_system: Differential Geometry
//! substrate: Rust
//! version: 1
//! ---
//! # L003_2 — Hodge Decomposition Algorithms
//!
//! Exposes finite graph L2 Hodge decomposition separating exact vs harmonic cochains.
//! The harmonic cochains are equivalent to the space of circulations.
//!

use nalgebra::{DMatrix, DVector};

/// Decomposes a 1-cochain (defect field) delta into exact and harmonic components via L2 graph projection.
///
/// `d0`: Signed incidence matrix |E| × |V|.
/// `delta`: 1-cochain vector |E| × 1.
///
/// Returns `(delta_ex, delta_harm)` where:
/// `delta_ex = d0 * f`
/// `delta_harm = delta - delta_ex`
/// Both vectors are |E| × 1.
pub fn l2_hodge_decomposition(
    d0: &DMatrix<f64>,
    delta: &DVector<f64>,
) -> (DVector<f64>, DVector<f64>) {
    let d0_t = d0.transpose();

    // Graph Laplacian (0-forms): Delta_0 = d0^T * d0
    // Operating on C^0 (vertices).
    let delta_0 = &d0_t * d0;

    // Poisson target (divergence of the defect field): rho = d0^T * delta
    let rho = &d0_t * delta;

    // Solve Delta_0 * f = rho using pseudo-inverse via SVD
    let svd = delta_0.svd(true, true);

    // We provide a small tolerance for singular values
    let f = svd
        .solve(&rho, 1e-10)
        .unwrap_or_else(|_| DVector::zeros(d0.ncols()));

    // The exact component is the gradient of the potential f
    let delta_ex = d0 * f;

    // The harmonic/co-closed component is the remainder
    let delta_harm = delta - &delta_ex;

    (delta_ex, delta_harm)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l2_hodge_decomposition_triangle() {
        // Triangle graph: 3 vertices, 3 edges.
        // V = {0, 1, 2}
        // E = { (0,1), (1,2), (2,0) }

        let mut d0 = DMatrix::<f64>::zeros(3, 3);
        // Edge 0: 0 -> 1
        d0[(0, 0)] = -1.0;
        d0[(0, 1)] = 1.0;
        // Edge 1: 1 -> 2
        d0[(1, 1)] = -1.0;
        d0[(1, 2)] = 1.0;
        // Edge 2: 2 -> 0
        d0[(2, 2)] = -1.0;
        d0[(2, 0)] = 1.0;

        // Single defect on Edge 0
        let delta = DVector::from_vec(vec![1.0, 0.0, 0.0]);

        let (delta_ex, delta_harm) = l2_hodge_decomposition(&d0, &delta);

        // The harmonic component of a single unit defect on a C_3 graph should distribute
        // uniformly if the cycle supports it. In this case, delta_harm = (1/3, 1/3, 1/3)
        // because the cycle vector is (1, 1, 1).
        assert!((delta_harm[0] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[1] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[2] - 1.0 / 3.0).abs() < 1e-10);

        // Check delta_ex + delta_harm = delta
        for i in 0..3 {
            assert!((delta_ex[i] + delta_harm[i] - delta[i]).abs() < 1e-10);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_2__hodge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hodge.rs bytes=1291 sha256=b10c48c8e92000572ccf1cd935db3299499656a4fda7060399841580e0d9b829

use nalgebra::{DMatrix, DVector};

pub fn l2_hodge_decomposition(
    d0: &DMatrix<f64>,
    delta: &DVector<f64>,
) -> (DVector<f64>, DVector<f64>) {
    let d0_t = d0.transpose();

    let delta_0 = &d0_t * d0;

    let rho = &d0_t * delta;

    let svd = delta_0.svd(true, true);

    let f = svd
        .solve(&rho, 1e-10)
        .unwrap_or_else(|_| DVector::zeros(d0.ncols()));

    let delta_ex = d0 * f;

    let delta_harm = delta - &delta_ex;

    (delta_ex, delta_harm)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l2_hodge_decomposition_triangle() {

        let mut d0 = DMatrix::<f64>::zeros(3, 3);
        d0[(0, 0)] = -1.0;
        d0[(0, 1)] = 1.0;
        d0[(1, 1)] = -1.0;
        d0[(1, 2)] = 1.0;
        d0[(2, 2)] = -1.0;
        d0[(2, 0)] = 1.0;

        let delta = DVector::from_vec(vec![1.0, 0.0, 0.0]);

        let (delta_ex, delta_harm) = l2_hodge_decomposition(&d0, &delta);

        assert!((delta_harm[0] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[1] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[2] - 1.0 / 3.0).abs() < 1e-10);

        for i in 0..3 {
            assert!((delta_ex[i] + delta_harm[i] - delta[i]).abs() < 1e-10);
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hodge.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__hodge.rs bytes=1083 sha256=2b06a407e5d6bc415ac3f1cc9c63a9e942ca48694f55a1b9e35a68ba8692f004
//! Hodge diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

/// Diagnostic only: L1 magnitude of harmonic component.
///
/// ⚠️ NOT equivalent to Φ₁. Φ₁ is computed via `solve_l1_hodge`
/// in the canonical solver. This observable computes a similar
/// quantity but MUST NOT be substituted for Φ₁ in acceptance checks.
/// MUST NOT be used for candidate acceptance, ranking, or descent.
pub fn harmonic_l1_observable(harmonic: &[f64]) -> f64 {
    harmonic.iter().map(|h| h.abs()).sum()
}

/// Diagnostic only: sparsity count.
pub fn harmonic_sparsity_observable(harmonic: &[f64]) -> usize {
    harmonic.iter().filter(|h| h.abs() > 1e-10).count()
}

#[deprecated(note = "Use harmonic_l1_observable; not Φ₁.")]
pub fn compute_phi(_: &[f64]) -> f64 {
    0.0
}

#[deprecated(note = "Use harmonic_sparsity_observable; diagnostics only.")]
pub fn compute_sparsity(harmonic: &[f64]) -> usize {
    harmonic_sparsity_observable(harmonic)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__hodge.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__hodge.rs bytes=363 sha256=ca150774193087a88c3f4d21ef787a32874daba0674d22333711b82544d275b5
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HodgeResult {
    pub harmonic: Vec<f64>,
    pub vertex_potential: Vec<f64>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HodgeDecomposition {
    pub exact: Vec<f64>,
    pub harmonic: Vec<f64>,
    pub vertex_potential: Vec<f64>,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__hodge.rs
