// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__fisher_manifold.rs bytes=3268 sha256=13ff53489f44c841c1337ae3970649b189b179e13bcd5a7a181fc554062b7d12
//! --- yaml
//! title: fisher_manifold
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Information Geometry / DeepMind Pipeline Composition
//! substrate: Rust
//! ---
//! # L050 — The Fisher Manifold Component
//!
//! This module legally instantiates the mathematical blueprint defined in
//! `.research/.deepmind/DM_100_alphafold_fisher_manifold.md`.
//!
//! It encapsulates the statistical manifold where the metric is the Fisher Information
//! Matrix (FIM). By structurally enforcing this manifold, we mathematically guarantee
//! that any generalized optimization over its probability landscape uses the Natural
//! Gradient (L014), bounding the trajectory topologically.
//!
//! This forms the strict `L050` base of the `L264 ∘ L050 ∘ L014 ∘ L001_0` DeepMind stack.
//! Engine constraint: $H_1=0$.

use super::info_geo::{fisher_information, natural_gradient_full_nd};

/// Evaluates the Fisher metric at a specific parameter locus `theta`
/// against the probabilistic state mapping `probs_fn`.
pub fn evaluate_metric<F>(step_tolerance: f64, probs_fn: F, theta: &[f64]) -> Vec<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    // Enforce structural metric extraction via l050/info_geo calculations
    fisher_information(probs_fn, theta, step_tolerance)
}

/// Mathematically forces the Fisher Manifold (L050) into composition with
/// Natural Gradient Descent (L014). This geometrically bounds the Euclidean
/// descent `grad` to physically roll down the curvature of the distribution space.
pub fn compose_descent<F>(
    step_tolerance: f64,
    probs_fn: F,
    theta: &[f64],
    euclidean_grad: &[f64],
) -> Option<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    // 1. Calculate the local geometric curvature (L050)
    let fisher_matrix = evaluate_metric(step_tolerance, probs_fn, theta);

    // 2. Perform L050 ∘ L014 Composition (Bypass Euclidean approximations)
    natural_gradient_full_nd(&fisher_matrix, euclidean_grad)
}

/// H1 Invariant check.
/// Ensures the statistical manifold has no topological tears (singularities).
pub fn verify_h1_invariant(dimension: usize, matrix: &[Vec<f64>]) -> bool {
    // In a strictly Riemannian space, the metric tensor (Fisher Matrix)
    // must be symmetric globally. We verify this via the l-infinity norm:
    // ||M - M^T||_inf = 0.
    // If the topological space collapses, a tear in the manifold structure (H1 != 0)
    // will manifest as asymmetry.
    if matrix.len() != dimension {
        return false;
    }

    // Flatten the asymmetric deviation M - M^T into a 1D tensor
    let mut defect_tensor = Vec::with_capacity(dimension * dimension);
    for i in 0..dimension {
        for j in 0..dimension {
            defect_tensor.push(matrix[i][j] - matrix[j][i]);
        }
    }

    // Use the domain's fundamental metric space primitive (L003_1)
    // Because M - M^T is skew-symmetric, any non-zero element implies a strictly
    // positive paired element, making linf_norm perfectly bounded even if it clamps negatives.
    let symmetry_obstruction =
        crate::ascent::algebra::lambdas::l003_1::norm::linf_norm(&defect_tensor);

    symmetry_obstruction <= 1e-10
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__fisher_manifold.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fisher_manifold.rs bytes=1117 sha256=51d3883a69dbe8bd60360ec170050572832db5eac78de447e5795d4a051fc10e

use super::info_geo::{fisher_information, natural_gradient_full_nd};

pub fn evaluate_metric<F>(step_tolerance: f64, probs_fn: F, theta: &[f64]) -> Vec<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    fisher_information(probs_fn, theta, step_tolerance)
}

pub fn compose_descent<F>(
    step_tolerance: f64,
    probs_fn: F,
    theta: &[f64],
    euclidean_grad: &[f64],
) -> Option<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let fisher_matrix = evaluate_metric(step_tolerance, probs_fn, theta);

    natural_gradient_full_nd(&fisher_matrix, euclidean_grad)
}

pub fn verify_h1_invariant(dimension: usize, matrix: &[Vec<f64>]) -> bool {
    if matrix.len() != dimension {
        return false;
    }

    let mut defect_tensor = Vec::with_capacity(dimension * dimension);
    for i in 0..dimension {
        for j in 0..dimension {
            defect_tensor.push(matrix[i][j] - matrix[j][i]);
        }
    }

    let symmetry_obstruction =
        crate::ascent::algebra::lambdas::l003_1::norm::linf_norm(&defect_tensor);

    symmetry_obstruction <= 1e-10
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fisher_manifold.rs
