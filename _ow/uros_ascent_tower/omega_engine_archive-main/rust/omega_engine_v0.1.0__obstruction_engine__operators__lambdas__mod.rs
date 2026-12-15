//! # Lambda Operators
//!
//! A Lambda is a pure 1-op, structure-preserving morphism.
//! It MUST satisfy:
//! - `dim(f(x)) = dim(x)` — dimension preservation
//! - `Φ(f(x)) ≤ Φ(x)` — Φ non-increasing
//!
//! These are morphisms in the Category of Obstructions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

pub mod lambda_analysis_tier1;
pub mod lambda_compute_exact_from_potential;
pub mod lambda_compute_residual;
pub mod lambda_discrete_divergence;
pub mod lambda_discrete_gradient;
// pub mod lambda_autopoietic;
pub mod lambda_l2_projection;
// pub mod lambda_weyl_transform;
pub mod lambda_cauchy_hadamard;
pub mod lambda_euler_maclaurin;
pub mod lambda_integral_comparison;
pub mod lambda_ratio_test;
pub mod lambda_reasoning_kernel;
pub mod lambda_root_test;
pub mod lambda_universal_kernel;
/// A Lambda operator: structure-preserving, Φ non-increasing.
///
/// ## Algebraic contract
///
/// - Composes as a `Category` morphism: `f ∘ g` is well-defined
/// - Preserves `Module` dimension: `dim(f(x)) = dim(x)`
/// - Φ-non-increasing: `Φ(f(x)) ≤ Φ(x)` where Φ = ||δσ||₁
pub trait LambdaOp: Send + Sync {
    /// Human-readable name of this lambda.
    fn name(&self) -> &'static str;

    /// Apply the lambda to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure>;

    /// Law witness: does this lambda preserve structure?
    /// Default returns true — concrete impls should override with real checks.
    fn is_structure_preserving(&self) -> bool {
        true
    }

    /// Law witness: is this lambda Φ-non-increasing?
    /// Default returns true — concrete impls should override.
    fn phi_non_increasing(&self) -> bool {
        true
    }
}
pub mod lambda_basis_projection;

pub mod lambda_graph;

// Tier 5 Generator Lambdas (L021-L030)
pub mod lambda_category_basics;
pub mod lambda_einstein_equation;
pub mod lambda_kerr_metric;
pub mod lambda_measure_probability;
pub mod lambda_numerical_error;
pub mod lambda_numerical_methods;
pub mod lambda_optimization;
pub mod lambda_penrose_diagram;
pub mod lambda_point_set_topology;
pub mod lambda_schwarzschild;
pub mod lambda_smooth_manifold;
pub mod lambda_special_functions;
pub mod lambda_stochastic_processes;
pub mod lambda_taylor_series;

// Multivariable Calculus
pub mod lambda_curl;
pub mod lambda_divergence;
pub mod lambda_green_theorem;
pub mod lambda_stokes_theorem;

// PDEs
pub mod lambda_green_function;
pub mod lambda_heat_kernel;
pub mod lambda_laplacian;
pub mod lambda_wave_operator;

// Linear Algebra
pub mod lambda_eigendecomposition;
pub mod lambda_jordan_form;
pub mod lambda_lu_factorization;
pub mod lambda_svd;
// --- Generators 6-10 ---
pub mod lambda_asymptotic_extraction;
pub mod lambda_closed_form_recognition;
pub mod lambda_complex_analysis;
pub mod lambda_fourier_analysis;
pub mod lambda_summability_transforms;

// --- Generators 23-25: Geometry ---
pub mod lambda_differential_geometry;
pub mod lambda_riemannian_geometry;
pub mod lambda_symplectic_geometry;

// --- Research: Sheaf Cohomology ---
pub mod lambda_hilbert_sheaf;
