// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_i_foundations.rs bytes=3696 sha256=4a5589a5a35e64827396e35ee68cc1112777723fd9f4509f778d18de119b7d29
//! --- yaml
//! title: vol_i_foundations
//! file_name: vol_i_foundations.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l040/vol_i_foundations.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Topological Foundations (Vol I)
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Volume I — Foundations (Problem Morphisms)
//!
//! This module contains ONLY morphisms for AIMO problem seed generation
//! that are NOT already canonical in the Tower.
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **Euler characteristic (χ = V − E + F)** → `l425_euler_stratum_invariance/stratum_invariance.rs`
//!   (full simplicial surface with deformation, tears, and Gauss-Bonnet tests)
//! - **Barycentric interpolation** → `l017_1/interp.rs`
//!   (Lagrange, barycentric weights, barycentric_eval)
//! - **Shannon / Rényi / KL entropy** → `l015/entropy.rs`
//!   (shannon, renyi, kl_divergence, js_divergence)
//! - **Hausdorff / condensed topology** → `l099/mod.rs`
//!   (Condensed Mathematics: profinite sets, condensed sheaves, solid modules)
//!
//! ## What IS new in this file:
//! - Triangle inequality verifier (P-I-003)
//! - Cross-product area for 2-simplex (P-I-007)
//! - Sierpinski Hausdorff dimension formula (P-I-011)
//!   (l099 is condensed math, not fractal dimension — this is genuinely new)

// ============================================================================
// Module-root types: ONLY those not in canonical tower modules
// ============================================================================

/// Side lengths of a triangle (2-simplex boundary data).
#[derive(Debug, Clone, PartialEq)]
pub struct TriangleLengths {
    pub a: f64,
    pub b: f64,
    pub c: f64,
}

/// A 2D point for cross-product area calculation.
#[derive(Debug, Clone, PartialEq)]
pub struct CartesianPoint {
    pub x: f64,
    pub y: f64,
}

/// Self-similarity data for fractal dimension computation.
#[derive(Debug, Clone, PartialEq)]
pub struct FractalScaling {
    pub self_similar_pieces: usize,
    pub scaling_factor: f64,
}

// ============================================================================
// P-I-003: Triangle Inequality in the Euclidean Plane
// ============================================================================

/// Verifies strict bounds for the existence of a 2-simplex.
pub fn bounds_satisfy_triangle(lengths: &TriangleLengths) -> bool {
    [
        (lengths.a + lengths.b) > lengths.c,
        (lengths.a + lengths.c) > lengths.b,
        (lengths.b + lengths.c) > lengths.a,
    ]
    .iter()
    .all(|&condition_met| condition_met)
}

// ============================================================================
// P-I-007: Area via the Cross Product
// ============================================================================

/// Computes the strict surface area of the 2-simplex bounded by three points.
pub fn simplicial_area(p: &CartesianPoint, q: &CartesianPoint, r: &CartesianPoint) -> f64 {
    (0.5 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x))).abs()
}

// ============================================================================
// P-I-011: Sierpinski Triangle Dimension
// ============================================================================

/// Hausdorff dimension d = ln(N) / ln(s) for a self-similar fractal.
/// Sierpinski triangle: N=3, s=2 → d = ln(3)/ln(2) ≈ 1.585.
pub fn hausdorff_fractal_dimension(fractal: &FractalScaling) -> f64 {
    (fractal.self_similar_pieces as f64).ln() / fractal.scaling_factor.ln()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_i_foundations.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vol_i_foundations.rs bytes=972 sha256=ebf4aeb9423f6c5fb1f9e85126d2ae266638dc70b63d6783e4cfa536d774a62c


#[derive(Debug, Clone, PartialEq)]
pub struct TriangleLengths {
    pub a: f64,
    pub b: f64,
    pub c: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CartesianPoint {
    pub x: f64,
    pub y: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FractalScaling {
    pub self_similar_pieces: usize,
    pub scaling_factor: f64,
}

pub fn bounds_satisfy_triangle(lengths: &TriangleLengths) -> bool {
    [
        (lengths.a + lengths.b) > lengths.c,
        (lengths.a + lengths.c) > lengths.b,
        (lengths.b + lengths.c) > lengths.a,
    ]
    .iter()
    .all(|&condition_met| condition_met)
}

pub fn simplicial_area(p: &CartesianPoint, q: &CartesianPoint, r: &CartesianPoint) -> f64 {
    (0.5 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x))).abs()
}

pub fn hausdorff_fractal_dimension(fractal: &FractalScaling) -> f64 {
    (fractal.self_similar_pieces as f64).ln() / fractal.scaling_factor.ln()
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vol_i_foundations.rs
