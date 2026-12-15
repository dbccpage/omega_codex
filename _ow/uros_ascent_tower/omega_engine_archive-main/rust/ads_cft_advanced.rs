// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_2__ads_cft_advanced.rs bytes=12570 sha256=fd78987d6e839113acf64af45088016130e493050fae6a6b2fc1e72a2aa314b4
//! # AdS/CFT Advanced: Witten Diagrams and Large N
//! status: Coal
//! invariance_level: Tier 8
//!
//! Extends basic AdS/CFT with Witten diagram technology for computing
//! boundary correlators from bulk physics, 't Hooft large-N expansion
//! with genus suppression, holographic RG flow, Hawking-Page phase
//! transition, and the holographic c-theorem.
//!
//! ## Mathematical Content
//!
//! **Witten Diagrams:**
//!   Bulk-to-boundary propagator: K_Delta(z,x; x') ~ z^Delta / (z^2 + |x-x'|^2)^Delta
//!   Bulk-to-bulk propagator: G_Delta(z,x; z',x')
//!   CFT n-point function = integral of Witten diagram over AdS.
//!
//! **'t Hooft Large-N Expansion:**
//!   Lambda = g^2 * N ('t Hooft coupling, held fixed as N -> infinity)
//!   Free energy: F = N^2 * f_0(lambda) + f_1(lambda) + N^{-2} * f_2(lambda) + ...
//!   Genus g surface: amplitude ~ N^{2-2g} (planar dominance).
//!
//! **Holographic RG Flow:**
//!   Radial direction z in AdS = energy scale mu in CFT.
//!   z -> 0 (boundary) = UV, z -> infinity (interior) = IR.
//!   c-theorem: c(z) is monotonically decreasing from UV to IR.
//!
//! **Hawking-Page Transition:**
//!   Thermal AdS <-> AdS-Schwarzschild black hole at T = T_HP.
//!   Dual to confinement/deconfinement transition in gauge theory.
//!
//! ## Composition from Tower
//!
//! - L069: AdS/CFT basics (holographic dictionary)
//! - L065: CFT (conformal correlators, c-theorem)
//! - L059_1: Feynman-QED (Witten diagrams as bulk Feynman rules)

use std::f64::consts::PI;

// ============================================================================
// Witten Diagram Propagators
// ============================================================================

/// Bulk-to-boundary propagator in Poincare AdS_{d+1}.
///
/// K_Delta(z, x_parallel; x'_parallel) = c_Delta * z^Delta / (z^2 + |x - x'|^2)^Delta
///
/// where z is the radial (holographic) coordinate, Delta is the conformal
/// dimension of the boundary operator, and c_Delta is a normalization.
///
/// z -> 0: K -> delta function on the boundary (source for operator O_Delta).
pub fn bulk_to_boundary_propagator(z: f64, x_dist_sq: f64, delta: f64, _d: u32) -> f64 {
    if z <= 0.0 {
        return 0.0;
    }
    // Normalization: c_Delta = Gamma(Delta) / (pi^{d/2} * Gamma(Delta - d/2))
    // For simplicity, we compute the un-normalized propagator
    let denominator = z * z + x_dist_sq;
    if denominator <= 0.0 {
        return f64::INFINITY;
    }
    z.powf(delta) / denominator.powf(delta)
}

/// Check bulk-to-boundary propagator normalizability.
///
/// The propagator is normalizable (falls off as z -> infinity) when Delta > d/2.
/// The non-normalizable mode (source) has scaling z^{d-Delta}.
pub fn is_normalizable(delta: f64, d: u32) -> bool {
    delta > d as f64 / 2.0
}

// ============================================================================
// CFT Correlation Functions from AdS/CFT
// ============================================================================

/// Two-point function of a scalar operator with dimension Delta in d-dim CFT:
///
/// <O(x) O(0)> = c_Delta / |x|^{2*Delta}
///
/// This is fixed by conformal symmetry up to the normalization c_Delta.
pub fn two_point_function(x_dist_sq: f64, delta: f64) -> f64 {
    if x_dist_sq <= 0.0 {
        return f64::INFINITY;
    }
    1.0 / x_dist_sq.powf(delta)
}

/// Check conformal covariance of two-point function:
///
/// Under x -> lambda*x: <O(lambda*x) O(0)> = lambda^{-2*Delta} * <O(x) O(0)>
pub fn two_point_covariance_check(delta: f64, lambda: f64, x_dist_sq: f64) -> f64 {
    let original = two_point_function(x_dist_sq, delta);
    let scaled = two_point_function(lambda * lambda * x_dist_sq, delta);
    let expected = lambda.powf(-2.0 * delta) * original;
    (scaled - expected).abs()
}

/// Three-point function structure (fixed by conformal symmetry):
///
/// <O_1(x_1) O_2(x_2) O_3(x_3)> = C_{123} / (|x_12|^a * |x_23|^b * |x_13|^c)
///
/// where a = Delta_1 + Delta_2 - Delta_3, etc.
pub fn three_point_exponents(delta_1: f64, delta_2: f64, delta_3: f64) -> (f64, f64, f64) {
    let a = delta_1 + delta_2 - delta_3;
    let b = delta_2 + delta_3 - delta_1;
    let c = delta_1 + delta_3 - delta_2;
    (a, b, c)
}

// ============================================================================
// 't Hooft Large-N Expansion
// ============================================================================

/// 't Hooft coupling: lambda = g^2 * N.
///
/// In the large-N limit, we keep lambda fixed while N -> infinity.
/// The bulk string coupling g_s ~ 1/N, so large N = classical gravity.
pub fn thooft_coupling(g_squared: f64, n: u32) -> f64 {
    g_squared * n as f64
}

/// Genus expansion: amplitude of a genus-g diagram ~ N^{2-2g}.
///
/// g=0 (sphere/planar): N^2 — dominant
/// g=1 (torus): N^0 = 1 — suppressed by 1/N^2
/// g=2 (genus-2): N^{-2} — further suppressed
pub fn genus_suppression(n: u32, genus: u32) -> f64 {
    let n = n as f64;
    n.powf(2.0 - 2.0 * genus as f64)
}

/// Check planar dominance: genus-0 >> genus-1 for large N.
pub fn planar_dominance_ratio(n: u32) -> f64 {
    // Ratio of planar to torus: N^2 / N^0 = N^2
    genus_suppression(n, 0) / genus_suppression(n, 1)
}

/// Free energy in the large-N expansion:
///
/// F = N^2 * f_0(lambda) + f_1(lambda) + (1/N^2) * f_2(lambda) + ...
///
/// At leading order: F ~ N^2 (number of degrees of freedom).
pub fn free_energy_leading(n: u32, f0: f64) -> f64 {
    (n as f64).powi(2) * f0
}

// ============================================================================
// Holographic RG Flow
// ============================================================================

/// Holographic RG flow: the radial direction in AdS encodes the RG scale.
///
/// z -> 0 (boundary) = UV (high energy)
/// z -> infinity (interior) = IR (low energy)
///
/// A scalar field phi(z) with mass m satisfies:
///   Delta(Delta-d) = m^2 * L^2
///   where Delta is the UV conformal dimension.
pub fn conformal_dimension_from_mass(m_squared_l_squared: f64, d: u32) -> f64 {
    let d = d as f64;
    d / 2.0 + (d * d / 4.0 + m_squared_l_squared).sqrt()
}

/// Holographic c-theorem: in any holographic RG flow,
///   c_UV >= c_IR
///
/// The c-function is defined from the warp factor A(z) of the
/// domain wall metric: ds^2 = e^{2A(z)} dx^2 + dz^2.
/// c(z) = constant / (A'(z))^{d-1}
///
/// A''(z) <= 0 (null energy condition) implies c'(z) <= 0.
pub fn holographic_c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14
}

/// H1 obstruction: RG flow distance.
/// H1 = |c_UV - c_IR| — measures the total flow.
/// H1 = 0 at a conformal fixed point.
pub fn h1_rg_flow(c_uv: f64, c_ir: f64) -> f64 {
    (c_uv - c_ir).abs()
}

// ============================================================================
// Hawking-Page Transition
// ============================================================================

/// Hawking-Page phase transition in AdS.
///
/// Below T_HP: thermal AdS dominates (confined phase in gauge theory).
/// Above T_HP: AdS-Schwarzschild black hole dominates (deconfined phase).
///
/// For AdS_{d+1}: T_HP = (d-1) / (2*pi*L) where L is the AdS radius.
/// For AdS_5 (d=4): T_HP = 3 / (2*pi*L).
#[derive(Debug, Clone)]
pub struct HawkingPage {
    /// Boundary spacetime dimension d.
    pub d: u32,
    /// AdS radius L.
    pub ads_radius: f64,
}

impl HawkingPage {
    /// Hawking-Page temperature: T_HP = (d-1) / (2*pi*L).
    pub fn critical_temperature(&self) -> f64 {
        (self.d as f64 - 1.0) / (2.0 * PI * self.ads_radius)
    }

    /// Is the system in the deconfined (black hole) phase?
    pub fn is_deconfined(&self, temperature: f64) -> bool {
        temperature > self.critical_temperature()
    }

    /// Free energy difference: F_BH - F_thermal.
    /// Negative when T > T_HP (black hole dominates).
    /// Simplified model: Delta F ~ -(T - T_HP) for T near T_HP.
    pub fn free_energy_difference(&self, temperature: f64) -> f64 {
        -(temperature - self.critical_temperature())
    }
}

/// Black hole entropy in AdS/CFT scales as N^2 * T^{d-1}.
///
/// For AdS_5/CFT_4: S ~ N^2 * T^3 * V_3
/// This is the entropy of a deconfined N=4 SYM plasma.
pub fn black_hole_entropy_scaling(n: u32, temperature: f64, d: u32) -> f64 {
    let n = n as f64;
    n.powi(2) * temperature.powi(d as i32 - 1)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bulk_to_boundary_normalizability() {
        // In d=4 (AdS_5/CFT_4): normalizable when Delta > 2
        assert!(is_normalizable(3.0, 4));
        assert!(!is_normalizable(1.5, 4));
    }

    #[test]
    fn test_two_point_conformal_covariance() {
        let delta = 2.0;
        let lambda = 3.0;
        let x_sq = 1.0;
        let residual = two_point_covariance_check(delta, lambda, x_sq);
        assert!(
            residual < 1e-12,
            "Two-point function must be conformally covariant, residual = {}",
            residual
        );
    }

    #[test]
    fn test_thooft_large_n_limit() {
        let g_sq = 0.01;
        let n = 100;
        let lambda = thooft_coupling(g_sq, n);
        assert!((lambda - 1.0).abs() < 1e-10);

        // g_s ~ g^2 ~ lambda/N -> 0 as N -> infinity
        let g_s = lambda / n as f64;
        assert!(g_s < 0.1, "String coupling should be small at large N");
    }

    #[test]
    fn test_planar_dominance() {
        // At large N, planar diagrams dominate
        let ratio = planar_dominance_ratio(100);
        assert_eq!(ratio, 10000.0);

        let ratio_large = planar_dominance_ratio(1000);
        assert!(
            ratio_large > ratio,
            "Planar dominance should increase with N"
        );
    }

    #[test]
    fn test_holographic_c_theorem() {
        // Flow from free field (c=1) to Ising (c=0.5)
        assert!(holographic_c_theorem_satisfied(1.0, 0.5));
        // Reverse flow is forbidden
        assert!(!holographic_c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_hawking_page_positive_temperature() {
        let hp = HawkingPage {
            d: 4,
            ads_radius: 1.0,
        };
        let t_hp = hp.critical_temperature();
        assert!(t_hp > 0.0, "Hawking-Page temperature must be positive");
        // T_HP = 3/(2*pi) for d=4
        assert!((t_hp - 3.0 / (2.0 * PI)).abs() < 1e-14);
    }

    #[test]
    fn test_entropy_scales_n_squared() {
        let s_n10 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_n20 = black_hole_entropy_scaling(20, 1.0, 4);

        // S ~ N^2, so doubling N should quadruple S
        let ratio = s_n20 / s_n10;
        assert!(
            (ratio - 4.0).abs() < 1e-10,
            "Entropy should scale as N^2, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_entropy_scales_t_cubed_in_4d() {
        // For d=4 (AdS_5): S ~ T^3
        let s_t1 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_t2 = black_hole_entropy_scaling(10, 2.0, 4);

        let ratio = s_t2 / s_t1;
        assert!(
            (ratio - 8.0).abs() < 1e-10,
            "Entropy should scale as T^3 in d=4, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_h1_rg_flow_obstruction() {
        // At a fixed point: c_UV = c_IR, H1 = 0
        assert!(h1_rg_flow(1.0, 1.0) < 1e-14);
        // During flow: H1 > 0
        assert!(h1_rg_flow(1.0, 0.5) > 0.0);
    }

    #[test]
    fn test_conformal_dimension_from_mass() {
        // Massless scalar in AdS_5 (d=4): Delta = 4 (marginal operator)
        let delta = conformal_dimension_from_mass(0.0, 4);
        assert!(
            (delta - 4.0).abs() < 1e-14,
            "Massless scalar should have Delta=d={}, got {}",
            4,
            delta
        );

        // BF bound: m^2 L^2 >= -d^2/4. At BF bound: Delta = d/2
        let delta_bf = conformal_dimension_from_mass(-4.0, 4);
        assert!(
            (delta_bf - 2.0).abs() < 1e-14,
            "At BF bound Delta should be d/2=2, got {}",
            delta_bf
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_2__ads_cft_advanced.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ads_cft_advanced.rs bytes=5723 sha256=6ad8c31f18aaad890ff9c7f037119feeb867afaf48e3440f0b2aeca70aa42c53

use std::f64::consts::PI;

pub fn bulk_to_boundary_propagator(z: f64, x_dist_sq: f64, delta: f64, _d: u32) -> f64 {
    if z <= 0.0 {
        return 0.0;
    }
    let denominator = z * z + x_dist_sq;
    if denominator <= 0.0 {
        return f64::INFINITY;
    }
    z.powf(delta) / denominator.powf(delta)
}

pub fn is_normalizable(delta: f64, d: u32) -> bool {
    delta > d as f64 / 2.0
}

pub fn two_point_function(x_dist_sq: f64, delta: f64) -> f64 {
    if x_dist_sq <= 0.0 {
        return f64::INFINITY;
    }
    1.0 / x_dist_sq.powf(delta)
}

pub fn two_point_covariance_check(delta: f64, lambda: f64, x_dist_sq: f64) -> f64 {
    let original = two_point_function(x_dist_sq, delta);
    let scaled = two_point_function(lambda * lambda * x_dist_sq, delta);
    let expected = lambda.powf(-2.0 * delta) * original;
    (scaled - expected).abs()
}

pub fn three_point_exponents(delta_1: f64, delta_2: f64, delta_3: f64) -> (f64, f64, f64) {
    let a = delta_1 + delta_2 - delta_3;
    let b = delta_2 + delta_3 - delta_1;
    let c = delta_1 + delta_3 - delta_2;
    (a, b, c)
}

pub fn thooft_coupling(g_squared: f64, n: u32) -> f64 {
    g_squared * n as f64
}

pub fn genus_suppression(n: u32, genus: u32) -> f64 {
    let n = n as f64;
    n.powf(2.0 - 2.0 * genus as f64)
}

pub fn planar_dominance_ratio(n: u32) -> f64 {
    genus_suppression(n, 0) / genus_suppression(n, 1)
}

pub fn free_energy_leading(n: u32, f0: f64) -> f64 {
    (n as f64).powi(2) * f0
}

pub fn conformal_dimension_from_mass(m_squared_l_squared: f64, d: u32) -> f64 {
    let d = d as f64;
    d / 2.0 + (d * d / 4.0 + m_squared_l_squared).sqrt()
}

pub fn holographic_c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14
}

pub fn h1_rg_flow(c_uv: f64, c_ir: f64) -> f64 {
    (c_uv - c_ir).abs()
}

#[derive(Debug, Clone)]
pub struct HawkingPage {
    pub d: u32,
    pub ads_radius: f64,
}

impl HawkingPage {
    pub fn critical_temperature(&self) -> f64 {
        (self.d as f64 - 1.0) / (2.0 * PI * self.ads_radius)
    }

    pub fn is_deconfined(&self, temperature: f64) -> bool {
        temperature > self.critical_temperature()
    }

    pub fn free_energy_difference(&self, temperature: f64) -> f64 {
        -(temperature - self.critical_temperature())
    }
}

pub fn black_hole_entropy_scaling(n: u32, temperature: f64, d: u32) -> f64 {
    let n = n as f64;
    n.powi(2) * temperature.powi(d as i32 - 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bulk_to_boundary_normalizability() {
        assert!(is_normalizable(3.0, 4));
        assert!(!is_normalizable(1.5, 4));
    }

    #[test]
    fn test_two_point_conformal_covariance() {
        let delta = 2.0;
        let lambda = 3.0;
        let x_sq = 1.0;
        let residual = two_point_covariance_check(delta, lambda, x_sq);
        assert!(
            residual < 1e-12,
            "Two-point function must be conformally covariant, residual = {}",
            residual
        );
    }

    #[test]
    fn test_thooft_large_n_limit() {
        let g_sq = 0.01;
        let n = 100;
        let lambda = thooft_coupling(g_sq, n);
        assert!((lambda - 1.0).abs() < 1e-10);

        let g_s = lambda / n as f64;
        assert!(g_s < 0.1, "String coupling should be small at large N");
    }

    #[test]
    fn test_planar_dominance() {
        let ratio = planar_dominance_ratio(100);
        assert_eq!(ratio, 10000.0);

        let ratio_large = planar_dominance_ratio(1000);
        assert!(
            ratio_large > ratio,
            "Planar dominance should increase with N"
        );
    }

    #[test]
    fn test_holographic_c_theorem() {
        assert!(holographic_c_theorem_satisfied(1.0, 0.5));
        assert!(!holographic_c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_hawking_page_positive_temperature() {
        let hp = HawkingPage {
            d: 4,
            ads_radius: 1.0,
        };
        let t_hp = hp.critical_temperature();
        assert!(t_hp > 0.0, "Hawking-Page temperature must be positive");
        assert!((t_hp - 3.0 / (2.0 * PI)).abs() < 1e-14);
    }

    #[test]
    fn test_entropy_scales_n_squared() {
        let s_n10 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_n20 = black_hole_entropy_scaling(20, 1.0, 4);

        let ratio = s_n20 / s_n10;
        assert!(
            (ratio - 4.0).abs() < 1e-10,
            "Entropy should scale as N^2, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_entropy_scales_t_cubed_in_4d() {
        let s_t1 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_t2 = black_hole_entropy_scaling(10, 2.0, 4);

        let ratio = s_t2 / s_t1;
        assert!(
            (ratio - 8.0).abs() < 1e-10,
            "Entropy should scale as T^3 in d=4, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_h1_rg_flow_obstruction() {
        assert!(h1_rg_flow(1.0, 1.0) < 1e-14);
        assert!(h1_rg_flow(1.0, 0.5) > 0.0);
    }

    #[test]
    fn test_conformal_dimension_from_mass() {
        let delta = conformal_dimension_from_mass(0.0, 4);
        assert!(
            (delta - 4.0).abs() < 1e-14,
            "Massless scalar should have Delta=d={}, got {}",
            4,
            delta
        );

        let delta_bf = conformal_dimension_from_mass(-4.0, 4);
        assert!(
            (delta_bf - 2.0).abs() < 1e-14,
            "At BF bound Delta should be d/2=2, got {}",
            delta_bf
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ads_cft_advanced.rs
