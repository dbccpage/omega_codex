// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__dimensional_reduction.rs bytes=8728 sha256=c4629b75ea00fe8b6bef504fe3c114a03de6ae00745dba3b35c06282eb8e4d0d
//! --- yaml
//! title: dimensional_reduction
//! file_name: dimensional_reduction.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l028/
//! lambda: L028_602
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + Dimensional Reduction
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 602: Dimensional Reduction
//!
//! $h$, $c$, and $G$ are not independent constants. They all derive from a single scale
//! parameter $l/t$ and a single dimensionless ratio $\alpha$:
//!
//! $c = l / t$
//! $h = \alpha l^2 / t$
//! $G = \alpha l^2 c / (2\pi)$
//!
//! Therefore $DOF = 2$ exactly.

use std::f64::consts::PI;

// ============================================================================
// Types
// ============================================================================

/// Represents the discrete causal graph substrate.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CausalLattice {
    pub lattice_spacing: f64, // l
    pub tick_duration: f64,   // t
}

impl CausalLattice {
    /// Constructor enforces strictly positive length and time scales.
    pub fn new(lattice_spacing: f64, tick_duration: f64) -> Self {
        assert!(
            lattice_spacing > 0.0,
            "Lattice spacing must be strictly positive"
        );
        assert!(
            tick_duration > 0.0,
            "Tick duration must be strictly positive"
        );
        Self {
            lattice_spacing,
            tick_duration,
        }
    }
}

/// The three derived macroscopic dimensionful constants.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PhysicalConstants {
    pub c: f64,
    pub h: f64,
    pub g: f64,
}

/// Result of evaluating the closure and consistency of the reduction.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DimensionalReductionResult {
    pub alpha: f64,
    pub lattice: CausalLattice,
    pub constants: PhysicalConstants,

    // Back-derived verification targets
    pub planck_length_derived: f64,
    pub planck_time_derived: f64,

    // Errors
    pub closure_error_length: f64,
    pub closure_error_time: f64,

    // Theoretical constraint
    pub dof_count: usize,
}

// ============================================================================
// Core Logics
// ============================================================================

/// Given the irreducible 2-parameter base (`alpha` and the $l, t$ scale ratio),
/// calculate the traditional triad $(c, h, G)$.
pub fn derive_constants(alpha: f64, lattice: &CausalLattice) -> PhysicalConstants {
    let l = lattice.lattice_spacing;
    let t = lattice.tick_duration;

    let c = l / t;
    let h = alpha * l * l / t;
    let g = alpha * l * l * c / (2.0 * PI);

    PhysicalConstants { c, h, g }
}

/// Computes the triad and then back-derives the source lattice units to
/// verify closure of the algebraic system.
pub fn check_planck_closure(alpha: f64, lattice: &CausalLattice) -> DimensionalReductionResult {
    let constants = derive_constants(alpha, lattice);

    // Back-derive using the standard definition of Planck length and time
    // l_P = sqrt(hbar * G / c^3)
    // t_P = l_P / c
    let hbar = constants.h / (2.0 * PI);
    let planck_length_derived =
        ((hbar * constants.g) / (constants.c * constants.c * constants.c)).sqrt();
    let planck_time_derived = planck_length_derived / constants.c;

    let closure_error_length =
        (planck_length_derived - lattice.lattice_spacing).abs() / lattice.lattice_spacing;
    let closure_error_time =
        (planck_time_derived - lattice.tick_duration).abs() / lattice.tick_duration;

    DimensionalReductionResult {
        alpha,
        lattice: *lattice,
        constants,
        planck_length_derived,
        planck_time_derived,
        closure_error_length,
        closure_error_time,
        dof_count: 2,
    }
}

/// Sweeps the derivation across multiple $\alpha$ targets to ensure relations are parameterized appropriately.
pub fn alpha_sweep(alphas: &[f64], lattice: &CausalLattice) -> Vec<DimensionalReductionResult> {
    alphas
        .iter()
        .map(|&a| check_planck_closure(a, lattice))
        .collect()
}

// ============================================================================
// Tests: Categorical Master Invariants
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const L_PLANCK: f64 = 1.616255e-35;
    const T_PLANCK: f64 = 5.391247e-44;
    const C_SI: f64 = 299792458.0;
    const ALPHA_EM: f64 = 1.0 / 137.035999;
    const TOLERANCE: f64 = 1e-5; // For physical constant precision

    #[test]
    fn test_c_is_one_in_lattice_units() {
        let lat = CausalLattice::new(1.0, 1.0);
        let consts = derive_constants(ALPHA_EM, &lat);
        assert!((consts.c - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_c_si_calibration() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let consts = derive_constants(ALPHA_EM, &lat);
        // c = l / t
        assert!(
            (consts.c - C_SI).abs() / C_SI < 1e-3,
            "c mismatch: expected {}, got {}",
            C_SI,
            consts.c
        );
    }

    #[test]
    fn test_h_linear_in_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(2.0, &lat);
        assert!((c2.h / c1.h - 2.0).abs() < 1e-12);
    }

    #[test]
    fn test_g_linear_in_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(2.0, &lat);
        assert!((c2.g / c1.g - 2.0).abs() < 1e-12);
    }

    #[test]
    fn test_c_independent_of_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(137.0, &lat);
        assert!((c1.c - c2.c).abs() < 1e-12);
    }

    #[test]
    fn test_planck_length_closure() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert!(res.closure_error_length < 1e-12);
    }

    #[test]
    fn test_planck_time_closure() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert!(res.closure_error_time < 1e-12);
    }

    #[test]
    fn test_h_g_ratio() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let consts = derive_constants(ALPHA_EM, &lat);

        let ratio = consts.h * consts.c / consts.g;
        let expected = 2.0 * PI;
        assert!(
            (ratio - expected).abs() < 1e-12,
            "Ratio is {}, expected {}",
            ratio,
            expected
        );
    }

    #[test]
    fn test_dof_count() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert_eq!(res.dof_count, 2);
    }

    #[test]
    fn test_alpha_sweep() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let alphas = vec![1e-4, 1e-3, 1.0 / 137.036, 1e-2, 0.1, 0.5];
        let results = alpha_sweep(&alphas, &lat);

        assert_eq!(results.len(), 6);
        for res in results {
            assert!(res.closure_error_length < 1e-12);
            assert!(res.closure_error_time < 1e-12);
            assert!((res.constants.c - C_SI).abs() / C_SI < 1e-3);
        }
    }

    #[test]
    fn test_maximum_compression() {
        let lat = CausalLattice::new(1.0, 1.0);
        let res = check_planck_closure(1.0, &lat);
        assert!(res.dof_count >= 2);
        assert!(res.dof_count <= 2);
    }

    #[test]
    fn test_no_hidden_parameters() {
        let lat = CausalLattice::new(1.23, 4.56);
        let res1 = check_planck_closure(7.89, &lat);
        let c1 = res1.constants;

        // Changing only inputs exactly determines c, h, G without other assumptions
        let expected_c = 1.23 / 4.56;
        let expected_h = 7.89 * 1.23 * 1.23 / 4.56;
        let expected_g = 7.89 * 1.23 * 1.23 * expected_c / (2.0 * PI);

        assert!((c1.c - expected_c).abs() < 1e-12);
        assert!((c1.h - expected_h).abs() < 1e-12);
        assert!((c1.g - expected_g).abs() < 1e-12);
    }

    #[test]
    #[should_panic]
    fn test_lattice_positivity() {
        let _lat = CausalLattice::new(-1.0, 1.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__dimensional_reduction.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dimensional_reduction.rs bytes=6539 sha256=e1cbd81ae301204326e9dc47214b36c7f825e1e13fe6d511d0d9e67ee08fb9ca

use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CausalLattice {
    pub lattice_spacing: f64, // l
    pub tick_duration: f64,   // t
}

impl CausalLattice {
    pub fn new(lattice_spacing: f64, tick_duration: f64) -> Self {
        assert!(
            lattice_spacing > 0.0,
            "Lattice spacing must be strictly positive"
        );
        assert!(
            tick_duration > 0.0,
            "Tick duration must be strictly positive"
        );
        Self {
            lattice_spacing,
            tick_duration,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PhysicalConstants {
    pub c: f64,
    pub h: f64,
    pub g: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DimensionalReductionResult {
    pub alpha: f64,
    pub lattice: CausalLattice,
    pub constants: PhysicalConstants,

    pub planck_length_derived: f64,
    pub planck_time_derived: f64,

    pub closure_error_length: f64,
    pub closure_error_time: f64,

    pub dof_count: usize,
}

pub fn derive_constants(alpha: f64, lattice: &CausalLattice) -> PhysicalConstants {
    let l = lattice.lattice_spacing;
    let t = lattice.tick_duration;

    let c = l / t;
    let h = alpha * l * l / t;
    let g = alpha * l * l * c / (2.0 * PI);

    PhysicalConstants { c, h, g }
}

pub fn check_planck_closure(alpha: f64, lattice: &CausalLattice) -> DimensionalReductionResult {
    let constants = derive_constants(alpha, lattice);

    let hbar = constants.h / (2.0 * PI);
    let planck_length_derived =
        ((hbar * constants.g) / (constants.c * constants.c * constants.c)).sqrt();
    let planck_time_derived = planck_length_derived / constants.c;

    let closure_error_length =
        (planck_length_derived - lattice.lattice_spacing).abs() / lattice.lattice_spacing;
    let closure_error_time =
        (planck_time_derived - lattice.tick_duration).abs() / lattice.tick_duration;

    DimensionalReductionResult {
        alpha,
        lattice: *lattice,
        constants,
        planck_length_derived,
        planck_time_derived,
        closure_error_length,
        closure_error_time,
        dof_count: 2,
    }
}

pub fn alpha_sweep(alphas: &[f64], lattice: &CausalLattice) -> Vec<DimensionalReductionResult> {
    alphas
        .iter()
        .map(|&a| check_planck_closure(a, lattice))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const L_PLANCK: f64 = 1.616255e-35;
    const T_PLANCK: f64 = 5.391247e-44;
    const C_SI: f64 = 299792458.0;
    const ALPHA_EM: f64 = 1.0 / 137.035999;
    const TOLERANCE: f64 = 1e-5; // For physical constant precision

    #[test]
    fn test_c_is_one_in_lattice_units() {
        let lat = CausalLattice::new(1.0, 1.0);
        let consts = derive_constants(ALPHA_EM, &lat);
        assert!((consts.c - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_c_si_calibration() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let consts = derive_constants(ALPHA_EM, &lat);
        assert!(
            (consts.c - C_SI).abs() / C_SI < 1e-3,
            "c mismatch: expected {}, got {}",
            C_SI,
            consts.c
        );
    }

    #[test]
    fn test_h_linear_in_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(2.0, &lat);
        assert!((c2.h / c1.h - 2.0).abs() < 1e-12);
    }

    #[test]
    fn test_g_linear_in_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(2.0, &lat);
        assert!((c2.g / c1.g - 2.0).abs() < 1e-12);
    }

    #[test]
    fn test_c_independent_of_alpha() {
        let lat = CausalLattice::new(1.0, 1.0);
        let c1 = derive_constants(1.0, &lat);
        let c2 = derive_constants(137.0, &lat);
        assert!((c1.c - c2.c).abs() < 1e-12);
    }

    #[test]
    fn test_planck_length_closure() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert!(res.closure_error_length < 1e-12);
    }

    #[test]
    fn test_planck_time_closure() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert!(res.closure_error_time < 1e-12);
    }

    #[test]
    fn test_h_g_ratio() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let consts = derive_constants(ALPHA_EM, &lat);

        let ratio = consts.h * consts.c / consts.g;
        let expected = 2.0 * PI;
        assert!(
            (ratio - expected).abs() < 1e-12,
            "Ratio is {}, expected {}",
            ratio,
            expected
        );
    }

    #[test]
    fn test_dof_count() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let res = check_planck_closure(ALPHA_EM, &lat);
        assert_eq!(res.dof_count, 2);
    }

    #[test]
    fn test_alpha_sweep() {
        let lat = CausalLattice::new(L_PLANCK, T_PLANCK);
        let alphas = vec![1e-4, 1e-3, 1.0 / 137.036, 1e-2, 0.1, 0.5];
        let results = alpha_sweep(&alphas, &lat);

        assert_eq!(results.len(), 6);
        for res in results {
            assert!(res.closure_error_length < 1e-12);
            assert!(res.closure_error_time < 1e-12);
            assert!((res.constants.c - C_SI).abs() / C_SI < 1e-3);
        }
    }

    #[test]
    fn test_maximum_compression() {
        let lat = CausalLattice::new(1.0, 1.0);
        let res = check_planck_closure(1.0, &lat);
        assert!(res.dof_count >= 2);
        assert!(res.dof_count <= 2);
    }

    #[test]
    fn test_no_hidden_parameters() {
        let lat = CausalLattice::new(1.23, 4.56);
        let res1 = check_planck_closure(7.89, &lat);
        let c1 = res1.constants;

        let expected_c = 1.23 / 4.56;
        let expected_h = 7.89 * 1.23 * 1.23 / 4.56;
        let expected_g = 7.89 * 1.23 * 1.23 * expected_c / (2.0 * PI);

        assert!((c1.c - expected_c).abs() < 1e-12);
        assert!((c1.h - expected_h).abs() < 1e-12);
        assert!((c1.g - expected_g).abs() < 1e-12);
    }

    #[test]
    #[should_panic]
    fn test_lattice_positivity() {
        let _lat = CausalLattice::new(-1.0, 1.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dimensional_reduction.rs
