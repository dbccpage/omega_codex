// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iii_particles_gravity.rs bytes=9486 sha256=0ab0a30425be78c076bcb1fa6fda35585eca5c03beea585a77f34e029f531991
//! --- yaml
//! title: vol_iii_particles_gravity
//! file_name: vol_iii_particles_gravity.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l040/vol_iii_particles_gravity.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Particles & Gravity Morphisms (Vol III)
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Volume III — Particles & Gravity (Problem Morphisms)
//!
//! This module contains ONLY morphisms for AIMO problem seed generation
//! that are NOT already canonical in the Tower.
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **Schwarzschild metric, Christoffel, Riemann, Ricci, Einstein tensor**
//!   → `l055/einstein_field.rs` (827 lines, full GR stack with tests)
//! - **Anomaly cancellation / gauge presheaf**
//!   → `l421_computational_sm_derivation/anomalon_selection_engine.rs`
//!   → `l068/string_theory.rs`
//! - **Shannon / von Neumann entropy** → `l015/entropy.rs`, `l097/sbe/density_matrix.rs`
//! - **Euler characteristic** → `l425_euler_stratum_invariance/stratum_invariance.rs`
//!
//! ## What IS new in this file:
//! - Quark model hadron construction (P-III-001)
//! - Neutrino oscillation probability (P-III-007)
//! - QCD running coupling at one loop (P-III-008)
//! - Weinberg angle from electroweak parameters (P-III-013)
//! - Gravitational lensing deflection (P-III-026)
//! - Hawking temperature and BH thermodynamics (P-III-033/034)
//! - Planck scale dimensional analysis (P-III-036)

use std::f64::consts::PI;

// ============================================================================
// Module-root types: ONLY those not in canonical tower modules
// ============================================================================

/// Quark flavor with fractional electric charge.
#[derive(Debug, Clone, PartialEq)]
pub enum QuarkFlavor {
    Up,
    Down,
    Strange,
    Charm,
    Bottom,
    Top,
}

/// Baryon or meson composite.
#[derive(Debug, Clone)]
pub struct Hadron {
    pub name: &'static str,
    pub quarks: Vec<QuarkFlavor>,
    pub electric_charge: f64,
    pub baryon_number: f64,
}

/// Neutrino oscillation parameters.
#[derive(Debug, Clone)]
pub struct NeutrinoOscillation {
    pub mixing_angle: f64,
    pub delta_m_squared: f64,
    pub energy_ev: f64,
    pub oscillation_length_m: f64,
}

/// Gravitational lensing result.
#[derive(Debug, Clone)]
pub struct LensingResult {
    pub deflection_angle_rad: f64,
    pub deflection_angle_arcsec: f64,
}

/// Hawking radiation parameters.
#[derive(Debug, Clone)]
pub struct HawkingRadiation {
    pub mass_kg: f64,
    pub temperature_k: f64,
    pub entropy_bits: f64,
    pub evaporation_time_s: f64,
}

/// Planck scale constants.
#[derive(Debug, Clone)]
pub struct PlanckScale {
    pub mass_kg: f64,
    pub length_m: f64,
    pub time_s: f64,
    pub energy_gev: f64,
}

/// Running coupling result.
#[derive(Debug, Clone)]
pub struct RunningCoupling {
    pub alpha_at_q: f64,
    pub q_gev: f64,
    pub n_flavors: usize,
    pub is_asymptotically_free: bool,
}

/// Weinberg angle measurement.
#[derive(Debug, Clone)]
pub struct WeinbergAngle {
    pub sin2_theta_w: f64,
    pub m_w_gev: f64,
    pub m_z_gev: f64,
    pub ratio_mw_mz: f64,
}

// ============================================================================
// Physical constants (SI)
// ============================================================================

const G: f64 = 6.674e-11;
const C: f64 = 2.998e8;
const HBAR: f64 = 1.055e-34;
const K_B: f64 = 1.381e-23;

// ============================================================================
// P-III-001: Quark Content and Electric Charge
// ============================================================================

/// Maps quark flavor to its fractional electric charge.
pub fn quark_charge(flavor: &QuarkFlavor) -> f64 {
    match flavor {
        QuarkFlavor::Up | QuarkFlavor::Charm | QuarkFlavor::Top => 2.0 / 3.0,
        QuarkFlavor::Down | QuarkFlavor::Strange | QuarkFlavor::Bottom => -1.0 / 3.0,
    }
}

/// Constructs a hadron from its quark content, computing charge and baryon number.
pub fn construct_hadron(name: &'static str, quarks: Vec<QuarkFlavor>) -> Hadron {
    let electric_charge: f64 = quarks.iter().map(quark_charge).sum();
    let baryon_number = quarks.len() as f64 / 3.0;
    Hadron {
        name,
        quarks,
        electric_charge,
        baryon_number,
    }
}

/// The proton: uud → Q = +1, B = 1.
pub fn proton() -> Hadron {
    construct_hadron(
        "proton",
        vec![QuarkFlavor::Up, QuarkFlavor::Up, QuarkFlavor::Down],
    )
}

/// The neutron: udd → Q = 0, B = 1.
pub fn neutron() -> Hadron {
    construct_hadron(
        "neutron",
        vec![QuarkFlavor::Up, QuarkFlavor::Down, QuarkFlavor::Down],
    )
}

// ============================================================================
// P-III-007: Neutrino Oscillations
// ============================================================================

/// Computes two-flavor oscillation parameters and oscillation length.
pub fn neutrino_oscillation(
    mixing_angle_deg: f64,
    delta_m_sq_ev2: f64,
    energy_mev: f64,
) -> NeutrinoOscillation {
    let theta = mixing_angle_deg * PI / 180.0;
    let energy_ev = energy_mev * 1.0e6;
    // L_osc ≈ 2.48 * E(MeV) / Δm²(eV²) meters
    let oscillation_length_m = 2.48 * energy_mev / delta_m_sq_ev2;
    NeutrinoOscillation {
        mixing_angle: theta,
        delta_m_squared: delta_m_sq_ev2,
        energy_ev,
        oscillation_length_m,
    }
}

/// P(ν_e → ν_μ) = sin²(2θ) sin²(1.27 Δm²L / E).
pub fn oscillation_probability(osc: &NeutrinoOscillation, baseline_m: f64) -> f64 {
    let sin2_2theta = (2.0 * osc.mixing_angle).sin().powi(2);
    let phase = 1.27 * osc.delta_m_squared * baseline_m / (osc.energy_ev / 1.0e6);
    sin2_2theta * phase.sin().powi(2)
}

// ============================================================================
// P-III-008: Running Coupling in QCD
// ============================================================================

/// One-loop running of α_s(Q) from α_s(Q₀).
pub fn qcd_running_coupling(
    alpha_s_q0: f64,
    q0_gev: f64,
    q_gev: f64,
    n_flavors: usize,
) -> RunningCoupling {
    let b0 = 11.0 - 2.0 * n_flavors as f64 / 3.0;
    let alpha_inv = 1.0 / alpha_s_q0 + b0 / (2.0 * PI) * (q_gev / q0_gev).ln();
    RunningCoupling {
        alpha_at_q: 1.0 / alpha_inv,
        q_gev,
        n_flavors,
        is_asymptotically_free: b0 > 0.0,
    }
}

// ============================================================================
// P-III-013: Weinberg Angle
// ============================================================================

/// Derives W/Z mass ratio and sin²θ_W from SU(2)×U(1) couplings.
pub fn weinberg_angle(v_gev: f64, g: f64, g_prime: f64) -> WeinbergAngle {
    let m_w = g * v_gev / 2.0;
    let m_z = (g * g + g_prime * g_prime).sqrt() * v_gev / 2.0;
    let sin2_theta_w = g_prime * g_prime / (g * g + g_prime * g_prime);
    WeinbergAngle {
        sin2_theta_w,
        m_w_gev: m_w,
        m_z_gev: m_z,
        ratio_mw_mz: m_w / m_z,
    }
}

// ============================================================================
// P-III-026: Gravitational Lensing (l055 has Schwarzschild but no lensing formula)
// ============================================================================

/// Deflection angle α = 4GM/(bc²) for light passing mass M at impact parameter b.
pub fn gravitational_deflection(mass_kg: f64, impact_parameter_m: f64) -> LensingResult {
    let alpha_rad = 4.0 * G * mass_kg / (impact_parameter_m * C * C);
    LensingResult {
        deflection_angle_rad: alpha_rad,
        deflection_angle_arcsec: alpha_rad * 206265.0,
    }
}

// ============================================================================
// P-III-033/034: Hawking Temperature & Bekenstein-Hawking Entropy
// ============================================================================

/// Computes Hawking temperature, BH entropy, and evaporation timescale.
pub fn hawking_radiation(mass_kg: f64) -> HawkingRadiation {
    let temp = HBAR * C * C * C / (8.0 * PI * G * mass_kg * K_B);
    let r_s = 2.0 * G * mass_kg / (C * C);
    let area = 4.0 * PI * r_s * r_s;
    let l_p_sq = HBAR * G / (C * C * C);
    let entropy_nats = area / (4.0 * l_p_sq);
    let t_evap = 5120.0 * PI * G * G * mass_kg.powi(3) / (HBAR * C.powi(4));
    HawkingRadiation {
        mass_kg,
        temperature_k: temp,
        entropy_bits: entropy_nats / 2.0_f64.ln(),
        evaporation_time_s: t_evap,
    }
}

// ============================================================================
// P-III-036: Planck Scale Dimensional Analysis
// ============================================================================

/// Derives all Planck-scale quantities from G, ℏ, c.
pub fn planck_scale() -> PlanckScale {
    let m_p = (HBAR * C / G).sqrt();
    let l_p = (HBAR * G / (C * C * C)).sqrt();
    let t_p = l_p / C;
    let e_p_gev = m_p * C * C / 1.602e-10;
    PlanckScale {
        mass_kg: m_p,
        length_m: l_p,
        time_s: t_p,
        energy_gev: e_p_gev,
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iii_particles_gravity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vol_iii_particles_gravity.rs bytes=4992 sha256=cf3cdf27d4f59e6904fda93132ead345c33ea9f63922aa809bf2f1559e595da3

use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub enum QuarkFlavor {
    Up,
    Down,
    Strange,
    Charm,
    Bottom,
    Top,
}

#[derive(Debug, Clone)]
pub struct Hadron {
    pub name: &'static str,
    pub quarks: Vec<QuarkFlavor>,
    pub electric_charge: f64,
    pub baryon_number: f64,
}

#[derive(Debug, Clone)]
pub struct NeutrinoOscillation {
    pub mixing_angle: f64,
    pub delta_m_squared: f64,
    pub energy_ev: f64,
    pub oscillation_length_m: f64,
}

#[derive(Debug, Clone)]
pub struct LensingResult {
    pub deflection_angle_rad: f64,
    pub deflection_angle_arcsec: f64,
}

#[derive(Debug, Clone)]
pub struct HawkingRadiation {
    pub mass_kg: f64,
    pub temperature_k: f64,
    pub entropy_bits: f64,
    pub evaporation_time_s: f64,
}

#[derive(Debug, Clone)]
pub struct PlanckScale {
    pub mass_kg: f64,
    pub length_m: f64,
    pub time_s: f64,
    pub energy_gev: f64,
}

#[derive(Debug, Clone)]
pub struct RunningCoupling {
    pub alpha_at_q: f64,
    pub q_gev: f64,
    pub n_flavors: usize,
    pub is_asymptotically_free: bool,
}

#[derive(Debug, Clone)]
pub struct WeinbergAngle {
    pub sin2_theta_w: f64,
    pub m_w_gev: f64,
    pub m_z_gev: f64,
    pub ratio_mw_mz: f64,
}

const G: f64 = 6.674e-11;
const C: f64 = 2.998e8;
const HBAR: f64 = 1.055e-34;
const K_B: f64 = 1.381e-23;

pub fn quark_charge(flavor: &QuarkFlavor) -> f64 {
    match flavor {
        QuarkFlavor::Up | QuarkFlavor::Charm | QuarkFlavor::Top => 2.0 / 3.0,
        QuarkFlavor::Down | QuarkFlavor::Strange | QuarkFlavor::Bottom => -1.0 / 3.0,
    }
}

pub fn construct_hadron(name: &'static str, quarks: Vec<QuarkFlavor>) -> Hadron {
    let electric_charge: f64 = quarks.iter().map(quark_charge).sum();
    let baryon_number = quarks.len() as f64 / 3.0;
    Hadron {
        name,
        quarks,
        electric_charge,
        baryon_number,
    }
}

pub fn proton() -> Hadron {
    construct_hadron(
        "proton",
        vec![QuarkFlavor::Up, QuarkFlavor::Up, QuarkFlavor::Down],
    )
}

pub fn neutron() -> Hadron {
    construct_hadron(
        "neutron",
        vec![QuarkFlavor::Up, QuarkFlavor::Down, QuarkFlavor::Down],
    )
}

pub fn neutrino_oscillation(
    mixing_angle_deg: f64,
    delta_m_sq_ev2: f64,
    energy_mev: f64,
) -> NeutrinoOscillation {
    let theta = mixing_angle_deg * PI / 180.0;
    let energy_ev = energy_mev * 1.0e6;
    let oscillation_length_m = 2.48 * energy_mev / delta_m_sq_ev2;
    NeutrinoOscillation {
        mixing_angle: theta,
        delta_m_squared: delta_m_sq_ev2,
        energy_ev,
        oscillation_length_m,
    }
}

pub fn oscillation_probability(osc: &NeutrinoOscillation, baseline_m: f64) -> f64 {
    let sin2_2theta = (2.0 * osc.mixing_angle).sin().powi(2);
    let phase = 1.27 * osc.delta_m_squared * baseline_m / (osc.energy_ev / 1.0e6);
    sin2_2theta * phase.sin().powi(2)
}

pub fn qcd_running_coupling(
    alpha_s_q0: f64,
    q0_gev: f64,
    q_gev: f64,
    n_flavors: usize,
) -> RunningCoupling {
    let b0 = 11.0 - 2.0 * n_flavors as f64 / 3.0;
    let alpha_inv = 1.0 / alpha_s_q0 + b0 / (2.0 * PI) * (q_gev / q0_gev).ln();
    RunningCoupling {
        alpha_at_q: 1.0 / alpha_inv,
        q_gev,
        n_flavors,
        is_asymptotically_free: b0 > 0.0,
    }
}

pub fn weinberg_angle(v_gev: f64, g: f64, g_prime: f64) -> WeinbergAngle {
    let m_w = g * v_gev / 2.0;
    let m_z = (g * g + g_prime * g_prime).sqrt() * v_gev / 2.0;
    let sin2_theta_w = g_prime * g_prime / (g * g + g_prime * g_prime);
    WeinbergAngle {
        sin2_theta_w,
        m_w_gev: m_w,
        m_z_gev: m_z,
        ratio_mw_mz: m_w / m_z,
    }
}

pub fn gravitational_deflection(mass_kg: f64, impact_parameter_m: f64) -> LensingResult {
    let alpha_rad = 4.0 * G * mass_kg / (impact_parameter_m * C * C);
    LensingResult {
        deflection_angle_rad: alpha_rad,
        deflection_angle_arcsec: alpha_rad * 206265.0,
    }
}

pub fn hawking_radiation(mass_kg: f64) -> HawkingRadiation {
    let temp = HBAR * C * C * C / (8.0 * PI * G * mass_kg * K_B);
    let r_s = 2.0 * G * mass_kg / (C * C);
    let area = 4.0 * PI * r_s * r_s;
    let l_p_sq = HBAR * G / (C * C * C);
    let entropy_nats = area / (4.0 * l_p_sq);
    let t_evap = 5120.0 * PI * G * G * mass_kg.powi(3) / (HBAR * C.powi(4));
    HawkingRadiation {
        mass_kg,
        temperature_k: temp,
        entropy_bits: entropy_nats / 2.0_f64.ln(),
        evaporation_time_s: t_evap,
    }
}

pub fn planck_scale() -> PlanckScale {
    let m_p = (HBAR * C / G).sqrt();
    let l_p = (HBAR * G / (C * C * C)).sqrt();
    let t_p = l_p / C;
    let e_p_gev = m_p * C * C / 1.602e-10;
    PlanckScale {
        mass_kg: m_p,
        length_m: l_p,
        time_s: t_p,
        energy_gev: e_p_gev,
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vol_iii_particles_gravity.rs
