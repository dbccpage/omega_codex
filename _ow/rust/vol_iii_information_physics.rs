// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iii_information_physics.rs bytes=8406 sha256=15f7360759b6351afa8f5efb8962ef0bb9e2301fbc99587a32ddc68a7eb3e274
//! --- yaml
//! title: vol_iii_information_physics
//! file_name: vol_iii_information_physics.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l040/vol_iii_information_physics.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Information & Physics Morphisms (Vol III Unit 4)
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Volume III Unit 4 — Information & Physics (Problem Morphisms)
//!
//! This module contains ONLY morphisms for AIMO problem seed generation
//! that are NOT already canonical in the Tower.
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **Shannon, Rényi, KL, JS entropy** → `l015/entropy.rs`
//! - **Von Neumann entropy, purity, Bloch** → `l097/sbe/density_matrix.rs`
//! - **Density matrices, fidelity, channels** → `l097/quantum_density.rs`
//! - **Entropy production** → `l359/entropy_production.rs`
//! - **Quip entropy** → `l097/quip/entropy.rs`
//!
//! ## What IS new in this file:
//! - Landauer erasure bound (P-III-051)
//! - Depolarizing channel Bloch shrinkage (P-III-054)
//! - CV teleportation fidelity (P-III-059)
//! - Ergotropy / work extraction (P-III-062)
//! - Ryu-Takayanagi entropy formula (P-III-073)
//! - MSS scrambling bound (P-III-078)
//! - Topological entanglement entropy (P-III-065)
//! - Erasure channel capacity (P-III-076)

use std::f64::consts::PI;

// ============================================================================
// Module-root types: ONLY those not in canonical tower modules
// ============================================================================

/// Landauer erasure energy bound.
#[derive(Debug, Clone)]
pub struct LandauerBound {
    pub bits_erased: f64,
    pub temperature_k: f64,
    pub min_heat_joules: f64,
}

/// Depolarizing channel output.
#[derive(Debug, Clone)]
pub struct DepolarizingChannelOutput {
    pub noise_parameter: f64,
    pub output_bloch_vector: [f64; 3],
    pub is_entanglement_breaking: bool,
}

/// Quantum channel capacity.
#[derive(Debug, Clone)]
pub struct ChannelCapacity {
    pub classical_capacity: f64,
    pub quantum_capacity: f64,
}

/// OTOC scrambling diagnostic.
#[derive(Debug, Clone)]
pub struct ScramblingDiagnostic {
    pub lyapunov_exponent: f64,
    pub scrambling_time: f64,
    pub mss_bound: f64,
    pub saturates_bound: bool,
}

/// Ryu-Takayanagi entanglement surface.
#[derive(Debug, Clone)]
pub struct RyuTakayanagi {
    pub minimal_surface_area: f64,
    pub newton_constant: f64,
    pub boundary_entropy: f64,
}

/// Teleportation fidelity for continuous variables.
#[derive(Debug, Clone)]
pub struct TeleportationFidelity {
    pub squeezing_parameter: f64,
    pub fidelity: f64,
    pub exceeds_classical: bool,
}

/// Ergotropy (maximum extractable work).
#[derive(Debug, Clone)]
pub struct Ergotropy {
    pub extractable_work: f64,
    pub is_passive: bool,
}

// ============================================================================
// Physical constants (SI)
// ============================================================================

const K_B: f64 = 1.381e-23;
const HBAR: f64 = 1.055e-34;

// ============================================================================
// P-III-051: Landauer's Principle
// ============================================================================

/// Minimum heat dissipated erasing `bits` at temperature T: Q ≥ k_B T ln(2) × bits.
pub fn landauer_bound(bits_erased: f64, temperature_k: f64) -> LandauerBound {
    LandauerBound {
        bits_erased,
        temperature_k,
        min_heat_joules: K_B * temperature_k * 2.0_f64.ln() * bits_erased,
    }
}

// ============================================================================
// P-III-054: Depolarizing Channel (Bloch shrinkage)
// ============================================================================

/// E(ρ) = (1-p)ρ + (p/3)(XρX + YρY + ZρZ) shrinks Bloch vector by (1-4p/3).
/// Entanglement-breaking when p ≥ 3/4.
pub fn depolarizing_channel(bloch_in: &[f64; 3], p: f64) -> DepolarizingChannelOutput {
    let shrink = 1.0 - 4.0 * p / 3.0;
    DepolarizingChannelOutput {
        noise_parameter: p,
        output_bloch_vector: [
            bloch_in[0] * shrink,
            bloch_in[1] * shrink,
            bloch_in[2] * shrink,
        ],
        is_entanglement_breaking: p >= 0.75,
    }
}

// ============================================================================
// P-III-059: CV Teleportation Fidelity
// ============================================================================

/// F = 1/(1 + e^{-2r}) for continuous-variable teleportation.
pub fn cv_teleportation_fidelity(squeezing_r: f64) -> TeleportationFidelity {
    let fidelity = 1.0 / (1.0 + (-2.0 * squeezing_r).exp());
    TeleportationFidelity {
        squeezing_parameter: squeezing_r,
        fidelity,
        exceeds_classical: fidelity > 0.5,
    }
}

// ============================================================================
// P-III-062: Ergotropy (Quantum Thermodynamics)
// ============================================================================

/// W = Tr(ρH) - Σ r_i E_i where r_i↓ and E_i↑.
pub fn ergotropy(state_eigenvalues: &[f64], energy_levels: &[f64]) -> Ergotropy {
    let sorted_r = {
        let mut v = state_eigenvalues.to_vec();
        v.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        v
    };
    let sorted_e = {
        let mut v = energy_levels.to_vec();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        v
    };

    let current_energy: f64 = state_eigenvalues
        .iter()
        .zip(energy_levels.iter())
        .map(|(r, e)| r * e)
        .sum();

    let passive_energy: f64 = sorted_r
        .iter()
        .zip(sorted_e.iter())
        .map(|(r, e)| r * e)
        .sum();

    let work = current_energy - passive_energy;
    Ergotropy {
        extractable_work: work.max(0.0),
        is_passive: work.abs() < 1e-12,
    }
}

// ============================================================================
// P-III-073: Ryu-Takayanagi Formula
// ============================================================================

/// S(A) = Area(γ_A) / (4 G_N).
pub fn ryu_takayanagi_entropy(minimal_area: f64, newton_constant: f64) -> RyuTakayanagi {
    RyuTakayanagi {
        minimal_surface_area: minimal_area,
        newton_constant,
        boundary_entropy: minimal_area / (4.0 * newton_constant),
    }
}

// ============================================================================
// P-III-076: Quantum Channel Capacity (Erasure Channel)
// ============================================================================

/// Q = max(0, 1 - 2p) for the quantum erasure channel.
pub fn erasure_channel_capacity(erasure_prob: f64) -> ChannelCapacity {
    ChannelCapacity {
        classical_capacity: 1.0 - erasure_prob,
        quantum_capacity: (1.0 - 2.0 * erasure_prob).max(0.0),
    }
}

// ============================================================================
// P-III-078: Scrambling & MSS Bound
// ============================================================================

/// Checks Maldacena-Shenker-Stanford bound: λ_L ≤ 2πk_BT/ℏ.
pub fn scrambling_diagnostic(
    lyapunov_exponent: f64,
    temperature_k: f64,
    system_dof: f64,
) -> ScramblingDiagnostic {
    let mss_bound = 2.0 * PI * K_B * temperature_k / HBAR;
    let scrambling_time = system_dof.ln() / lyapunov_exponent;
    ScramblingDiagnostic {
        lyapunov_exponent,
        scrambling_time,
        mss_bound,
        saturates_bound: (lyapunov_exponent - mss_bound).abs() / mss_bound < 0.01,
    }
}

// ============================================================================
// P-III-065: Topological Entanglement Entropy
// ============================================================================

/// γ = ln(D) where D = √(Σ d_a²), the total quantum dimension.
pub fn topological_entanglement_entropy(quantum_dimensions: &[f64]) -> f64 {
    let d_total_sq: f64 = quantum_dimensions.iter().map(|d| d * d).sum();
    d_total_sq.sqrt().ln()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iii_information_physics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vol_iii_information_physics.rs bytes=4079 sha256=014dc1a9c16c241cde4e5f3efc0a193f97dd541347ef220ff6b2ff1ecd5b0e1a

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct LandauerBound {
    pub bits_erased: f64,
    pub temperature_k: f64,
    pub min_heat_joules: f64,
}

#[derive(Debug, Clone)]
pub struct DepolarizingChannelOutput {
    pub noise_parameter: f64,
    pub output_bloch_vector: [f64; 3],
    pub is_entanglement_breaking: bool,
}

#[derive(Debug, Clone)]
pub struct ChannelCapacity {
    pub classical_capacity: f64,
    pub quantum_capacity: f64,
}

#[derive(Debug, Clone)]
pub struct ScramblingDiagnostic {
    pub lyapunov_exponent: f64,
    pub scrambling_time: f64,
    pub mss_bound: f64,
    pub saturates_bound: bool,
}

#[derive(Debug, Clone)]
pub struct RyuTakayanagi {
    pub minimal_surface_area: f64,
    pub newton_constant: f64,
    pub boundary_entropy: f64,
}

#[derive(Debug, Clone)]
pub struct TeleportationFidelity {
    pub squeezing_parameter: f64,
    pub fidelity: f64,
    pub exceeds_classical: bool,
}

#[derive(Debug, Clone)]
pub struct Ergotropy {
    pub extractable_work: f64,
    pub is_passive: bool,
}

const K_B: f64 = 1.381e-23;
const HBAR: f64 = 1.055e-34;

pub fn landauer_bound(bits_erased: f64, temperature_k: f64) -> LandauerBound {
    LandauerBound {
        bits_erased,
        temperature_k,
        min_heat_joules: K_B * temperature_k * 2.0_f64.ln() * bits_erased,
    }
}

pub fn depolarizing_channel(bloch_in: &[f64; 3], p: f64) -> DepolarizingChannelOutput {
    let shrink = 1.0 - 4.0 * p / 3.0;
    DepolarizingChannelOutput {
        noise_parameter: p,
        output_bloch_vector: [
            bloch_in[0] * shrink,
            bloch_in[1] * shrink,
            bloch_in[2] * shrink,
        ],
        is_entanglement_breaking: p >= 0.75,
    }
}

pub fn cv_teleportation_fidelity(squeezing_r: f64) -> TeleportationFidelity {
    let fidelity = 1.0 / (1.0 + (-2.0 * squeezing_r).exp());
    TeleportationFidelity {
        squeezing_parameter: squeezing_r,
        fidelity,
        exceeds_classical: fidelity > 0.5,
    }
}

pub fn ergotropy(state_eigenvalues: &[f64], energy_levels: &[f64]) -> Ergotropy {
    let sorted_r = {
        let mut v = state_eigenvalues.to_vec();
        v.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        v
    };
    let sorted_e = {
        let mut v = energy_levels.to_vec();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        v
    };

    let current_energy: f64 = state_eigenvalues
        .iter()
        .zip(energy_levels.iter())
        .map(|(r, e)| r * e)
        .sum();

    let passive_energy: f64 = sorted_r
        .iter()
        .zip(sorted_e.iter())
        .map(|(r, e)| r * e)
        .sum();

    let work = current_energy - passive_energy;
    Ergotropy {
        extractable_work: work.max(0.0),
        is_passive: work.abs() < 1e-12,
    }
}

pub fn ryu_takayanagi_entropy(minimal_area: f64, newton_constant: f64) -> RyuTakayanagi {
    RyuTakayanagi {
        minimal_surface_area: minimal_area,
        newton_constant,
        boundary_entropy: minimal_area / (4.0 * newton_constant),
    }
}

pub fn erasure_channel_capacity(erasure_prob: f64) -> ChannelCapacity {
    ChannelCapacity {
        classical_capacity: 1.0 - erasure_prob,
        quantum_capacity: (1.0 - 2.0 * erasure_prob).max(0.0),
    }
}

pub fn scrambling_diagnostic(
    lyapunov_exponent: f64,
    temperature_k: f64,
    system_dof: f64,
) -> ScramblingDiagnostic {
    let mss_bound = 2.0 * PI * K_B * temperature_k / HBAR;
    let scrambling_time = system_dof.ln() / lyapunov_exponent;
    ScramblingDiagnostic {
        lyapunov_exponent,
        scrambling_time,
        mss_bound,
        saturates_bound: (lyapunov_exponent - mss_bound).abs() / mss_bound < 0.01,
    }
}

pub fn topological_entanglement_entropy(quantum_dimensions: &[f64]) -> f64 {
    let d_total_sq: f64 = quantum_dimensions.iter().map(|d| d * d).sum();
    d_total_sq.sqrt().ln()
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vol_iii_information_physics.rs
