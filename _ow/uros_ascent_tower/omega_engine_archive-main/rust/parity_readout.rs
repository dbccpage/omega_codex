// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035_1__parity_readout.rs bytes=15695 sha256=db510019ac8346bd8a1458cdb8bd5be131fbc0a57918cb3ef12b604189d19cf3
//! --- yaml
//! title: parity_readout
//! file_name: parity_readout.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l035_1/parity_readout.rs
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Quantum Capacitance Parity Readout
//! substrate: Rust
//! content_hash: pending
//! version: 1
//! ---
//!
//! # L035_1 — Parity Readout via Quantum Capacitance
//!
//! Models the CSIC/Delft quantum capacitance measurement protocol for reading
//! Majorana qubit parity without destroying topological protection.
//!
//! ## Physics
//!
//! Quantum capacitance:
//!
//! ```text
//! C_Q = -e² · ∂²E₀/∂n_g²
//! ```
//!
//! where n_g is the gate charge and E₀(n_g) is the ground state energy.
//! Different fermion parity sectors (even/odd) yield distinct quantum
//! capacitance signatures, enabling non-demolition parity readout.
//!
//! The Kitaev chain energy spectrum at the sweet spot (μ = 0, Δ = t):
//!
//! ```text
//! E_even(n_g) = -E_M cos(π n_g)    [even parity sector]
//! E_odd(n_g)  = +E_M cos(π n_g)    [odd parity sector]
//! ```
//!
//! where E_M is the Majorana splitting energy.
//!
//! The quantum capacitance difference between sectors:
//!
//! ```text
//! ΔC_Q = C_Q^even - C_Q^odd = 2e² π² E_M cos(π n_g)
//! ```
//!
//! ## Tower Dependencies
//!
//! - **L035** (Homological Algebra) — `HamiltonianDescriptor`, `SignFreeVerdict`
//! - **L097_4** (Supergeometry) — `SuperMatrix`, `MajoranaPositivityResult`
//! - **L105_1** (Kitaev Chain) — `KitaevChainAnalysis`, `TopologicalPhase`
//! - **L161** (Session Types) — `MajoranaProtocol` for typed readout
//!
//! ## Paper Reference
//!
//! Ménard, Metzger et al. (2026). "Parity readout of Majorana qubits
//! using quantum capacitance." CSIC / Delft University of Technology.

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l105_1::kitaev_chain::{KitaevChainAnalysis, TopologicalPhase};

// ============================================================================
// 1. Parity Sector
// ============================================================================

/// Fermion parity of the Majorana qubit ground state.
///
/// For a pair of Majorana zero modes γ₁, γ₂ₙ:
/// - Even: iγ₁γ₂ₙ = +1 (no fermion occupying the non-local mode)
/// - Odd:  iγ₁γ₂ₙ = -1 (one fermion in the non-local mode)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FermionParity {
    Even,
    Odd,
}

impl FermionParity {
    /// Sign factor: +1 for even, -1 for odd.
    pub fn sign(self) -> f64 {
        match self {
            FermionParity::Even => 1.0,
            FermionParity::Odd => -1.0,
        }
    }

    /// Toggle parity (quasiparticle poisoning event).
    pub fn flip(self) -> Self {
        match self {
            FermionParity::Even => FermionParity::Odd,
            FermionParity::Odd => FermionParity::Even,
        }
    }
}

// ============================================================================
// 2. Energy Spectrum
// ============================================================================

/// Ground state energy as a function of gate charge n_g and parity.
///
/// E_p(n_g) = p · E_M · cos(π n_g)
///
/// where p = ±1 is the parity sign and E_M is the Majorana splitting.
pub fn ground_state_energy(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    parity.sign() * majorana_splitting * (std::f64::consts::PI * n_g).cos()
}

/// First derivative of ground state energy with respect to n_g.
///
/// dE/dn_g = -p · E_M · π · sin(π n_g)
pub fn energy_first_derivative(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    -parity.sign() * majorana_splitting * std::f64::consts::PI * (std::f64::consts::PI * n_g).sin()
}

/// Second derivative of ground state energy with respect to n_g.
///
/// d²E/dn_g² = -p · E_M · π² · cos(π n_g)
pub fn energy_second_derivative(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    -parity.sign()
        * majorana_splitting
        * std::f64::consts::PI
        * std::f64::consts::PI
        * (std::f64::consts::PI * n_g).cos()
}

// ============================================================================
// 3. Quantum Capacitance
// ============================================================================

/// Quantum capacitance measurement result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCapacitanceResult {
    /// Gate charge at measurement point.
    pub n_g: f64,
    /// Quantum capacitance in even parity sector (in units of e²/E_M).
    pub c_q_even: f64,
    /// Quantum capacitance in odd parity sector (in units of e²/E_M).
    pub c_q_odd: f64,
    /// Capacitance difference ΔC_Q = C_Q^even - C_Q^odd.
    pub delta_c_q: f64,
    /// Signal-to-noise ratio estimate (proportional to |ΔC_Q|).
    pub snr_estimate: f64,
    /// Inferred parity from measurement.
    pub inferred_parity: FermionParity,
}

/// Compute quantum capacitance for both parity sectors.
///
/// C_Q = -e² · d²E/dn_g²
///
/// For parity p at gate charge n_g:
/// C_Q^p = e² · p · E_M · π² · cos(π n_g)
///
/// The `e_squared` parameter sets the unit system. In natural units: e² = 1.
pub fn compute_quantum_capacitance(
    n_g: f64,
    majorana_splitting: f64,
    e_squared: f64,
) -> QuantumCapacitanceResult {
    let cos_pi_ng = (std::f64::consts::PI * n_g).cos();
    let pi_sq = std::f64::consts::PI * std::f64::consts::PI;

    // C_Q = -e² · d²E/dn_g²
    let c_q_even = e_squared * majorana_splitting * pi_sq * cos_pi_ng;
    let c_q_odd = -e_squared * majorana_splitting * pi_sq * cos_pi_ng;

    let delta_c_q = c_q_even - c_q_odd;

    // Infer parity from which sector has higher capacitance at this n_g
    let inferred_parity = if cos_pi_ng >= 0.0 {
        FermionParity::Even
    } else {
        FermionParity::Odd
    };

    QuantumCapacitanceResult {
        n_g,
        c_q_even,
        c_q_odd,
        delta_c_q,
        snr_estimate: delta_c_q.abs(),
        inferred_parity,
    }
}

// ============================================================================
// 4. Parity Coherence
// ============================================================================

/// Parity coherence analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParityCoherenceResult {
    /// Estimated parity lifetime T_p in units of ℏ/E_M.
    pub parity_lifetime: f64,
    /// Whether parity coherence exceeds the threshold for qubit operations.
    pub is_coherent: bool,
    /// Minimum number of gate operations possible within coherence time.
    pub max_gates: usize,
    /// Diagnostic message.
    pub diagnostic: String,
}

/// Estimate parity coherence from chain analysis.
///
/// Parity lifetime is bounded by:
/// - Bulk gap (thermal quasiparticle poisoning): T_p ∝ exp(Δ_bulk / k_B T)
/// - Majorana splitting (hybridization): T_p ∝ 1/E_M for large chains
///
/// The CSIC/Delft result: T_p > 1 ms at T ~ 20 mK.
///
/// For a useful topological qubit: T_p > 10⁴ × T_gate where T_gate ~ ℏ/Δ_bulk.
pub fn estimate_parity_coherence(
    analysis: &KitaevChainAnalysis,
    temperature_ratio: f64, // k_B T / Δ_bulk (dimensionless)
) -> ParityCoherenceResult {
    match analysis.phase {
        TopologicalPhase::Trivial | TopologicalPhase::Critical => {
            return ParityCoherenceResult {
                parity_lifetime: 0.0,
                is_coherent: false,
                max_gates: 0,
                diagnostic: "No topological protection: chain is not in topological phase."
                    .to_string(),
            };
        }
        TopologicalPhase::Topological => {}
    }

    let gap = analysis.bulk_gap;

    // Parity lifetime: T_p ∝ 1/Γ_qp ∝ exp(+Δ/k_BT)
    let thermal_factor = if temperature_ratio > 0.0 && temperature_ratio < 10.0 {
        (1.0 / temperature_ratio).exp()
    } else if temperature_ratio <= 0.0 {
        f64::INFINITY // zero temperature → infinite lifetime
    } else {
        1e-10 // too hot for topological protection
    };

    // Parity lifetime in units of ℏ/Δ_bulk
    let parity_lifetime = thermal_factor / gap;

    // Gate time ~ ℏ/Δ_bulk, so max gates ~ parity_lifetime * gap
    let max_gates = (parity_lifetime * gap).floor() as usize;

    let is_coherent = max_gates >= 100; // need at least 100 gates for useful computation

    let diagnostic = if is_coherent {
        format!(
            "Topological protection active: T_p = {:.2e} (ℏ/Δ), max_gates = {}, \
             T/Δ = {:.4}. Sufficient for fault-tolerant operations.",
            parity_lifetime, max_gates, temperature_ratio
        )
    } else {
        format!(
            "Marginal coherence: T_p = {:.2e} (ℏ/Δ), max_gates = {}, \
             T/Δ = {:.4}. Reduce temperature or increase gap.",
            parity_lifetime, max_gates, temperature_ratio
        )
    };

    ParityCoherenceResult {
        parity_lifetime,
        is_coherent,
        max_gates,
        diagnostic,
    }
}

// ============================================================================
// 5. Full Readout Pipeline
// ============================================================================

/// Complete parity readout result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParityReadoutResult {
    /// Quantum capacitance measurement.
    pub capacitance: QuantumCapacitanceResult,
    /// Parity coherence analysis.
    pub coherence: ParityCoherenceResult,
    /// Whether the readout is reliable (sufficient SNR and coherence).
    pub is_reliable: bool,
}

/// Run the full parity readout pipeline.
///
/// Composition: L105_1 → L035_1 (this module)
///
/// 1. Compute quantum capacitance at gate charge n_g
/// 2. Estimate parity coherence at operating temperature
/// 3. Determine reliability of readout
pub fn run_parity_readout(
    analysis: &KitaevChainAnalysis,
    n_g: f64,
    majorana_splitting: f64,
    temperature_ratio: f64,
) -> ParityReadoutResult {
    let capacitance = compute_quantum_capacitance(n_g, majorana_splitting, 1.0);
    let coherence = estimate_parity_coherence(analysis, temperature_ratio);

    // Reliable if: good SNR AND sufficient coherence
    let is_reliable = capacitance.snr_estimate > 0.1 && coherence.is_coherent;

    ParityReadoutResult {
        capacitance,
        coherence,
        is_reliable,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l105_1::kitaev_chain::{analyze_kitaev_chain, KitaevChainParams};

    fn topological_analysis() -> KitaevChainAnalysis {
        analyze_kitaev_chain(&KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 0.0,
        })
    }

    fn trivial_analysis() -> KitaevChainAnalysis {
        analyze_kitaev_chain(&KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 3.0,
        })
    }

    #[test]
    fn test_ground_state_energy_parity_symmetry() {
        let e_m = 0.1;
        let n_g = 0.25;
        let e_even = ground_state_energy(n_g, FermionParity::Even, e_m);
        let e_odd = ground_state_energy(n_g, FermionParity::Odd, e_m);
        assert!(
            (e_even + e_odd).abs() < 1e-15,
            "Even and odd energies must be opposite"
        );
    }

    #[test]
    fn test_quantum_capacitance_opposite_signs() {
        let result = compute_quantum_capacitance(0.0, 0.1, 1.0);
        // At n_g = 0, cos(0) = 1, so C_Q^even > 0 and C_Q^odd < 0
        assert!(result.c_q_even > 0.0);
        assert!(result.c_q_odd < 0.0);
    }

    #[test]
    fn test_quantum_capacitance_delta_nonzero() {
        let result = compute_quantum_capacitance(0.0, 0.1, 1.0);
        assert!(
            result.delta_c_q.abs() > 0.0,
            "Parity sectors must give different C_Q"
        );
    }

    #[test]
    fn test_capacitance_at_half_integer() {
        // At n_g = 0.5, cos(π/2) = 0, so both capacitances vanish
        let result = compute_quantum_capacitance(0.5, 0.1, 1.0);
        assert!(result.c_q_even.abs() < 1e-10);
        assert!(result.c_q_odd.abs() < 1e-10);
    }

    #[test]
    fn test_parity_coherence_topological() {
        let analysis = topological_analysis();
        let coherence = estimate_parity_coherence(&analysis, 0.01); // T/Δ = 0.01
        assert!(
            coherence.is_coherent,
            "Low-T topological chain must be coherent"
        );
        assert!(coherence.max_gates > 100);
    }

    #[test]
    fn test_parity_coherence_trivial() {
        let analysis = trivial_analysis();
        let coherence = estimate_parity_coherence(&analysis, 0.01);
        assert!(
            !coherence.is_coherent,
            "Trivial chain has no topological protection"
        );
    }

    #[test]
    fn test_parity_coherence_hot() {
        let analysis = topological_analysis();
        let coherence = estimate_parity_coherence(&analysis, 5.0); // T/Δ = 5 (very hot)
        assert!(!coherence.is_coherent, "Hot system must lose coherence");
    }

    #[test]
    fn test_full_readout_pipeline() {
        let analysis = topological_analysis();
        let result = run_parity_readout(&analysis, 0.0, 0.1, 0.01);
        assert!(
            result.is_reliable,
            "Topological chain at low T with good SNR must be reliable"
        );
    }

    #[test]
    fn test_parity_flip() {
        assert_eq!(FermionParity::Even.flip(), FermionParity::Odd);
        assert_eq!(FermionParity::Odd.flip(), FermionParity::Even);
    }

    #[test]
    fn test_parity_sign() {
        assert_eq!(FermionParity::Even.sign(), 1.0);
        assert_eq!(FermionParity::Odd.sign(), -1.0);
    }

    #[test]
    fn test_energy_derivatives_consistency() {
        let e_m = 0.1;
        let n_g = 0.3;
        let h = 1e-7;
        let parity = FermionParity::Even;

        // Numerical first derivative
        let e_plus = ground_state_energy(n_g + h, parity, e_m);
        let e_minus = ground_state_energy(n_g - h, parity, e_m);
        let numerical_first = (e_plus - e_minus) / (2.0 * h);
        let analytical_first = energy_first_derivative(n_g, parity, e_m);
        assert!(
            (numerical_first - analytical_first).abs() < 1e-4,
            "First derivative mismatch: numerical={}, analytical={}",
            numerical_first,
            analytical_first
        );

        // Numerical second derivative
        let e_center = ground_state_energy(n_g, parity, e_m);
        let numerical_second = (e_plus - 2.0 * e_center + e_minus) / (h * h);
        let analytical_second = energy_second_derivative(n_g, parity, e_m);
        assert!(
            (numerical_second - analytical_second).abs() < 1e-2,
            "Second derivative mismatch: numerical={}, analytical={}",
            numerical_second,
            analytical_second
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035_1__parity_readout.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__parity_readout.rs bytes=9559 sha256=11185c5669069a690e0ba6ccdf5bfd957c78ff52ce0ca62e11930b8873de7fbe

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l105_1::kitaev_chain::{KitaevChainAnalysis, TopologicalPhase};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FermionParity {
    Even,
    Odd,
}

impl FermionParity {
    pub fn sign(self) -> f64 {
        match self {
            FermionParity::Even => 1.0,
            FermionParity::Odd => -1.0,
        }
    }

    pub fn flip(self) -> Self {
        match self {
            FermionParity::Even => FermionParity::Odd,
            FermionParity::Odd => FermionParity::Even,
        }
    }
}

pub fn ground_state_energy(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    parity.sign() * majorana_splitting * (std::f64::consts::PI * n_g).cos()
}

pub fn energy_first_derivative(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    -parity.sign() * majorana_splitting * std::f64::consts::PI * (std::f64::consts::PI * n_g).sin()
}

pub fn energy_second_derivative(n_g: f64, parity: FermionParity, majorana_splitting: f64) -> f64 {
    -parity.sign()
        * majorana_splitting
        * std::f64::consts::PI
        * std::f64::consts::PI
        * (std::f64::consts::PI * n_g).cos()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCapacitanceResult {
    pub n_g: f64,
    pub c_q_even: f64,
    pub c_q_odd: f64,
    pub delta_c_q: f64,
    pub snr_estimate: f64,
    pub inferred_parity: FermionParity,
}

pub fn compute_quantum_capacitance(
    n_g: f64,
    majorana_splitting: f64,
    e_squared: f64,
) -> QuantumCapacitanceResult {
    let cos_pi_ng = (std::f64::consts::PI * n_g).cos();
    let pi_sq = std::f64::consts::PI * std::f64::consts::PI;

    let c_q_even = e_squared * majorana_splitting * pi_sq * cos_pi_ng;
    let c_q_odd = -e_squared * majorana_splitting * pi_sq * cos_pi_ng;

    let delta_c_q = c_q_even - c_q_odd;

    let inferred_parity = if cos_pi_ng >= 0.0 {
        FermionParity::Even
    } else {
        FermionParity::Odd
    };

    QuantumCapacitanceResult {
        n_g,
        c_q_even,
        c_q_odd,
        delta_c_q,
        snr_estimate: delta_c_q.abs(),
        inferred_parity,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParityCoherenceResult {
    pub parity_lifetime: f64,
    pub is_coherent: bool,
    pub max_gates: usize,
    pub diagnostic: String,
}

pub fn estimate_parity_coherence(
    analysis: &KitaevChainAnalysis,
    temperature_ratio: f64, // k_B T / Δ_bulk (dimensionless)
) -> ParityCoherenceResult {
    match analysis.phase {
        TopologicalPhase::Trivial | TopologicalPhase::Critical => {
            return ParityCoherenceResult {
                parity_lifetime: 0.0,
                is_coherent: false,
                max_gates: 0,
                diagnostic: "No topological protection: chain is not in topological phase."
                    .to_string(),
            };
        }
        TopologicalPhase::Topological => {}
    }

    let gap = analysis.bulk_gap;

    let thermal_factor = if temperature_ratio > 0.0 && temperature_ratio < 10.0 {
        (1.0 / temperature_ratio).exp()
    } else if temperature_ratio <= 0.0 {
        f64::INFINITY // zero temperature → infinite lifetime
    } else {
        1e-10 // too hot for topological protection
    };

    let parity_lifetime = thermal_factor / gap;

    let max_gates = (parity_lifetime * gap).floor() as usize;

    let is_coherent = max_gates >= 100; // need at least 100 gates for useful computation

    let diagnostic = if is_coherent {
        format!(
            "Topological protection active: T_p = {:.2e} (ℏ/Δ), max_gates = {}, \
             T/Δ = {:.4}. Sufficient for fault-tolerant operations.",
            parity_lifetime, max_gates, temperature_ratio
        )
    } else {
        format!(
            "Marginal coherence: T_p = {:.2e} (ℏ/Δ), max_gates = {}, \
             T/Δ = {:.4}. Reduce temperature or increase gap.",
            parity_lifetime, max_gates, temperature_ratio
        )
    };

    ParityCoherenceResult {
        parity_lifetime,
        is_coherent,
        max_gates,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParityReadoutResult {
    pub capacitance: QuantumCapacitanceResult,
    pub coherence: ParityCoherenceResult,
    pub is_reliable: bool,
}

pub fn run_parity_readout(
    analysis: &KitaevChainAnalysis,
    n_g: f64,
    majorana_splitting: f64,
    temperature_ratio: f64,
) -> ParityReadoutResult {
    let capacitance = compute_quantum_capacitance(n_g, majorana_splitting, 1.0);
    let coherence = estimate_parity_coherence(analysis, temperature_ratio);

    let is_reliable = capacitance.snr_estimate > 0.1 && coherence.is_coherent;

    ParityReadoutResult {
        capacitance,
        coherence,
        is_reliable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l105_1::kitaev_chain::{analyze_kitaev_chain, KitaevChainParams};

    fn topological_analysis() -> KitaevChainAnalysis {
        analyze_kitaev_chain(&KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 0.0,
        })
    }

    fn trivial_analysis() -> KitaevChainAnalysis {
        analyze_kitaev_chain(&KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 3.0,
        })
    }

    #[test]
    fn test_ground_state_energy_parity_symmetry() {
        let e_m = 0.1;
        let n_g = 0.25;
        let e_even = ground_state_energy(n_g, FermionParity::Even, e_m);
        let e_odd = ground_state_energy(n_g, FermionParity::Odd, e_m);
        assert!(
            (e_even + e_odd).abs() < 1e-15,
            "Even and odd energies must be opposite"
        );
    }

    #[test]
    fn test_quantum_capacitance_opposite_signs() {
        let result = compute_quantum_capacitance(0.0, 0.1, 1.0);
        assert!(result.c_q_even > 0.0);
        assert!(result.c_q_odd < 0.0);
    }

    #[test]
    fn test_quantum_capacitance_delta_nonzero() {
        let result = compute_quantum_capacitance(0.0, 0.1, 1.0);
        assert!(
            result.delta_c_q.abs() > 0.0,
            "Parity sectors must give different C_Q"
        );
    }

    #[test]
    fn test_capacitance_at_half_integer() {
        let result = compute_quantum_capacitance(0.5, 0.1, 1.0);
        assert!(result.c_q_even.abs() < 1e-10);
        assert!(result.c_q_odd.abs() < 1e-10);
    }

    #[test]
    fn test_parity_coherence_topological() {
        let analysis = topological_analysis();
        let coherence = estimate_parity_coherence(&analysis, 0.01); // T/Δ = 0.01
        assert!(
            coherence.is_coherent,
            "Low-T topological chain must be coherent"
        );
        assert!(coherence.max_gates > 100);
    }

    #[test]
    fn test_parity_coherence_trivial() {
        let analysis = trivial_analysis();
        let coherence = estimate_parity_coherence(&analysis, 0.01);
        assert!(
            !coherence.is_coherent,
            "Trivial chain has no topological protection"
        );
    }

    #[test]
    fn test_parity_coherence_hot() {
        let analysis = topological_analysis();
        let coherence = estimate_parity_coherence(&analysis, 5.0); // T/Δ = 5 (very hot)
        assert!(!coherence.is_coherent, "Hot system must lose coherence");
    }

    #[test]
    fn test_full_readout_pipeline() {
        let analysis = topological_analysis();
        let result = run_parity_readout(&analysis, 0.0, 0.1, 0.01);
        assert!(
            result.is_reliable,
            "Topological chain at low T with good SNR must be reliable"
        );
    }

    #[test]
    fn test_parity_flip() {
        assert_eq!(FermionParity::Even.flip(), FermionParity::Odd);
        assert_eq!(FermionParity::Odd.flip(), FermionParity::Even);
    }

    #[test]
    fn test_parity_sign() {
        assert_eq!(FermionParity::Even.sign(), 1.0);
        assert_eq!(FermionParity::Odd.sign(), -1.0);
    }

    #[test]
    fn test_energy_derivatives_consistency() {
        let e_m = 0.1;
        let n_g = 0.3;
        let h = 1e-7;
        let parity = FermionParity::Even;

        let e_plus = ground_state_energy(n_g + h, parity, e_m);
        let e_minus = ground_state_energy(n_g - h, parity, e_m);
        let numerical_first = (e_plus - e_minus) / (2.0 * h);
        let analytical_first = energy_first_derivative(n_g, parity, e_m);
        assert!(
            (numerical_first - analytical_first).abs() < 1e-4,
            "First derivative mismatch: numerical={}, analytical={}",
            numerical_first,
            analytical_first
        );

        let e_center = ground_state_energy(n_g, parity, e_m);
        let numerical_second = (e_plus - 2.0 * e_center + e_minus) / (h * h);
        let analytical_second = energy_second_derivative(n_g, parity, e_m);
        assert!(
            (numerical_second - analytical_second).abs() < 1e-2,
            "Second derivative mismatch: numerical={}, analytical={}",
            numerical_second,
            analytical_second
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__parity_readout.rs
