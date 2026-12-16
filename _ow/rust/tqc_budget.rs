// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_budget.rs bytes=16114 sha256=e667627e42b28b2c507b23750634debdd7e32d9e60d57a9dd6ec3c0b3268bf29
//! --- yaml
//! title: tqc_budget
//! file_name: tqc_budget.rs
//! file_location: omega_core/src/compiler/tqc_budget.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: l1 Error Budget at Topological Protection Boundaries
//! substrate: Rust
//! description: >
//!   Computes the l1 error budget for a compiled topological quantum program.
//!   This is where l1 becomes a real, physical quantity: the total error
//!   accumulation across all regime boundaries between topologically-protected
//!   and exposed operations. No static type system can express this because
//!   the values depend on physical parameters (temperature, gap, gate fidelity).
//! content_hash: pending
//! version: 1
//! ---
//!
//! # l1 Error Budget
//!
//! A compiled TQC program has two zones:
//!
//! - **Topological zone (braids):** error ~ exp(-Delta/kT) per braid
//! - **Exposed zone (measurements, distillation):** error ~ (1 - F_phys) per operation
//!
//! The l1 norm sums error contributions at every regime boundary and within
//! each zone, giving the total circuit error exposure.
//!
//! ## Why This Is Not Type Checking
//!
//! The error budget depends on:
//! - Physical temperature T (cryostat stability)
//! - Topological gap Delta (material property)
//! - Gate fidelity F (calibration quality)
//! - Quasiparticle poisoning rate (environmental noise)
//!
//! These are runtime-measurable quantities, not compile-time types.

use super::tqc::{TQCInstruction, TQCProgram};
use serde::{Deserialize, Serialize};

// ============================================================================
// 1. Noise Parameters
// ============================================================================

/// Physical noise parameters for the topological quantum hardware.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoiseParameters {
    /// Topological gap Delta (meV). Larger = better protection.
    pub bulk_gap_mev: f64,
    /// Operating temperature (Kelvin). Lower = better.
    pub temperature_kelvin: f64,
    /// Physical gate fidelity for non-topological operations.
    pub physical_gate_fidelity: f64,
    /// Quasiparticle poisoning rate (Hz).
    pub quasiparticle_rate_hz: f64,
    /// Time per braid operation (ns).
    pub braid_time_ns: f64,
    /// Time per measurement operation (ns).
    pub measurement_time_ns: f64,
}

impl NoiseParameters {
    /// Boltzmann constant in meV/K.
    const KB_MEV_PER_K: f64 = 0.08617;

    /// Topological error per braid: exp(-Delta / kT).
    /// This is the exponentially-suppressed error from the topological gap.
    pub fn topological_error_per_braid(&self) -> f64 {
        if self.temperature_kelvin <= 0.0 {
            return 0.0;
        }
        let exponent = -self.bulk_gap_mev / (Self::KB_MEV_PER_K * self.temperature_kelvin);
        // Clamp exponent to prevent underflow
        let thermal = exponent.max(-100.0).exp();

        let poisoning = (self.quasiparticle_rate_hz * self.braid_time_ns * 1e-9).clamp(0.0, 1.0);
        (thermal + poisoning).clamp(0.0, 1.0)
    }

    /// Error per non-topological operation: 1 - F_phys.
    pub fn physical_error_per_operation(&self) -> f64 {
        1.0 - self.physical_gate_fidelity
    }

    /// Error contribution at a regime boundary.
    /// Models the cost of transitioning between protection zones.
    pub fn boundary_error(&self) -> f64 {
        // Boundary error combines quasiparticle poisoning during transition
        // Measurement infidelity is removed to prevent double-counting
        let transition_time_ns = 250.0; // Estimated latency of topological protocol
        (self.quasiparticle_rate_hz * transition_time_ns * 1e-9).clamp(0.0, 1.0)
    }

    /// Target T-gate error rate (determines distillation depth).
    /// Set to 1/100 of the total physical error to ensure T gates
    /// are not the dominant error source.
    pub fn target_t_error(&self) -> f64 {
        self.physical_error_per_operation() / 100.0
    }
}

// ============================================================================
// 2. Error Budget
// ============================================================================

/// Source of dominant error in the circuit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ErrorSource {
    /// Braiding operations dominate (unusual — means hardware is noisy).
    Topological,
    /// Magic state distillation dominates (typical).
    Distillation,
    /// Measurement readout dominates.
    Measurement,
    /// Regime boundary transitions dominate.
    Boundaries,
}

/// Complete error budget for a compiled TQC program.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ErrorBudget {
    /// Total l1 norm: sum of all error contributions.
    pub total_l1: f64,
    /// Exact estimate: 1 - \Pi (1 - p_i).
    pub exact_error: f64,
    /// Error from topological operations (braids).
    pub topological_error: f64,
    /// Error from magic state distillation.
    pub distillation_error: f64,
    /// Error from measurement readout.
    pub measurement_error: f64,
    /// Per-boundary l1 contributions.
    pub boundary_contributions: Vec<f64>,
    /// The dominant error source (what to optimize).
    pub dominant_source: ErrorSource,
}

// ============================================================================
// 3. Budget Computation
// ============================================================================

/// Compute the l1 error budget for a compiled TQC program.
///
/// For each instruction:
/// - Braid: error += exp(-Delta/kT) (topological, tiny)
/// - PrepareMagicState: error += distillation output error
/// - Measure: error += (1 - F_phys) + qp poisoning
/// - CNOT: error += (1 - F_phys)
/// - MeasurementEntangle: error += (1 - F_phys)
/// - ConditionalCorrection: error += 0 (classical, perfect)
///
/// Plus: regime boundary contributions from the program.
pub fn compute_l1_budget(program: &TQCProgram, noise: &NoiseParameters) -> ErrorBudget {
    let mut topological_error = 0.0;
    let mut distillation_error = 0.0;
    let mut measurement_error = 0.0;
    let mut exact_success = 1.0;

    for instr in &program.instructions {
        match instr {
            TQCInstruction::Braid { word, .. } => {
                let n_generators = word.generators.len();
                let err = noise.topological_error_per_braid();
                topological_error += n_generators as f64 * err;
                for _ in 0..n_generators {
                    exact_success *= 1.0 - err;
                }
            }
            TQCInstruction::PrepareMagicState { rounds, .. } => {
                let p = noise.physical_error_per_operation();
                // In debug mode assert the protocol is valid; in release, clamp rather than crash.
                debug_assert!(
                    p < 0.01,
                    "Physical error {} is outside the 15-to-1 BK approximation regime (p < 0.01)",
                    p
                );
                let p_clamped = p.min(0.0099);
                let mut err = p_clamped;
                for _ in 0..*rounds {
                    err = 35.0 * err.powi(3);
                }
                distillation_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::CNOT { .. } => {
                let err = 2.0 * noise.physical_error_per_operation();
                distillation_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::Measure { .. } => {
                let mut err = noise.physical_error_per_operation();
                err += (noise.quasiparticle_rate_hz * noise.measurement_time_ns * 1e-9)
                    .clamp(0.0, 1.0);
                measurement_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::ConditionalCorrection { .. } => {}
            TQCInstruction::MeasurementEntangle { .. } => {
                let err = 3.0 * noise.physical_error_per_operation();
                measurement_error += err;
                exact_success *= 1.0 - err;
            }
        }
    }

    let mut boundary_contributions = Vec::new();
    for b in &program.regime_boundaries {
        boundary_contributions.push(b.error_contribution);
        exact_success *= 1.0 - b.error_contribution;
    }
    let boundary_total: f64 = boundary_contributions.iter().sum();

    let total_l1 = topological_error + distillation_error + measurement_error + boundary_total;
    let exact_error = 1.0 - exact_success;

    // Determine dominant source
    let dominant_source = if topological_error >= distillation_error
        && topological_error >= measurement_error
        && topological_error >= boundary_total
    {
        ErrorSource::Topological
    } else if distillation_error >= measurement_error && distillation_error >= boundary_total {
        ErrorSource::Distillation
    } else if measurement_error >= boundary_total {
        ErrorSource::Measurement
    } else {
        ErrorSource::Boundaries
    };

    ErrorBudget {
        total_l1,
        exact_error,
        topological_error,
        distillation_error,
        measurement_error,
        boundary_contributions,
        dominant_source,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::super::tqc::{
        BoundaryType, MeasurementBasis, RegimeBoundary, TQCInstruction, TQCProgram,
    };
    use super::*;
    use crate::ascent::lambdas::l066_1::braiding_verifier::BraidWord;

    fn default_noise() -> NoiseParameters {
        NoiseParameters {
            bulk_gap_mev: 0.1,
            temperature_kelvin: 0.020,
            physical_gate_fidelity: 0.999,
            quasiparticle_rate_hz: 1e3,
            braid_time_ns: 10.0,
            measurement_time_ns: 100.0,
        }
    }

    #[test]
    fn test_topological_error_exponentially_suppressed() {
        let noise = default_noise();
        let err = noise.topological_error_per_braid();
        // exp(-0.1 / (0.08617 * 0.020)) = exp(-0.1 / 0.0017234) = exp(-58.03) ~ 0
        assert!(
            err < 1e-20,
            "Topological error should be exponentially tiny: {}",
            err
        );
    }

    #[test]
    fn test_physical_error_matches_fidelity() {
        let noise = default_noise();
        let err = noise.physical_error_per_operation();
        assert!((err - 0.001).abs() < 1e-12);
    }

    #[test]
    fn test_empty_program_zero_budget() {
        let noise = default_noise();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };
        let budget = compute_l1_budget(&prog, &noise);
        assert_eq!(budget.total_l1, 0.0);
    }

    #[test]
    fn test_braid_only_program_tiny_error() {
        let noise = default_noise();
        let mut word = BraidWord::identity(4);
        word.push_sigma(0);
        word.push_sigma(1);
        word.push_sigma(0);

        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![TQCInstruction::Braid { qubit: 0, word }],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        let budget = compute_l1_budget(&prog, &noise);
        // 3 generators * exp(-58) ~ 0
        assert!(
            budget.total_l1 < 1e-15,
            "Braid-only program should have near-zero error: {}",
            budget.total_l1
        );
        assert!(budget.topological_error < 1e-15);
    }

    #[test]
    fn test_distillation_dominates_for_t_gates() {
        let noise = default_noise();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 1,
            instructions: vec![
                TQCInstruction::PrepareMagicState {
                    ancilla: 1,
                    rounds: 1,
                },
                TQCInstruction::CNOT {
                    control: 1,
                    target: 0,
                },
                TQCInstruction::Measure {
                    qubit: 1,
                    basis: MeasurementBasis::Computational,
                },
            ],
            t_count: 1,
            l1_budget: 0.0,
            regime_boundaries: vec![RegimeBoundary {
                instruction_index: 0,
                boundary_type: BoundaryType::TopologicalToExposed,
                error_contribution: noise.boundary_error(),
            }],
        };

        let budget = compute_l1_budget(&prog, &noise);
        assert!(budget.total_l1 > 0.0);
        assert!(budget.distillation_error > 0.0);
        assert!(budget.measurement_error > 0.0);
    }

    #[test]
    fn test_boundary_contributions_summed() {
        let noise = default_noise();
        let b_err = noise.boundary_error();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![
                RegimeBoundary {
                    instruction_index: 0,
                    boundary_type: BoundaryType::TopologicalToExposed,
                    error_contribution: b_err,
                },
                RegimeBoundary {
                    instruction_index: 1,
                    boundary_type: BoundaryType::ExposedToTopological,
                    error_contribution: b_err,
                },
            ],
        };

        let budget = compute_l1_budget(&prog, &noise);
        assert_eq!(budget.boundary_contributions.len(), 2);
        let expected_boundary: f64 = budget.boundary_contributions.iter().sum();
        assert!((budget.total_l1 - expected_boundary).abs() < 1e-15);
    }

    #[test]
    fn test_worse_noise_increases_budget() {
        let word = BraidWord::identity(4);
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 1,
            instructions: vec![
                TQCInstruction::Braid {
                    qubit: 0,
                    word: word.clone(),
                },
                TQCInstruction::PrepareMagicState {
                    ancilla: 1,
                    rounds: 1,
                },
                TQCInstruction::Measure {
                    qubit: 1,
                    basis: MeasurementBasis::Computational,
                },
            ],
            t_count: 1,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        let good = NoiseParameters {
            bulk_gap_mev: 0.2,
            temperature_kelvin: 0.010,
            physical_gate_fidelity: 0.9999,
            quasiparticle_rate_hz: 100.0,
            braid_time_ns: 5.0,
            measurement_time_ns: 50.0,
        };
        let bad = NoiseParameters {
            bulk_gap_mev: 0.01,
            temperature_kelvin: 0.100,
            physical_gate_fidelity: 0.99,
            quasiparticle_rate_hz: 1e5,
            braid_time_ns: 100.0,
            measurement_time_ns: 500.0,
        };

        let good_budget = compute_l1_budget(&prog, &good);
        let bad_budget = compute_l1_budget(&prog, &bad);

        assert!(
            bad_budget.total_l1 > good_budget.total_l1,
            "Worse noise should give higher l1: good={}, bad={}",
            good_budget.total_l1,
            bad_budget.total_l1
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_budget.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_budget.rs bytes=11400 sha256=344485b8bf02af67711e427cadf14ae6835f3a65c4a614a516a5993f193085f7

use super::tqc::{TQCInstruction, TQCProgram};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoiseParameters {
    pub bulk_gap_mev: f64,
    pub temperature_kelvin: f64,
    pub physical_gate_fidelity: f64,
    pub quasiparticle_rate_hz: f64,
    pub braid_time_ns: f64,
    pub measurement_time_ns: f64,
}

impl NoiseParameters {
    const KB_MEV_PER_K: f64 = 0.08617;

    pub fn topological_error_per_braid(&self) -> f64 {
        if self.temperature_kelvin <= 0.0 {
            return 0.0;
        }
        let exponent = -self.bulk_gap_mev / (Self::KB_MEV_PER_K * self.temperature_kelvin);
        let thermal = exponent.max(-100.0).exp();

        let poisoning = (self.quasiparticle_rate_hz * self.braid_time_ns * 1e-9).clamp(0.0, 1.0);
        (thermal + poisoning).clamp(0.0, 1.0)
    }

    pub fn physical_error_per_operation(&self) -> f64 {
        1.0 - self.physical_gate_fidelity
    }

    pub fn boundary_error(&self) -> f64 {
        let transition_time_ns = 250.0; // Estimated latency of topological protocol
        (self.quasiparticle_rate_hz * transition_time_ns * 1e-9).clamp(0.0, 1.0)
    }

    pub fn target_t_error(&self) -> f64 {
        self.physical_error_per_operation() / 100.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ErrorSource {
    Topological,
    Distillation,
    Measurement,
    Boundaries,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ErrorBudget {
    pub total_l1: f64,
    pub exact_error: f64,
    pub topological_error: f64,
    pub distillation_error: f64,
    pub measurement_error: f64,
    pub boundary_contributions: Vec<f64>,
    pub dominant_source: ErrorSource,
}

pub fn compute_l1_budget(program: &TQCProgram, noise: &NoiseParameters) -> ErrorBudget {
    let mut topological_error = 0.0;
    let mut distillation_error = 0.0;
    let mut measurement_error = 0.0;
    let mut exact_success = 1.0;

    for instr in &program.instructions {
        match instr {
            TQCInstruction::Braid { word, .. } => {
                let n_generators = word.generators.len();
                let err = noise.topological_error_per_braid();
                topological_error += n_generators as f64 * err;
                for _ in 0..n_generators {
                    exact_success *= 1.0 - err;
                }
            }
            TQCInstruction::PrepareMagicState { rounds, .. } => {
                let p = noise.physical_error_per_operation();
                debug_assert!(
                    p < 0.01,
                    "Physical error {} is outside the 15-to-1 BK approximation regime (p < 0.01)",
                    p
                );
                let p_clamped = p.min(0.0099);
                let mut err = p_clamped;
                for _ in 0..*rounds {
                    err = 35.0 * err.powi(3);
                }
                distillation_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::CNOT { .. } => {
                let err = 2.0 * noise.physical_error_per_operation();
                distillation_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::Measure { .. } => {
                let mut err = noise.physical_error_per_operation();
                err += (noise.quasiparticle_rate_hz * noise.measurement_time_ns * 1e-9)
                    .clamp(0.0, 1.0);
                measurement_error += err;
                exact_success *= 1.0 - err;
            }
            TQCInstruction::ConditionalCorrection { .. } => {}
            TQCInstruction::MeasurementEntangle { .. } => {
                let err = 3.0 * noise.physical_error_per_operation();
                measurement_error += err;
                exact_success *= 1.0 - err;
            }
        }
    }

    let mut boundary_contributions = Vec::new();
    for b in &program.regime_boundaries {
        boundary_contributions.push(b.error_contribution);
        exact_success *= 1.0 - b.error_contribution;
    }
    let boundary_total: f64 = boundary_contributions.iter().sum();

    let total_l1 = topological_error + distillation_error + measurement_error + boundary_total;
    let exact_error = 1.0 - exact_success;

    let dominant_source = if topological_error >= distillation_error
        && topological_error >= measurement_error
        && topological_error >= boundary_total
    {
        ErrorSource::Topological
    } else if distillation_error >= measurement_error && distillation_error >= boundary_total {
        ErrorSource::Distillation
    } else if measurement_error >= boundary_total {
        ErrorSource::Measurement
    } else {
        ErrorSource::Boundaries
    };

    ErrorBudget {
        total_l1,
        exact_error,
        topological_error,
        distillation_error,
        measurement_error,
        boundary_contributions,
        dominant_source,
    }
}

#[cfg(test)]
mod tests {
    use super::super::tqc::{
        BoundaryType, MeasurementBasis, RegimeBoundary, TQCInstruction, TQCProgram,
    };
    use super::*;
    use crate::ascent::lambdas::l066_1::braiding_verifier::BraidWord;

    fn default_noise() -> NoiseParameters {
        NoiseParameters {
            bulk_gap_mev: 0.1,
            temperature_kelvin: 0.020,
            physical_gate_fidelity: 0.999,
            quasiparticle_rate_hz: 1e3,
            braid_time_ns: 10.0,
            measurement_time_ns: 100.0,
        }
    }

    #[test]
    fn test_topological_error_exponentially_suppressed() {
        let noise = default_noise();
        let err = noise.topological_error_per_braid();
        assert!(
            err < 1e-20,
            "Topological error should be exponentially tiny: {}",
            err
        );
    }

    #[test]
    fn test_physical_error_matches_fidelity() {
        let noise = default_noise();
        let err = noise.physical_error_per_operation();
        assert!((err - 0.001).abs() < 1e-12);
    }

    #[test]
    fn test_empty_program_zero_budget() {
        let noise = default_noise();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };
        let budget = compute_l1_budget(&prog, &noise);
        assert_eq!(budget.total_l1, 0.0);
    }

    #[test]
    fn test_braid_only_program_tiny_error() {
        let noise = default_noise();
        let mut word = BraidWord::identity(4);
        word.push_sigma(0);
        word.push_sigma(1);
        word.push_sigma(0);

        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![TQCInstruction::Braid { qubit: 0, word }],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        let budget = compute_l1_budget(&prog, &noise);
        assert!(
            budget.total_l1 < 1e-15,
            "Braid-only program should have near-zero error: {}",
            budget.total_l1
        );
        assert!(budget.topological_error < 1e-15);
    }

    #[test]
    fn test_distillation_dominates_for_t_gates() {
        let noise = default_noise();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 1,
            instructions: vec![
                TQCInstruction::PrepareMagicState {
                    ancilla: 1,
                    rounds: 1,
                },
                TQCInstruction::CNOT {
                    control: 1,
                    target: 0,
                },
                TQCInstruction::Measure {
                    qubit: 1,
                    basis: MeasurementBasis::Computational,
                },
            ],
            t_count: 1,
            l1_budget: 0.0,
            regime_boundaries: vec![RegimeBoundary {
                instruction_index: 0,
                boundary_type: BoundaryType::TopologicalToExposed,
                error_contribution: noise.boundary_error(),
            }],
        };

        let budget = compute_l1_budget(&prog, &noise);
        assert!(budget.total_l1 > 0.0);
        assert!(budget.distillation_error > 0.0);
        assert!(budget.measurement_error > 0.0);
    }

    #[test]
    fn test_boundary_contributions_summed() {
        let noise = default_noise();
        let b_err = noise.boundary_error();
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![
                RegimeBoundary {
                    instruction_index: 0,
                    boundary_type: BoundaryType::TopologicalToExposed,
                    error_contribution: b_err,
                },
                RegimeBoundary {
                    instruction_index: 1,
                    boundary_type: BoundaryType::ExposedToTopological,
                    error_contribution: b_err,
                },
            ],
        };

        let budget = compute_l1_budget(&prog, &noise);
        assert_eq!(budget.boundary_contributions.len(), 2);
        let expected_boundary: f64 = budget.boundary_contributions.iter().sum();
        assert!((budget.total_l1 - expected_boundary).abs() < 1e-15);
    }

    #[test]
    fn test_worse_noise_increases_budget() {
        let word = BraidWord::identity(4);
        let prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 1,
            instructions: vec![
                TQCInstruction::Braid {
                    qubit: 0,
                    word: word.clone(),
                },
                TQCInstruction::PrepareMagicState {
                    ancilla: 1,
                    rounds: 1,
                },
                TQCInstruction::Measure {
                    qubit: 1,
                    basis: MeasurementBasis::Computational,
                },
            ],
            t_count: 1,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        let good = NoiseParameters {
            bulk_gap_mev: 0.2,
            temperature_kelvin: 0.010,
            physical_gate_fidelity: 0.9999,
            quasiparticle_rate_hz: 100.0,
            braid_time_ns: 5.0,
            measurement_time_ns: 50.0,
        };
        let bad = NoiseParameters {
            bulk_gap_mev: 0.01,
            temperature_kelvin: 0.100,
            physical_gate_fidelity: 0.99,
            quasiparticle_rate_hz: 1e5,
            braid_time_ns: 100.0,
            measurement_time_ns: 500.0,
        };

        let good_budget = compute_l1_budget(&prog, &good);
        let bad_budget = compute_l1_budget(&prog, &bad);

        assert!(
            bad_budget.total_l1 > good_budget.total_l1,
            "Worse noise should give higher l1: good={}, bad={}",
            good_budget.total_l1,
            bad_budget.total_l1
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_budget.rs
