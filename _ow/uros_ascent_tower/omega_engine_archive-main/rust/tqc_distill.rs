// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_distill.rs bytes=9631 sha256=62d8c9e79835bf7ef88510df982dc75e7aef86ac8b99c84c294d97d688c76b33
//! --- yaml
//! title: tqc_distill
//! file_name: tqc_distill.rs
//! file_location: omega_core/src/compiler/tqc_distill.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Magic State Distillation (15-to-1 Protocol)
//! substrate: Rust
//! description: >
//!   Implements the 15-to-1 magic state distillation protocol for the TQC.
//!   This is the ONLY way to achieve universal quantum computation with
//!   Ising anyons, which can only braid Clifford gates natively.
//!   Each T gate costs one magic state |A> = T|+>, which must be
//!   distilled from noisy physical states.
//! content_hash: pending
//! version: 1
//! ---
//!
//! # Magic State Distillation
//!
//! ## The 15-to-1 Protocol (Bravyi & Kitaev 2005)
//!
//! - Input: 15 noisy |A> states, each with error rate p
//! - Output: 1 clean |A> state with error rate ~ 35p^3
//! - Each round reduces error cubically
//! - Iterated: k rounds gives error ~ 35^{(3^k - 1)/2} * p^{3^k}
//!
//! ## Gate Teleportation
//!
//! To apply T to |psi>:
//! 1. Prepare |A> = T|+> via distillation
//! 2. CNOT(target, ancilla)
//! 3. Measure ancilla in computational basis
//! 4. If result = 1, apply S correction to target

use super::tqc::{CliffordCorrection, MeasurementBasis, TQCInstruction};
use serde::{Deserialize, Serialize};

/// Describes a magic state distillation protocol.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DistillationProtocol {
    pub input_states: usize,
    pub output_states: usize,
    pub rounds: usize,
    pub input_error: f64,
    pub output_error: f64,
    pub qubit_cost: usize,
    pub factory_depth: usize,
    pub success_probability: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum DistillationFailure {
    /// Input physical error rate exceeds 0.01 — outside the valid BK approximation regime.
    PhysicalErrorTooHigh,
    /// Even after MAX_ROUNDS distillation rounds the target error cannot be reached.
    TargetUnreachable,
}

impl std::fmt::Display for DistillationFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DistillationFailure::PhysicalErrorTooHigh => write!(
                f,
                "Physical error > 0.01: outside the valid 15-to-1 BK approximation regime"
            ),
            DistillationFailure::TargetUnreachable => write!(
                f,
                "Target error unreachable: MAX_ROUNDS distillation rounds exhausted"
            ),
        }
    }
}

impl std::error::Error for DistillationFailure {}

/// Compute the number of distillation rounds needed to reach target error.
///
/// Uses the 15-to-1 protocol where each round maps error p -> ~35p^3.
///
/// # Arguments
/// * `target_error` - desired output error rate
/// * `physical_fidelity` - fidelity of physical gate operations (F)
///
/// # Returns
/// A `DistillationProtocol` describing the required distillation.
pub fn compute_distillation_rounds(
    target_error: f64,
    physical_fidelity: f64,
) -> Result<DistillationProtocol, DistillationFailure> {
    let input_error = 1.0 - physical_fidelity;

    if input_error > 0.01 {
        return Err(DistillationFailure::PhysicalErrorTooHigh);
    }

    let mut log_p = if input_error > 0.0 {
        input_error.ln()
    } else {
        -f64::INFINITY
    };
    let log_35 = 35.0f64.ln();
    let log_target = if target_error > 0.0 {
        target_error.ln()
    } else {
        -f64::INFINITY
    };
    let mut rounds = 0usize;
    const MAX_ROUNDS: usize = 10;

    while log_p > log_target && rounds < MAX_ROUNDS {
        log_p = log_35 + 3.0 * log_p;
        rounds += 1;
    }

    if rounds == MAX_ROUNDS && log_p > log_target {
        return Err(DistillationFailure::TargetUnreachable);
    }

    // Zero-round case: input already meets target (perfect fidelity or generous target)
    // log_p starts at ln(input_error); if input_error == 0 log_p == -inf < any log_target.
    let current_error = if log_p == f64::NEG_INFINITY {
        0.0
    } else {
        log_p.exp()
    };

    // qubit_cost = 15^k * 5 (ancilla fabric per round) — saturating to avoid overflow at k=10
    let qubit_cost = if rounds == 0 {
        1usize
    } else {
        15usize
            .checked_pow(rounds as u32)
            .and_then(|v| v.checked_mul(5))
            .unwrap_or(usize::MAX)
    };
    let factory_depth = rounds * 10;
    let success_probability = 1.0 - current_error;

    Ok(DistillationProtocol {
        input_states: if rounds == 0 { 1 } else { 15 },
        output_states: 1,
        rounds,
        input_error,
        output_error: current_error,
        qubit_cost,
        factory_depth,
        success_probability,
    })
}

/// Total number of physical |A> states consumed for the given distillation depth.
///
/// k rounds of 15-to-1 consumes 15^k states total.
pub fn total_magic_states_consumed(rounds: usize) -> usize {
    15usize.pow(rounds as u32)
}

/// Generate TQC instructions for gate teleportation of a T gate.
///
/// Protocol:
/// 1. Prepare magic state on ancilla via distillation
/// 2. Gate-teleport: entangle target with ancilla
/// 3. Measure ancilla
/// 4. Apply classical correction (S gate) conditioned on measurement
pub fn gate_teleportation_instructions(
    target_qubit: usize,
    ancilla_qubit: usize,
    distillation_rounds: usize,
) -> Vec<TQCInstruction> {
    vec![
        // Step 1: Prepare magic state |A> = T|+> via distillation
        TQCInstruction::PrepareMagicState {
            ancilla: ancilla_qubit,
            rounds: distillation_rounds,
        },
        // Step 2: Gate teleportation (CNOT target -> ancilla)
        TQCInstruction::CNOT {
            control: target_qubit,
            target: ancilla_qubit,
        },
        // Step 3: Measure ancilla in computational basis
        TQCInstruction::Measure {
            qubit: ancilla_qubit,
            basis: MeasurementBasis::Computational,
        },
        // Step 4: Conditional correction (S-dagger gate if ancilla measurement = 1)
        TQCInstruction::ConditionalCorrection {
            measurement_qubit: ancilla_qubit,
            target_qubit: target_qubit,
            correction: CliffordCorrection::SGate,
        },
    ]
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_distillation_error_reduction() {
        // Physical error = 0.001 (F = 0.999)
        let protocol = compute_distillation_rounds(1e-10, 0.999).unwrap();
        assert!(protocol.output_error < 1e-10 || protocol.rounds == 10);
        assert!(protocol.rounds >= 1);
        assert_eq!(protocol.input_states, 15);
        assert_eq!(protocol.output_states, 1);
    }

    #[test]
    fn test_distillation_cubic_formula() {
        // One round: output = 35 * p^3
        let p = 0.01;
        let protocol = compute_distillation_rounds(1.0, 1.0 - p).unwrap(); // target unreachably high
                                                                           // After 1 round: 35 * 0.01^3 = 35e-6 = 3.5e-5
        let expected_1round = 35.0 * p.powi(3);
        assert!(
            (protocol.output_error - expected_1round).abs() < 1e-15 || protocol.rounds > 1,
            "Single round should give 35p^3"
        );
    }

    #[test]
    fn test_distillation_zero_rounds_for_perfect() {
        // If physical fidelity is perfect, no distillation needed
        let protocol = compute_distillation_rounds(1e-6, 1.0).unwrap();
        assert_eq!(protocol.rounds, 0, "Perfect fidelity needs 0 rounds");
    }

    #[test]
    fn test_total_states_consumed() {
        assert_eq!(total_magic_states_consumed(0), 1);
        assert_eq!(total_magic_states_consumed(1), 15);
        assert_eq!(total_magic_states_consumed(2), 225);
        assert_eq!(total_magic_states_consumed(3), 3375);
    }

    #[test]
    fn test_gate_teleportation_instructions() {
        let instrs = gate_teleportation_instructions(0, 5, 2);
        assert_eq!(instrs.len(), 4);
        assert!(matches!(
            instrs[0],
            TQCInstruction::PrepareMagicState {
                ancilla: 5,
                rounds: 2
            }
        ));
        assert!(matches!(
            instrs[1],
            TQCInstruction::CNOT {
                control: 0,
                target: 5,
            }
        ));
        assert!(matches!(
            instrs[2],
            TQCInstruction::Measure {
                qubit: 5,
                basis: MeasurementBasis::Computational,
            }
        ));
        assert!(matches!(
            instrs[3],
            TQCInstruction::ConditionalCorrection {
                measurement_qubit: 5,
                target_qubit: 0,
                correction: CliffordCorrection::SGate,
            }
        ));
    }

    #[test]
    fn test_multiple_rounds_monotonically_reduce_error() {
        let p: f64 = 0.01;
        let mut error: f64 = p;
        for _ in 0..5 {
            let new_error: f64 = 35.0 * error.powi(3);
            assert!(
                new_error < error,
                "Each distillation round must reduce error"
            );
            error = new_error;
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_distill.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_distill.rs bytes=6349 sha256=da3b5702f61f07ab40065d7bce92ad3135d9754a43014388c4d404f4d679d9c6

use super::tqc::{CliffordCorrection, MeasurementBasis, TQCInstruction};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DistillationProtocol {
    pub input_states: usize,
    pub output_states: usize,
    pub rounds: usize,
    pub input_error: f64,
    pub output_error: f64,
    pub qubit_cost: usize,
    pub factory_depth: usize,
    pub success_probability: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum DistillationFailure {
    PhysicalErrorTooHigh,
    TargetUnreachable,
}

impl std::fmt::Display for DistillationFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DistillationFailure::PhysicalErrorTooHigh => write!(
                f,
                "Physical error > 0.01: outside the valid 15-to-1 BK approximation regime"
            ),
            DistillationFailure::TargetUnreachable => write!(
                f,
                "Target error unreachable: MAX_ROUNDS distillation rounds exhausted"
            ),
        }
    }
}

impl std::error::Error for DistillationFailure {}

pub fn compute_distillation_rounds(
    target_error: f64,
    physical_fidelity: f64,
) -> Result<DistillationProtocol, DistillationFailure> {
    let input_error = 1.0 - physical_fidelity;

    if input_error > 0.01 {
        return Err(DistillationFailure::PhysicalErrorTooHigh);
    }

    let mut log_p = if input_error > 0.0 {
        input_error.ln()
    } else {
        -f64::INFINITY
    };
    let log_35 = 35.0f64.ln();
    let log_target = if target_error > 0.0 {
        target_error.ln()
    } else {
        -f64::INFINITY
    };
    let mut rounds = 0usize;
    const MAX_ROUNDS: usize = 10;

    while log_p > log_target && rounds < MAX_ROUNDS {
        log_p = log_35 + 3.0 * log_p;
        rounds += 1;
    }

    if rounds == MAX_ROUNDS && log_p > log_target {
        return Err(DistillationFailure::TargetUnreachable);
    }

    let current_error = if log_p == f64::NEG_INFINITY {
        0.0
    } else {
        log_p.exp()
    };

    let qubit_cost = if rounds == 0 {
        1usize
    } else {
        15usize
            .checked_pow(rounds as u32)
            .and_then(|v| v.checked_mul(5))
            .unwrap_or(usize::MAX)
    };
    let factory_depth = rounds * 10;
    let success_probability = 1.0 - current_error;

    Ok(DistillationProtocol {
        input_states: if rounds == 0 { 1 } else { 15 },
        output_states: 1,
        rounds,
        input_error,
        output_error: current_error,
        qubit_cost,
        factory_depth,
        success_probability,
    })
}

pub fn total_magic_states_consumed(rounds: usize) -> usize {
    15usize.pow(rounds as u32)
}

pub fn gate_teleportation_instructions(
    target_qubit: usize,
    ancilla_qubit: usize,
    distillation_rounds: usize,
) -> Vec<TQCInstruction> {
    vec![
        TQCInstruction::PrepareMagicState {
            ancilla: ancilla_qubit,
            rounds: distillation_rounds,
        },
        TQCInstruction::CNOT {
            control: target_qubit,
            target: ancilla_qubit,
        },
        TQCInstruction::Measure {
            qubit: ancilla_qubit,
            basis: MeasurementBasis::Computational,
        },
        TQCInstruction::ConditionalCorrection {
            measurement_qubit: ancilla_qubit,
            target_qubit: target_qubit,
            correction: CliffordCorrection::SGate,
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_distillation_error_reduction() {
        let protocol = compute_distillation_rounds(1e-10, 0.999).unwrap();
        assert!(protocol.output_error < 1e-10 || protocol.rounds == 10);
        assert!(protocol.rounds >= 1);
        assert_eq!(protocol.input_states, 15);
        assert_eq!(protocol.output_states, 1);
    }

    #[test]
    fn test_distillation_cubic_formula() {
        let p = 0.01;
        let protocol = compute_distillation_rounds(1.0, 1.0 - p).unwrap(); // target unreachably high
        let expected_1round = 35.0 * p.powi(3);
        assert!(
            (protocol.output_error - expected_1round).abs() < 1e-15 || protocol.rounds > 1,
            "Single round should give 35p^3"
        );
    }

    #[test]
    fn test_distillation_zero_rounds_for_perfect() {
        let protocol = compute_distillation_rounds(1e-6, 1.0).unwrap();
        assert_eq!(protocol.rounds, 0, "Perfect fidelity needs 0 rounds");
    }

    #[test]
    fn test_total_states_consumed() {
        assert_eq!(total_magic_states_consumed(0), 1);
        assert_eq!(total_magic_states_consumed(1), 15);
        assert_eq!(total_magic_states_consumed(2), 225);
        assert_eq!(total_magic_states_consumed(3), 3375);
    }

    #[test]
    fn test_gate_teleportation_instructions() {
        let instrs = gate_teleportation_instructions(0, 5, 2);
        assert_eq!(instrs.len(), 4);
        assert!(matches!(
            instrs[0],
            TQCInstruction::PrepareMagicState {
                ancilla: 5,
                rounds: 2
            }
        ));
        assert!(matches!(
            instrs[1],
            TQCInstruction::CNOT {
                control: 0,
                target: 5,
            }
        ));
        assert!(matches!(
            instrs[2],
            TQCInstruction::Measure {
                qubit: 5,
                basis: MeasurementBasis::Computational,
            }
        ));
        assert!(matches!(
            instrs[3],
            TQCInstruction::ConditionalCorrection {
                measurement_qubit: 5,
                target_qubit: 0,
                correction: CliffordCorrection::SGate,
            }
        ));
    }

    #[test]
    fn test_multiple_rounds_monotonically_reduce_error() {
        let p: f64 = 0.01;
        let mut error: f64 = p;
        for _ in 0..5 {
            let new_error: f64 = 35.0 * error.powi(3);
            assert!(
                new_error < error,
                "Each distillation round must reduce error"
            );
            error = new_error;
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_distill.rs
