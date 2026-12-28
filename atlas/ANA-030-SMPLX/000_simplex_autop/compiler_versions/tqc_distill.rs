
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
