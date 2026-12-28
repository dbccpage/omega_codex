
use super::tqc_budget::{compute_l1_budget, NoiseParameters};
use super::tqc_distill::{compute_distillation_rounds, gate_teleportation_instructions};
use crate::ascent::lambdas::l066_1::braiding_verifier::BraidWord;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuantumGate {
    Identity(usize),
    PauliX(usize),
    PauliZ(usize),
    Hadamard(usize),
    SGate(usize),
    SDagger(usize),
    TGate(usize),
    TDagger(usize),
    CNOT(usize, usize),
}

impl QuantumGate {
    pub fn is_clifford(&self) -> bool {
        matches!(
            self,
            QuantumGate::Identity(_)
                | QuantumGate::PauliX(_)
                | QuantumGate::PauliZ(_)
                | QuantumGate::Hadamard(_)
                | QuantumGate::SGate(_)
                | QuantumGate::SDagger(_)
                | QuantumGate::CNOT(_, _)
        )
    }

    pub fn requires_magic_state(&self) -> bool {
        matches!(self, QuantumGate::TGate(_) | QuantumGate::TDagger(_))
    }

    pub fn qubits(&self) -> Vec<usize> {
        match self {
            QuantumGate::Identity(q)
            | QuantumGate::PauliX(q)
            | QuantumGate::PauliZ(q)
            | QuantumGate::Hadamard(q)
            | QuantumGate::SGate(q)
            | QuantumGate::SDagger(q)
            | QuantumGate::TGate(q)
            | QuantumGate::TDagger(q) => vec![*q],
            QuantumGate::CNOT(c, t) => vec![*c, *t],
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCircuit {
    pub n_qubits: usize,
    pub gates: Vec<QuantumGate>,
}

impl QuantumCircuit {
    pub fn new(n_qubits: usize) -> Self {
        Self {
            n_qubits,
            gates: Vec::new(),
        }
    }

    pub fn push(&mut self, gate: QuantumGate) {
        self.gates.push(gate);
    }

    pub fn t_count(&self) -> usize {
        self.gates
            .iter()
            .filter(|g| g.requires_magic_state())
            .count()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MeasurementBasis {
    Computational,
    Hadamard,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CliffordCorrection {
    None,
    SGate,
    PauliZ,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CompilationRoute {
    Braid {
        word: BraidWord,
        qubit: usize,
        fidelity: f64,
    },
    MagicState {
        distillation_rounds: usize,
        error_rate: f64,
    },
    Entangling { error_rate: f64 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProtectionZone {
    Topological,
    Exposed,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegimeBoundary {
    pub instruction_index: usize,
    pub boundary_type: BoundaryType,
    pub error_contribution: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoundaryType {
    TopologicalToExposed,
    ExposedToTopological,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TQCInstruction {
    Braid { qubit: usize, word: BraidWord },
    PrepareMagicState { ancilla: usize, rounds: usize },
    CNOT { control: usize, target: usize },
    Measure {
        qubit: usize,
        basis: MeasurementBasis,
    },
    ConditionalCorrection {
        measurement_qubit: usize,
        target_qubit: usize,
        correction: CliffordCorrection,
    },
    MeasurementEntangle { control: usize, target: usize },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TQCProgram {
    pub n_qubits: usize,
    pub n_ancillas: usize,
    pub instructions: Vec<TQCInstruction>,
    pub t_count: usize,
    pub l1_budget: f64,
    pub regime_boundaries: Vec<RegimeBoundary>,
}

pub struct CliffordBraidCatalog {
    entries: Vec<(&'static str, BraidWord, f64)>,
}

impl CliffordBraidCatalog {
    pub fn build() -> Self {
        let mut entries = Vec::new();

        entries.push(("I", BraidWord::identity(4), 1.0));

        let mut s_word = BraidWord::identity(4);
        s_word.push_sigma(0);
        s_word.push_sigma(0);
        entries.push(("S", s_word, 1.0 - 1e-12));

        let mut sd_word = BraidWord::identity(4);
        sd_word.push_sigma_inv(0);
        sd_word.push_sigma_inv(0);
        entries.push(("Sdg", sd_word, 1.0 - 1e-12));

        let mut z_word = BraidWord::identity(4);
        for _ in 0..4 {
            z_word.push_sigma(0);
        }
        entries.push(("Z", z_word, 1.0 - 1e-12));

        let mut h_word = BraidWord::identity(4);
        h_word.push_sigma(0);
        h_word.push_sigma(1);
        h_word.push_sigma(0);
        entries.push(("H", h_word, 1.0 - 1e-12));

        let mut x_word = BraidWord::identity(4);
        x_word.push_sigma(1);
        x_word.push_sigma(0);
        x_word.push_sigma(0);
        x_word.push_sigma(1);
        entries.push(("X", x_word, 1.0 - 1e-12));

        CliffordBraidCatalog { entries }
    }

    pub fn lookup(&self, gate_name: &str) -> Option<(&BraidWord, f64)> {
        self.entries
            .iter()
            .find(|(name, _, _)| *name == gate_name)
            .map(|(_, word, fidelity)| (word, *fidelity))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CompilationError {
    QubitOutOfRange { qubit: usize, n_qubits: usize },
    NoBraidWord { gate: String },
    DistillationInfeasible { target_error: f64, best_error: f64 },
    Internal(String),
}

impl std::fmt::Display for CompilationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CompilationError::QubitOutOfRange { qubit, n_qubits } => {
                write!(
                    f,
                    "Qubit {} out of range (circuit has {} qubits)",
                    qubit, n_qubits
                )
            }
            CompilationError::NoBraidWord { gate } => {
                write!(f, "No braid word found for Clifford gate: {}", gate)
            }
            CompilationError::DistillationInfeasible {
                target_error,
                best_error,
            } => {
                write!(
                    f,
                    "Distillation cannot reach target error {:.2e} (best: {:.2e})",
                    target_error, best_error
                )
            }
            CompilationError::Internal(msg) => write!(f, "Internal error: {}", msg),
        }
    }
}

pub fn compile(
    circuit: &QuantumCircuit,
    noise_params: &NoiseParameters,
) -> Result<TQCProgram, CompilationError> {
    for gate in &circuit.gates {
        for &q in &gate.qubits() {
            if q >= circuit.n_qubits {
                return Err(CompilationError::QubitOutOfRange {
                    qubit: q,
                    n_qubits: circuit.n_qubits,
                });
            }
        }
    }

    let catalog = CliffordBraidCatalog::build();
    let mut instructions = Vec::new();
    let mut regime_boundaries = Vec::new();
    let mut current_zone = ProtectionZone::Topological;
    let mut next_ancilla = circuit.n_qubits;
    let mut t_count = 0usize;

    for gate in &circuit.gates {
        match gate {
            QuantumGate::Identity(_) => {
            }
            QuantumGate::PauliX(q) => {
                let (word, _fidelity) =
                    catalog
                        .lookup("X")
                        .ok_or_else(|| CompilationError::NoBraidWord {
                            gate: "X".to_string(),
                        })?;
                if current_zone == ProtectionZone::Exposed {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Topological;
                }
                instructions.push(TQCInstruction::Braid {
                    qubit: *q,
                    word: word.clone(),
                });
            }
            QuantumGate::PauliZ(q) => {
                let (word, _fidelity) =
                    catalog
                        .lookup("Z")
                        .ok_or_else(|| CompilationError::NoBraidWord {
                            gate: "Z".to_string(),
                        })?;
                if current_zone == ProtectionZone::Exposed {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Topological;
                }
                instructions.push(TQCInstruction::Braid {
                    qubit: *q,
                    word: word.clone(),
                });
            }
            QuantumGate::Hadamard(q) => {
                let (word, _fidelity) =
                    catalog
                        .lookup("H")
                        .ok_or_else(|| CompilationError::NoBraidWord {
                            gate: "H".to_string(),
                        })?;
                if current_zone == ProtectionZone::Exposed {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Topological;
                }
                instructions.push(TQCInstruction::Braid {
                    qubit: *q,
                    word: word.clone(),
                });
            }
            QuantumGate::SGate(q) => {
                let (word, _fidelity) =
                    catalog
                        .lookup("S")
                        .ok_or_else(|| CompilationError::NoBraidWord {
                            gate: "S".to_string(),
                        })?;
                if current_zone == ProtectionZone::Exposed {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Topological;
                }
                instructions.push(TQCInstruction::Braid {
                    qubit: *q,
                    word: word.clone(),
                });
            }
            QuantumGate::SDagger(q) => {
                let (word, _fidelity) =
                    catalog
                        .lookup("Sdg")
                        .ok_or_else(|| CompilationError::NoBraidWord {
                            gate: "Sdg".to_string(),
                        })?;
                if current_zone == ProtectionZone::Exposed {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Topological;
                }
                instructions.push(TQCInstruction::Braid {
                    qubit: *q,
                    word: word.clone(),
                });
            }

            QuantumGate::TGate(q) | QuantumGate::TDagger(q) => {
                t_count += 1;

                if current_zone == ProtectionZone::Topological {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::TopologicalToExposed,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Exposed;
                }

                let target_error = noise_params.target_t_error();
                let protocol =
                    compute_distillation_rounds(target_error, noise_params.physical_gate_fidelity)
                        .map_err(|_| CompilationError::DistillationInfeasible {
                            target_error,
                            best_error: 1.0,
                        })?;

                let ancilla = next_ancilla;
                next_ancilla += 1;

                let teleport_instrs = gate_teleportation_instructions(*q, ancilla, protocol.rounds);
                instructions.extend(teleport_instrs);
            }

            QuantumGate::CNOT(control, target) => {
                if current_zone == ProtectionZone::Topological {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::TopologicalToExposed,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Exposed;
                }

                instructions.push(TQCInstruction::MeasurementEntangle {
                    control: *control,
                    target: *target,
                });
                instructions.push(TQCInstruction::Measure {
                    qubit: *control,
                    basis: MeasurementBasis::Computational,
                });
                instructions.push(TQCInstruction::ConditionalCorrection {
                    measurement_qubit: *control,
                    target_qubit: *target,
                    correction: CliffordCorrection::PauliZ,
                });
            }
        }
    }

    let n_ancillas = next_ancilla - circuit.n_qubits;

    let mut program = TQCProgram {
        n_qubits: circuit.n_qubits,
        n_ancillas,
        instructions,
        t_count,
        l1_budget: 0.0,
        regime_boundaries,
    };

    let budget = compute_l1_budget(&program, noise_params);
    program.l1_budget = budget.total_l1;

    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::super::tqc_budget::NoiseParameters;
    use super::*;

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
    fn test_empty_circuit_compiles() {
        let circuit = QuantumCircuit::new(1);
        let result = compile(&circuit, &default_noise());
        assert!(result.is_ok());
        let prog = result.unwrap();
        assert_eq!(prog.t_count, 0);
        assert_eq!(prog.instructions.len(), 0);
    }

    #[test]
    fn test_clifford_only_circuit() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::SGate(0));
        circuit.push(QuantumGate::PauliX(0));
        let result = compile(&circuit, &default_noise());
        assert!(result.is_ok());
        let prog = result.unwrap();
        assert_eq!(prog.t_count, 0);
        assert_eq!(prog.n_ancillas, 0);
        for instr in &prog.instructions {
            assert!(matches!(instr, TQCInstruction::Braid { .. }));
        }
    }

    #[test]
    fn test_t_gate_produces_distillation() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));
        let result = compile(&circuit, &default_noise());
        assert!(result.is_ok());
        let prog = result.unwrap();
        assert_eq!(prog.t_count, 1);
        assert!(prog.n_ancillas >= 1);
        assert!(!prog.regime_boundaries.is_empty());
    }

    #[test]
    fn test_toffoli_has_7_t_gates() {
        let mut circuit = QuantumCircuit::new(3);
        for _ in 0..7 {
            circuit.push(QuantumGate::TGate(0));
        }
        assert_eq!(circuit.t_count(), 7);
        let result = compile(&circuit, &default_noise());
        assert!(result.is_ok());
        let prog = result.unwrap();
        assert_eq!(prog.t_count, 7);
    }

    #[test]
    fn test_cnot_uses_measurement() {
        let mut circuit = QuantumCircuit::new(2);
        circuit.push(QuantumGate::CNOT(0, 1));
        let result = compile(&circuit, &default_noise());
        assert!(result.is_ok());
        let prog = result.unwrap();
        let has_entangle = prog
            .instructions
            .iter()
            .any(|i| matches!(i, TQCInstruction::MeasurementEntangle { .. }));
        assert!(
            has_entangle,
            "CNOT should use measurement-based entanglement"
        );
    }

    #[test]
    fn test_qubit_out_of_range() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(5)); // out of range
        let result = compile(&circuit, &default_noise());
        assert!(result.is_err());
        assert!(matches!(
            result.unwrap_err(),
            CompilationError::QubitOutOfRange { .. }
        ));
    }

    #[test]
    fn test_l1_budget_scales_with_t_count() {
        let noise = default_noise();
        let mut budget_1t = 0.0;
        let mut budget_4t = 0.0;

        {
            let mut c = QuantumCircuit::new(1);
            c.push(QuantumGate::TGate(0));
            let prog = compile(&c, &noise).unwrap();
            budget_1t = prog.l1_budget;
        }
        {
            let mut c = QuantumCircuit::new(1);
            for _ in 0..4 {
                c.push(QuantumGate::TGate(0));
            }
            let prog = compile(&c, &noise).unwrap();
            budget_4t = prog.l1_budget;
        }

        assert!(budget_4t > budget_1t, "l1 budget should scale with T-count");
    }

    #[test]
    fn test_l1_budget_worse_with_bad_noise() {
        let good_noise = NoiseParameters {
            bulk_gap_mev: 0.2,
            temperature_kelvin: 0.010,
            physical_gate_fidelity: 0.9999,
            quasiparticle_rate_hz: 100.0,
            braid_time_ns: 5.0,
            measurement_time_ns: 50.0,
        };
        let bad_noise = NoiseParameters {
            bulk_gap_mev: 0.01,
            temperature_kelvin: 0.100,
            physical_gate_fidelity: 0.99,
            quasiparticle_rate_hz: 1e5,
            braid_time_ns: 100.0,
            measurement_time_ns: 500.0,
        };

        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));

        let good_prog = compile(&circuit, &good_noise).unwrap();
        let bad_prog = compile(&circuit, &bad_noise).unwrap();

        assert!(
            bad_prog.l1_budget > good_prog.l1_budget,
            "l1 budget should be higher with worse noise parameters"
        );
    }

    #[test]
    fn test_regime_boundaries_detected() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::SGate(0));

        let prog = compile(&circuit, &default_noise()).unwrap();

        assert!(
            prog.regime_boundaries.len() >= 2,
            "Expected at least 2 regime boundaries, got {}",
            prog.regime_boundaries.len()
        );
    }

    #[test]
    fn test_quantum_gate_classification() {
        assert!(QuantumGate::Hadamard(0).is_clifford());
        assert!(QuantumGate::SGate(0).is_clifford());
        assert!(QuantumGate::CNOT(0, 1).is_clifford());
        assert!(!QuantumGate::TGate(0).is_clifford());
        assert!(!QuantumGate::TDagger(0).is_clifford());

        assert!(QuantumGate::TGate(0).requires_magic_state());
        assert!(QuantumGate::TDagger(0).requires_magic_state());
        assert!(!QuantumGate::Hadamard(0).requires_magic_state());
    }
}
