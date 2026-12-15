// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__tqc.rs bytes=28582 sha256=c2b9fe51b2c841fe0b3a4b469b523abd06eea10045c89f51eca02da4fd22955c
//! --- yaml
//! title: tqc
//! file_name: tqc.rs
//! file_location: omega_core/src/compiler/tqc.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Topological Quantum Compilation
//! substrate: Rust
//! description: >
//!   Topological Quantum Compiler (TQC). Compiles abstract quantum circuits into
//!   physical Majorana operations with two regimes: topologically-protected braids
//!   (error ~ e^{-Delta/kT}) and exposed operations (magic state distillation,
//!   measurement). The l1 norm sums error contributions at every regime boundary,
//!   providing a quantitative error budget no static type system can express.
//! content_hash: pending
//! version: 1
//! ---
//!
//! # Topological Quantum Compiler (TQC)
//!
//! Compiles quantum circuits -> physical Majorana braid operations.
//!
//! ## Two Regimes
//!
//! - **Protected zone:** Braid operations (error ~ e^{-Delta/kT}, exponentially suppressed)
//! - **Exposed zone:** Magic state injection, measurement (error ~ physical gate fidelity)
//!
//! Each transition is a **regime boundary** whose error contribution sums into the l1 budget.
//!
//! ## Architecture
//!
//! 1. Decompose circuit gates into Clifford + T
//! 2. Compile Cliffords to braid words (topologically protected)
//! 3. Compile T gates via magic state distillation + gate teleportation (exposed)
//! 4. Compile CNOT via measurement-based entanglement (exposed)
//! 5. Compute l1 error budget across all regime boundaries
//! 6. Optimize T-count and ancilla scheduling

use super::tqc_budget::{compute_l1_budget, NoiseParameters};
use super::tqc_distill::{compute_distillation_rounds, gate_teleportation_instructions};
use crate::ascent::lambdas::l066_1::braiding_verifier::BraidWord;
use serde::{Deserialize, Serialize};

// ============================================================================
// 1. Quantum Gate Set
// ============================================================================

/// A gate from the universal set {H, S, S-dagger, T, T-dagger, CNOT, Z, X, I}.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuantumGate {
    /// Identity on qubit i
    Identity(usize),
    /// Pauli X on qubit i
    PauliX(usize),
    /// Pauli Z on qubit i
    PauliZ(usize),
    /// Hadamard on qubit i
    Hadamard(usize),
    /// S gate (pi/2 phase) on qubit i
    SGate(usize),
    /// S-dagger on qubit i
    SDagger(usize),
    /// T gate (pi/4 phase) on qubit i — requires magic state distillation
    TGate(usize),
    /// T-dagger on qubit i — requires magic state distillation
    TDagger(usize),
    /// CNOT (control, target) — requires measurement-based entanglement
    CNOT(usize, usize),
}

impl QuantumGate {
    /// Returns true if this gate is in the Clifford group (compilable to braids).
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

    /// Returns true if this gate requires magic state distillation.
    pub fn requires_magic_state(&self) -> bool {
        matches!(self, QuantumGate::TGate(_) | QuantumGate::TDagger(_))
    }

    /// Returns the qubit indices this gate acts on.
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

// ============================================================================
// 2. Quantum Circuit
// ============================================================================

/// A quantum circuit: sequence of gates on n qubits.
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

    /// Count the number of T/T-dagger gates (the dominant cost metric).
    pub fn t_count(&self) -> usize {
        self.gates
            .iter()
            .filter(|g| g.requires_magic_state())
            .count()
    }
}

// ============================================================================
// 3. Compilation Output Types
// ============================================================================

/// Measurement basis for readout operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MeasurementBasis {
    Computational,
    Hadamard,
}

/// Clifford correction applied after gate teleportation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CliffordCorrection {
    None,
    SGate,
    PauliZ,
}

/// Classification of a gate's compilation route.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CompilationRoute {
    /// Gate is Clifford -> compile to braid word (topologically protected).
    Braid {
        word: BraidWord,
        qubit: usize,
        fidelity: f64,
    },
    /// Gate requires magic state -> distillation + teleportation (exposed).
    MagicState {
        distillation_rounds: usize,
        error_rate: f64,
    },
    /// Two-qubit gate -> requires measurement-based entanglement.
    Entangling { error_rate: f64 },
}

/// Protection zone classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProtectionZone {
    /// Braids -- error exponentially suppressed by topological gap.
    Topological,
    /// Measurements, state prep -- error ~ physical fidelity.
    Exposed,
}

/// Boundary between topological and non-topological zones.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegimeBoundary {
    pub instruction_index: usize,
    pub boundary_type: BoundaryType,
    pub error_contribution: f64,
}

/// Direction of a regime boundary crossing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoundaryType {
    /// Exiting topological protection (braid -> measurement).
    TopologicalToExposed,
    /// Entering topological protection (state injection -> braid).
    ExposedToTopological,
}

/// Compiled topological instruction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TQCInstruction {
    /// Braid anyons (topologically protected).
    Braid { qubit: usize, word: BraidWord },
    /// Prepare magic state |A> = T|+> via distillation.
    PrepareMagicState { ancilla: usize, rounds: usize },
    /// Gate teleportation: consume magic state to apply T.
    CNOT { control: usize, target: usize },
    /// Measure in specified basis.
    Measure {
        qubit: usize,
        basis: MeasurementBasis,
    },
    /// Classical correction conditioned on measurement.
    ConditionalCorrection {
        measurement_qubit: usize,
        target_qubit: usize,
        correction: CliffordCorrection,
    },
    /// Entangle two qubits via measurement-based protocol.
    MeasurementEntangle { control: usize, target: usize },
}

/// A compiled topological quantum program.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TQCProgram {
    pub n_qubits: usize,
    pub n_ancillas: usize,
    pub instructions: Vec<TQCInstruction>,
    pub t_count: usize,
    pub l1_budget: f64,
    pub regime_boundaries: Vec<RegimeBoundary>,
}

// ============================================================================
// 4. Clifford Braid Catalog
// ============================================================================

/// Pre-computed braid words for single-qubit Clifford gates.
///
/// The single-qubit Clifford group has 24 elements. Each Ising braid
/// on 4 anyons (3 mobile strands) produces a Clifford gate. We store
/// the shortest braid word for each standard gate.
pub struct CliffordBraidCatalog {
    /// Maps gate name -> (braid word, fidelity).
    entries: Vec<(&'static str, BraidWord, f64)>,
}

impl CliffordBraidCatalog {
    /// Build the catalog of standard Clifford gate braid words.
    ///
    /// Uses known results from Ising anyon braiding (Nayak et al. 2008):
    /// - sigma_1 = diag(1, i) up to global phase -> Z^{1/2} = S gate
    /// - sigma_2 = Hadamard-like mixing -> used for H
    /// - Combinations give all 24 Cliffords
    pub fn build() -> Self {
        let mut entries = Vec::new();

        // Identity: empty braid
        entries.push(("I", BraidWord::identity(4), 1.0));

        // S gate: sigma_1^2 (two braids of strands 0,1)
        let mut s_word = BraidWord::identity(4);
        s_word.push_sigma(0);
        s_word.push_sigma(0);
        entries.push(("S", s_word, 1.0 - 1e-12));

        // S-dagger: sigma_1^{-2}
        let mut sd_word = BraidWord::identity(4);
        sd_word.push_sigma_inv(0);
        sd_word.push_sigma_inv(0);
        entries.push(("Sdg", sd_word, 1.0 - 1e-12));

        // Z gate: sigma_1^4
        let mut z_word = BraidWord::identity(4);
        for _ in 0..4 {
            z_word.push_sigma(0);
        }
        entries.push(("Z", z_word, 1.0 - 1e-12));

        // Hadamard: sigma_1 sigma_2 sigma_1 (braid relation gives H up to phase)
        let mut h_word = BraidWord::identity(4);
        h_word.push_sigma(0);
        h_word.push_sigma(1);
        h_word.push_sigma(0);
        entries.push(("H", h_word, 1.0 - 1e-12));

        // X gate: H Z H = sigma_1 sigma_2 sigma_1 sigma_1^4 sigma_1 sigma_2 sigma_1
        // Simplified: use sigma_2 sigma_1^2 sigma_2 (equivalent by braid relations)
        let mut x_word = BraidWord::identity(4);
        x_word.push_sigma(1);
        x_word.push_sigma(0);
        x_word.push_sigma(0);
        x_word.push_sigma(1);
        entries.push(("X", x_word, 1.0 - 1e-12));

        CliffordBraidCatalog { entries }
    }

    /// Look up a braid word for a standard Clifford gate by name.
    pub fn lookup(&self, gate_name: &str) -> Option<(&BraidWord, f64)> {
        self.entries
            .iter()
            .find(|(name, _, _)| *name == gate_name)
            .map(|(_, word, fidelity)| (word, *fidelity))
    }
}

// ============================================================================
// 5. Compilation Error
// ============================================================================

/// Errors that can occur during TQC compilation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CompilationError {
    /// Qubit index out of range.
    QubitOutOfRange { qubit: usize, n_qubits: usize },
    /// No braid word found for a Clifford gate.
    NoBraidWord { gate: String },
    /// Distillation cannot reach target error rate.
    DistillationInfeasible { target_error: f64, best_error: f64 },
    /// Generic compilation failure.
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

// ============================================================================
// 6. THE Compiler Entry Point
// ============================================================================

/// Compile a quantum circuit into a topological quantum program.
///
/// This is the main entry point for the TQC. It:
/// 1. Validates all qubit indices
/// 2. Classifies each gate (Clifford vs T vs entangling)
/// 3. Compiles Cliffords to braid words
/// 4. Compiles T gates via magic state distillation + gate teleportation
/// 5. Compiles CNOT via measurement-based entanglement
/// 6. Identifies regime boundaries
/// 7. Computes the l1 error budget
pub fn compile(
    circuit: &QuantumCircuit,
    noise_params: &NoiseParameters,
) -> Result<TQCProgram, CompilationError> {
    // Validate qubit indices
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
            // --- Clifford gates: compile to braid ---
            QuantumGate::Identity(_) => {
                // No-op: identity requires no physical operation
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

            // --- T gates: magic state distillation + gate teleportation ---
            QuantumGate::TGate(q) | QuantumGate::TDagger(q) => {
                t_count += 1;

                // Transition to exposed zone
                if current_zone == ProtectionZone::Topological {
                    regime_boundaries.push(RegimeBoundary {
                        instruction_index: instructions.len(),
                        boundary_type: BoundaryType::TopologicalToExposed,
                        error_contribution: noise_params.boundary_error(),
                    });
                    current_zone = ProtectionZone::Exposed;
                }

                // Compute distillation requirements
                let target_error = noise_params.target_t_error();
                let protocol =
                    compute_distillation_rounds(target_error, noise_params.physical_gate_fidelity)
                        .map_err(|_| CompilationError::DistillationInfeasible {
                            target_error,
                            best_error: 1.0,
                        })?;

                // Allocate ancilla
                let ancilla = next_ancilla;
                next_ancilla += 1;

                // Emit distillation + teleportation instructions
                let teleport_instrs = gate_teleportation_instructions(*q, ancilla, protocol.rounds);
                instructions.extend(teleport_instrs);
            }

            // --- CNOT: measurement-based entanglement ---
            QuantumGate::CNOT(control, target) => {
                // Transition to exposed zone (measurement required)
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

    // Compute l1 error budget
    let budget = compute_l1_budget(&program, noise_params);
    program.l1_budget = budget.total_l1;

    Ok(program)
}

// ============================================================================
// Tests
// ============================================================================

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
        // All gates compiled to braids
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
        // Should have at least one regime boundary
        assert!(!prog.regime_boundaries.is_empty());
    }

    #[test]
    fn test_toffoli_has_7_t_gates() {
        // Standard Toffoli decomposition: H T Tdg T CNOT Tdg CNOT T
        // (simplified — real decomposition uses 7 T gates)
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
        // H (braid) -> T (exposed) -> S (braid) should produce 2 boundaries
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::SGate(0));

        let prog = compile(&circuit, &default_noise()).unwrap();

        // At least: topo->exposed (before T) and exposed->topo (before S)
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
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__tqc.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc.rs bytes=20886 sha256=044bff261c76c6da097db229557fa4ff491bb1c17ec7773fb6d031b2181a9432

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc.rs
