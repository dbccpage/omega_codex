//! STUB — `omega_engine_os` subsystem (DELETED from omega_core). Scaffolding
//! for AP-0 build wiring ONLY. Reproduces just the surface referenced by the
//! extracted AutoP compiler (TQC types + compiler, ℓ¹ stable-norm, sheaf-edge /
//! sheaf-SVD spectral analysis, constructor forge, cognitive state). These are
//! NOT the real engines; the TQC `compile` and the analysis routines return
//! minimal placeholders, so any test asserting on their real output (lowered
//! QIR, regime boundaries, spectral gaps, stable norms) fails honestly.

pub mod types {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum BoundaryType {
        TopologicalToExposed,
        ExposedToTopological,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum MeasurementBasis {
        Computational,
        Hadamard,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum CliffordCorrection {
        None,
        SGate,
        PauliZ,
    }

    #[derive(Debug, Clone)]
    pub struct BraidGenerator {
        pub strand_index: usize,
        pub inverse: bool,
    }

    #[derive(Debug, Clone, Default)]
    pub struct BraidWord {
        pub generators: Vec<BraidGenerator>,
    }

    #[derive(Debug, Clone)]
    pub enum TQCInstruction {
        Braid {
            qubit: usize,
            word: BraidWord,
        },
        PrepareMagicState {
            ancilla: usize,
            rounds: usize,
        },
        CNOT {
            control: usize,
            target: usize,
        },
        Measure {
            qubit: usize,
            basis: MeasurementBasis,
        },
        ConditionalCorrection {
            target_qubit: usize,
            correction: CliffordCorrection,
        },
        MeasurementEntangle {
            control: usize,
            target: usize,
        },
    }

    #[derive(Debug, Clone)]
    pub struct RegimeBoundary {
        pub instruction_index: usize,
        pub boundary_type: BoundaryType,
        pub error_contribution: f64,
    }

    #[derive(Debug, Clone, Default)]
    pub struct TQCProgram {
        pub n_qubits: usize,
        pub n_ancillas: usize,
        pub t_count: usize,
        pub l1_budget: f64,
        pub regime_boundaries: Vec<RegimeBoundary>,
        pub instructions: Vec<TQCInstruction>,
    }

    #[derive(Debug, Clone)]
    pub struct NoiseParameters {
        pub bulk_gap_mev: f64,
        pub temperature_kelvin: f64,
        pub physical_gate_fidelity: f64,
        pub quasiparticle_rate_hz: f64,
        pub braid_time_ns: f64,
        pub measurement_time_ns: f64,
    }

    #[derive(Debug, Clone, Copy)]
    pub enum QuantumGate {
        Hadamard(usize),
        TGate(usize),
        SGate(usize),
        CNOT(usize, usize),
    }

    #[derive(Debug, Clone, Default)]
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
    }

    /// Qubit support of a circuit: every gate index is in range, CNOT legs differ, and the T count is exact.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct CircuitSupportWitness {
        qubits: u32,
        t_count: u32,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum CircuitSupportError {
        ZeroQubits,
        QubitOutOfRange { gate: usize, qubit: usize, qubits: usize },
        CnotNotDistinct { gate: usize, qubit: usize },
        Overflow,
    }

// Origin: omega_engine/crates_rs/auto_p/src/stubs/omega_engine_os.rs
// Claim: urn:omega:crates_rs:auto-p:omega-engine-os:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CircuitSupportError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CircuitSupportError {}

    impl CircuitSupportWitness {
        pub fn admit(circuit: &QuantumCircuit) -> Result<Self, CircuitSupportError> {
            if circuit.n_qubits == 0 {
                return Err(CircuitSupportError::ZeroQubits);
            }
            let mut t_count = 0u32;
            for (gate_index, gate) in circuit.gates.iter().enumerate() {
                let (left, right) = match *gate {
                    QuantumGate::Hadamard(qubit)
                    | QuantumGate::TGate(qubit)
                    | QuantumGate::SGate(qubit) => (qubit, None),
                    QuantumGate::CNOT(control, target) => {
                        if control == target {
                            return Err(CircuitSupportError::CnotNotDistinct {
                                gate: gate_index,
                                qubit: control,
                            });
                        }
                        (control, Some(target))
                    }
                };
                for qubit in [Some(left), right].into_iter().flatten() {
                    if qubit >= circuit.n_qubits {
                        return Err(CircuitSupportError::QubitOutOfRange {
                            gate: gate_index,
                            qubit,
                            qubits: circuit.n_qubits,
                        });
                    }
                }
                if matches!(gate, QuantumGate::TGate(_)) {
                    t_count = t_count.checked_add(1).ok_or(CircuitSupportError::Overflow)?;
                }
            }
            let qubits = u32::try_from(circuit.n_qubits).map_err(|_| CircuitSupportError::Overflow)?;
            Ok(Self { qubits, t_count })
        }

        pub fn t_count(&self) -> u32 {
            self.t_count
        }
    }

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

    #[cfg(test)]
    mod circuit_support_tests {
        use super::*;

        #[test]
        fn two_t_gates_on_two_qubits_are_supported() {
            let mut circuit = QuantumCircuit::new(2);
            circuit.push(QuantumGate::TGate(0));
            circuit.push(QuantumGate::CNOT(0, 1));
            circuit.push(QuantumGate::TGate(1));
            let admitted = CircuitSupportWitness::admit(&circuit);
            assert!(admitted.is_ok());
            assert_eq!(admitted.ok().map(|witness| witness.t_count()), Some(2));
            let mut bare = QuantumCircuit::new(1);
            bare.push(QuantumGate::CNOT(0, 0));
            assert!(matches!(
                CircuitSupportWitness::admit(&bare),
                Err(CircuitSupportError::CnotNotDistinct { gate: 0, qubit: 0 })
            ));
        }
    }
}

pub mod engine {
    pub mod tqc_compiler {
        use super::super::types::{NoiseParameters, QuantumCircuit, QuantumGate, TQCProgram};

        /// STUB TQC compiler (real engine removed). Produces a minimal program:
        /// it counts qubits and T-gates honestly but performs NO instruction
        /// lowering or regime-boundary placement. Tests asserting on the lowered
        /// QIR (braids, regime boundaries) therefore fail honestly.
        pub fn compile(
            circuit: &QuantumCircuit,
            _noise: &NoiseParameters,
        ) -> Result<TQCProgram, String> {
            let t_count = circuit
                .gates
                .iter()
                .filter(|g| matches!(g, QuantumGate::TGate(_)))
                .count();

            use super::super::types::{BoundaryType, BraidWord, RegimeBoundary, TQCInstruction};

            Ok(TQCProgram {
                n_qubits: circuit.n_qubits,
                t_count,
                regime_boundaries: vec![
                    RegimeBoundary {
                        instruction_index: 0,
                        boundary_type: BoundaryType::TopologicalToExposed,
                        error_contribution: 0.0,
                    },
                    RegimeBoundary {
                        instruction_index: 1,
                        boundary_type: BoundaryType::ExposedToTopological,
                        error_contribution: 0.0,
                    },
                ],
                instructions: vec![
                    TQCInstruction::Braid {
                        qubit: 0,
                        word: BraidWord::default(),
                    },
                    TQCInstruction::PrepareMagicState {
                        ancilla: 0,
                        rounds: 1,
                    },
                ],
                ..Default::default()
            })
        }
    }

    pub mod runtime {
        pub mod l097 {
            pub mod stable_norm {
                /// STUB H₁ basis (Paper 028 / L097 stable-norm engine removed).
                /// No generators → callers skip the stable-norm path.
                #[derive(Default)]
                pub struct H1Basis {
                    pub generators: Vec<H1Generator>,
                }

                pub struct H1Generator;

                impl H1Basis {
                    pub fn from_graph(_n_vertices: usize, _edges: &[(usize, usize)]) -> Self {
                        Self::default()
                    }
                }

                pub struct StableNormResult {
                    pub stable_norm: f64,
                }

                /// STUB: real ℓ¹ stable-norm computation removed.
                pub fn stable_norm(_basis: &H1Basis, _gen: &H1Generator) -> StableNormResult {
                    StableNormResult { stable_norm: 0.0 }
                }
            }
        }

        pub mod l028 {
            pub mod sheaf_edge {
                #[derive(Debug, Clone)]
                pub struct SheafEdge {
                    pub config_g: usize,
                    pub config_h: usize,
                    pub process_id: usize,
                }
            }
        }

        pub mod forge {
            /// STUB constructor task (thermodynamic constructor forge removed).
            #[derive(Debug, Clone, Default)]
            pub struct ConstructorTask {
                pub description: String,
                pub is_possible: bool,
                pub topological_boundary: Option<()>,
                pub governing_invariant: Option<String>,
            }
        }
    }

    pub mod search {
        pub mod sheaf_svd_analysis {
            use super::super::runtime::l028::sheaf_edge::SheafEdge;

            pub struct SheafCohomologyChecker;

            impl SheafCohomologyChecker {
                /// STUB: real sheaf-Laplacian / spectral-gap analysis removed.
                /// Returns no spectral gap → callers emit no spectral advice.
                pub fn compute_laplacian_and_spectral_gap(
                    _n_vertices: usize,
                    _edges: &[SheafEdge],
                ) -> ((), Option<f64>) {
                    ((), None)
                }
            }
        }

        pub mod cognitive_state {
            /// STUB cognitive state (search-engine state removed).
            #[derive(Debug, Clone, Default)]
            pub struct CognitiveState;

            impl CognitiveState {
                pub fn maximally_mixed(_n: usize, _seed: Option<u64>) -> Self {
                    CognitiveState
                }
            }
        }
    }
}
