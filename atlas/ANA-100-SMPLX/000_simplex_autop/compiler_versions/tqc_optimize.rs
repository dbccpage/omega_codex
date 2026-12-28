
use super::tqc::{QuantumCircuit, QuantumGate, TQCInstruction, TQCProgram};

pub fn optimize_t_count(circuit: &mut QuantumCircuit) -> usize {
    let mut eliminated = 0usize;
    let mut optimized = true;

    while optimized {
        optimized = false;
        let mut new_gates = Vec::with_capacity(circuit.gates.len());
        let mut i = 0;

        while i < circuit.gates.len() {
            if i + 1 < circuit.gates.len() {
                match (&circuit.gates[i], &circuit.gates[i + 1]) {
                    (QuantumGate::TGate(q1), QuantumGate::TGate(q2)) if q1 == q2 => {
                        new_gates.push(QuantumGate::SGate(*q1));
                        eliminated += 2;
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    (QuantumGate::TDagger(q1), QuantumGate::TDagger(q2)) if q1 == q2 => {
                        new_gates.push(QuantumGate::SDagger(*q1));
                        eliminated += 2;
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    (QuantumGate::TGate(q1), QuantumGate::TDagger(q2)) if q1 == q2 => {
                        eliminated += 2;
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    (QuantumGate::TDagger(q1), QuantumGate::TGate(q2)) if q1 == q2 => {
                        eliminated += 2;
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }
            new_gates.push(circuit.gates[i].clone());
            i += 1;
        }

        circuit.gates = new_gates;
    }

    eliminated
}

pub fn merge_clifford_runs(program: &mut TQCProgram) {
    if program.instructions.len() < 2 {
        return;
    }

    let mut merged = Vec::with_capacity(program.instructions.len());
    let mut i = 0;

    while i < program.instructions.len() {
        if let TQCInstruction::Braid { qubit, word } = &program.instructions[i] {
            let mut combined_word = word.clone();
            let target_qubit = *qubit;

            while i + 1 < program.instructions.len() {
                if let TQCInstruction::Braid {
                    qubit: q2,
                    word: w2,
                } = &program.instructions[i + 1]
                {
                    if *q2 == target_qubit {
                        for gen in &w2.generators {
                            combined_word.generators.push(*gen);
                        }
                        i += 1;
                        continue;
                    }
                }
                break;
            }

            merged.push(TQCInstruction::Braid {
                qubit: target_qubit,
                word: combined_word,
            });
        } else {
            merged.push(program.instructions[i].clone());
        }
        i += 1;
    }

    program.instructions = merged;
}

pub fn schedule_ancillas(program: &mut TQCProgram) {
    if program.n_ancillas == 0 {
        return;
    }

    let base_ancilla = program.n_qubits;
    let mut free_ancillas: Vec<usize> = Vec::new();
    let mut remap: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    let mut max_ancilla_used = base_ancilla;

    for instr in &mut program.instructions {
        match instr {
            TQCInstruction::PrepareMagicState { ancilla, .. } => {
                if let Some(reused) = free_ancillas.pop() {
                    remap.insert(*ancilla, reused);
                    *ancilla = reused;
                } else {
                    if *ancilla >= max_ancilla_used {
                        max_ancilla_used = *ancilla + 1;
                    }
                }
            }
            TQCInstruction::CNOT { control, target } => {
                if let Some(&remapped) = remap.get(target) {
                    *target = remapped;
                }
                let _ = control; // control qubit is a data qubit, not remapped
            }
            TQCInstruction::Measure { qubit, .. } => {
                if *qubit >= base_ancilla {
                    if let Some(&remapped) = remap.get(qubit) {
                        free_ancillas.push(remapped);
                        *qubit = remapped;
                    } else {
                        free_ancillas.push(*qubit);
                    }
                }
            }
            TQCInstruction::ConditionalCorrection { .. } => {
            }
            _ => {}
        }
    }

    program.n_ancillas = max_ancilla_used - program.n_qubits;
}

#[cfg(test)]
mod tests {
    use super::super::tqc::*;
    use super::*;
    use crate::ascent::lambdas::l066_1::braiding_verifier::BraidWord;

    #[test]
    fn test_t_t_merges_to_s() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TGate(0));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 2);
        assert_eq!(circuit.gates.len(), 1);
        assert_eq!(circuit.gates[0], QuantumGate::SGate(0));
    }

    #[test]
    fn test_tdg_tdg_merges_to_sdg() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TDagger(0));
        circuit.push(QuantumGate::TDagger(0));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 2);
        assert_eq!(circuit.gates.len(), 1);
        assert_eq!(circuit.gates[0], QuantumGate::SDagger(0));
    }

    #[test]
    fn test_t_tdg_cancels() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TDagger(0));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 2);
        assert_eq!(circuit.gates.len(), 0);
    }

    #[test]
    fn test_different_qubits_no_merge() {
        let mut circuit = QuantumCircuit::new(2);
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TGate(1));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 0);
        assert_eq!(circuit.gates.len(), 2);
    }

    #[test]
    fn test_interleaved_no_merge() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 0, "T gates separated by H should not merge");
        assert_eq!(circuit.gates.len(), 3);
    }

    #[test]
    fn test_chain_reduction() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::TGate(0));
        let eliminated = optimize_t_count(&mut circuit);
        assert_eq!(eliminated, 4);
        assert_eq!(circuit.gates.len(), 2); // S, S
        assert!(circuit.gates.iter().all(|g| *g == QuantumGate::SGate(0)));
    }

    #[test]
    fn test_merge_clifford_runs_concatenates() {
        let mut word1 = BraidWord::identity(4);
        word1.push_sigma(0);
        let mut word2 = BraidWord::identity(4);
        word2.push_sigma(1);

        let mut prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 0,
            instructions: vec![
                TQCInstruction::Braid {
                    qubit: 0,
                    word: word1,
                },
                TQCInstruction::Braid {
                    qubit: 0,
                    word: word2,
                },
            ],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        merge_clifford_runs(&mut prog);
        assert_eq!(prog.instructions.len(), 1);
        if let TQCInstruction::Braid { word, .. } = &prog.instructions[0] {
            assert_eq!(
                word.generators.len(),
                2,
                "Should have merged two generators"
            );
        } else {
            panic!("Expected Braid instruction");
        }
    }

    #[test]
    fn test_merge_different_qubits_no_merge() {
        let mut word1 = BraidWord::identity(4);
        word1.push_sigma(0);
        let mut word2 = BraidWord::identity(4);
        word2.push_sigma(1);

        let mut prog = TQCProgram {
            n_qubits: 2,
            n_ancillas: 0,
            instructions: vec![
                TQCInstruction::Braid {
                    qubit: 0,
                    word: word1,
                },
                TQCInstruction::Braid {
                    qubit: 1,
                    word: word2,
                },
            ],
            t_count: 0,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        merge_clifford_runs(&mut prog);
        assert_eq!(
            prog.instructions.len(),
            2,
            "Different qubits should not merge"
        );
    }

    #[test]
    fn test_schedule_ancillas_reuse() {
        let mut prog = TQCProgram {
            n_qubits: 1,
            n_ancillas: 3,
            instructions: vec![
                TQCInstruction::PrepareMagicState {
                    ancilla: 1,
                    rounds: 1,
                },
                TQCInstruction::CNOT {
                    control: 0,
                    target: 1,
                },
                TQCInstruction::Measure {
                    qubit: 1,
                    basis: MeasurementBasis::Computational,
                },
                TQCInstruction::PrepareMagicState {
                    ancilla: 2,
                    rounds: 1,
                },
                TQCInstruction::CNOT {
                    control: 0,
                    target: 2,
                },
                TQCInstruction::Measure {
                    qubit: 2,
                    basis: MeasurementBasis::Computational,
                },
            ],
            t_count: 2,
            l1_budget: 0.0,
            regime_boundaries: vec![],
        };

        schedule_ancillas(&mut prog);

        if let TQCInstruction::PrepareMagicState { ancilla, .. } = &prog.instructions[3] {
            assert_eq!(
                *ancilla, 1,
                "Second magic state should reuse ancilla 1, got {}",
                ancilla
            );
        }
    }
}
