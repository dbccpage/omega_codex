/// TQC Reducer / Circuit Normalizer
///
/// Algebraic role:
///   optimize_t_count   — circuit word reducer using local rewrite rules (T·T → S, T·T† → I)
///   merge_clifford_runs — braid-word monoid concatenation
///   schedule_ancillas   — resource-index quotient / lifetime reuse
///
/// Classification:
///   NOT a Φ₁ reducer.  NOT an h₁ reducer.
///   These reducers may reduce circuit cost.
///   They must NOT decide search acceptance.
///   Search acceptance still goes through: Φ₁ / Ξ / evaluate_candidate_step.
///
/// Belongs under: engine/tqc/reducers (not canonical obstruction reducers).

use crate::obstruction_engine::types::{QuantumCircuit, QuantumGate, TQCInstruction, TQCProgram};

/// Certificate returned by TQC reduction passes.
/// Proves what was reduced without claiming search authority.
#[derive(Debug, Clone)]
pub struct TqcReductionReport {
    pub t_gates_before: usize,
    pub t_gates_after: usize,
    pub gates_before: usize,
    pub gates_after: usize,
    pub ancillas_before: usize,
    pub ancillas_after: usize,
    /// True iff all rewrites are semantics-preserving identities.
    pub semantics_preserved: bool,
}

fn count_t_gates(gates: &[QuantumGate]) -> usize {
    gates
        .iter()
        .filter(|g| matches!(g, QuantumGate::TGate(_) | QuantumGate::TDagger(_)))
        .count()
}

/// Optimize T-gate count via local rewrite rules.
/// Returns a certificate documenting what was reduced.
pub fn optimize_t_count(circuit: &mut QuantumCircuit) -> TqcReductionReport {
    let gates_before = circuit.gates.len();
    let t_gates_before = count_t_gates(&circuit.gates);

    let mut optimized = true;
    while optimized {
        optimized = false;
        let mut new_gates = Vec::with_capacity(circuit.gates.len());
        let mut i = 0;

        while i < circuit.gates.len() {
            if i + 1 < circuit.gates.len() {
                match (&circuit.gates[i], &circuit.gates[i + 1]) {
                    // T · T = S
                    (QuantumGate::TGate(q1), QuantumGate::TGate(q2)) if q1 == q2 => {
                        new_gates.push(QuantumGate::SGate(*q1));
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    // T† · T† = S†
                    (QuantumGate::TDagger(q1), QuantumGate::TDagger(q2)) if q1 == q2 => {
                        new_gates.push(QuantumGate::SDagger(*q1));
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    // T · T† = I  (annihilation)
                    (QuantumGate::TGate(q1), QuantumGate::TDagger(q2)) if q1 == q2 => {
                        optimized = true;
                        i += 2;
                        continue;
                    }
                    // T† · T = I  (annihilation)
                    (QuantumGate::TDagger(q1), QuantumGate::TGate(q2)) if q1 == q2 => {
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

    let t_gates_after = count_t_gates(&circuit.gates);
    let gates_after = circuit.gates.len();

    TqcReductionReport {
        t_gates_before,
        t_gates_after,
        gates_before,
        gates_after,
        ancillas_before: 0,
        ancillas_after: 0,
        semantics_preserved: true,
    }
}

/// Merge consecutive braid instructions on the same qubit (monoid concatenation).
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
                        for generator in &w2.generators {
                            combined_word.generators.push(generator.clone());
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

/// Schedule ancilla lifetimes for reuse (resource-index quotient).
pub fn schedule_ancillas(program: &mut TQCProgram) {
    if program.n_ancillas == 0 {
        return;
    }

    let ancillas_before = program.n_ancillas;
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
                } else if *ancilla >= max_ancilla_used {
                    max_ancilla_used = *ancilla + 1;
                }
            }
            TQCInstruction::CNOT { target, .. } => {
                if let Some(&remapped) = remap.get(target) {
                    *target = remapped;
                }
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
            TQCInstruction::ConditionalCorrection { .. }
            | TQCInstruction::Braid { .. }
            | TQCInstruction::MeasurementEntangle { .. } => {}
        }
    }

    program.n_ancillas = max_ancilla_used - program.n_qubits;
    let _ = TqcReductionReport {
        t_gates_before: 0,
        t_gates_after: 0,
        gates_before: 0,
        gates_after: 0,
        ancillas_before,
        ancillas_after: program.n_ancillas,
        semantics_preserved: true,
    };
}
