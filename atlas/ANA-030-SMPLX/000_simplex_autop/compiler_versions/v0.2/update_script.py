import re

# Update tqc_distill.rs
with open('tqc_distill.rs', 'r') as f:
    tqc_distill_code = f.read()

distill_replacements = [
    (r"pub struct DistillationProtocol \{[\s\S]*?output_error: f64,\n\}",
     "pub struct DistillationProtocol {\n    pub input_states: usize,\n    pub output_states: usize,\n    pub rounds: usize,\n    pub input_error: f64,\n    pub output_error: f64,\n    pub qubit_cost: usize,\n    pub factory_depth: usize,\n    pub success_probability: f64,\n}\n\n#[derive(Debug, Clone, Serialize, Deserialize)]\npub enum DistillationFailure {\n    PhysicalErrorTooHigh,\n    TargetUnreachable,\n}"),
    
    (r"pub fn compute_distillation_rounds\([\s\S]*?\) -> DistillationProtocol \{",
     "pub fn compute_distillation_rounds(\n    target_error: f64,\n    physical_fidelity: f64,\n) -> Result<DistillationProtocol, DistillationFailure> {"),

    (r"    let input_error = 1\.0 - physical_fidelity;[\s\S]*?output_error: current_error,\n    \}",
     """    let input_error = 1.0 - physical_fidelity;

    if input_error > 0.01 {
        return Err(DistillationFailure::PhysicalErrorTooHigh);
    }

    let mut log_p = if input_error > 0.0 { input_error.ln() } else { -f64::INFINITY };
    let log_35 = 35.0f64.ln();
    let log_target = if target_error > 0.0 { target_error.ln() } else { -f64::INFINITY };
    let mut rounds = 0usize;
    const MAX_ROUNDS: usize = 10;

    while log_p > log_target && rounds < MAX_ROUNDS {
        log_p = log_35 + 3.0 * log_p;
        rounds += 1;
    }

    if rounds == MAX_ROUNDS && log_p > log_target {
        return Err(DistillationFailure::TargetUnreachable);
    }

    if rounds == 0 && input_error > target_error {
        rounds = 1;
        log_p = log_35 + 3.0 * input_error.ln();
    }

    let current_error = log_p.exp();

    let qubit_cost = if rounds == 0 { 1 } else { 15usize.pow(rounds as u32) * 5 };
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
    })"""),
     
    (r"    vec\!\[[\s\S]*?CliffordCorrection::SGate,\n        \},\n    \]",
"""    vec![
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
            correction: CliffordCorrection::SDagger,
        },
    ]""")
]

for pat, rep in distill_replacements:
    tqc_distill_code = re.sub(pat, rep, tqc_distill_code, count=1)

tqc_distill_code = tqc_distill_code.replace("let protocol = compute_distillation_rounds(1e-10, 0.999);", "let protocol = compute_distillation_rounds(1e-10, 0.999).unwrap();")
tqc_distill_code = tqc_distill_code.replace("let protocol = compute_distillation_rounds(1e-6, 1.0);", "let protocol = compute_distillation_rounds(1e-6, 1.0).unwrap();")
tqc_distill_code = tqc_distill_code.replace("let protocol = compute_distillation_rounds(1.0, 1.0 - p);", "let protocol = compute_distillation_rounds(1.0, 1.0 - p).unwrap();")

tqc_distill_code = re.sub(
    r"assert!\(matches!\([\s\S]*?GateTeleport \{[\s\S]*?\}\)\);",
    "assert!(matches!(\n            instrs[1],\n            TQCInstruction::CNOT {\n                control: 0,\n                target: 5,\n            }\n        ));",
    tqc_distill_code
)

tqc_distill_code = re.sub(
    r"ClassicalCorrection \{\n *qubit: 0,\n *correction: CliffordCorrection::SGate,\n *\}\)\);",
    "ConditionalCorrection {\n                measurement_qubit: 5,\n                target_qubit: 0,\n                correction: CliffordCorrection::SDagger,\n            }\n        ));",
    tqc_distill_code
)

with open('tqc_distill.rs', 'w') as f:
    f.write(tqc_distill_code)

# Update tqc.rs
with open('tqc.rs', 'r') as f:
    tqc_code = f.read()

tqc_replacements = [
    (r"GateTeleport \{\n *target: usize,\n *ancilla: usize,\n *\},",
     "CNOT {\n        control: usize,\n        target: usize,\n    },"),
    (r"    ClassicalCorrection \{\n *qubit: usize,\n *correction: CliffordCorrection,\n *\},",
     "    ConditionalCorrection {\n        measurement_qubit: usize,\n        target_qubit: usize,\n        correction: CliffordCorrection,\n    },"),
    (r"instruction_index: instructions\.len\(\)", "instruction_index: instructions.len()"),
    (r"let error_rate = noise_params.target_t_error\(\);\n                let protocol =\n                    compute_distillation_rounds\(target_error, noise_params.physical_gate_fidelity\);\n", ""),
]

for pat, rep in tqc_replacements:
    tqc_code = re.sub(pat, rep, tqc_code, count=1)

# specific replace for compile loop
tqc_code = tqc_code.replace("                let protocol =\n                    compute_distillation_rounds(target_error, noise_params.physical_gate_fidelity);", "                let protocol =\n                    compute_distillation_rounds(target_error, noise_params.physical_gate_fidelity)\n                        .map_err(|_| CompilationError::DistillationInfeasible { target_error, best_error: 1.0 })?;")

# specific replace for CNOT in compile loop (if present)
tqc_code = tqc_code.replace("instructions.push(TQCInstruction::ClassicalCorrection {\n                    qubit: *target,\n                    correction: CliffordCorrection::PauliZ,\n                });", "instructions.push(TQCInstruction::ConditionalCorrection {\n                    measurement_qubit: *control,\n                    target_qubit: *target,\n                    correction: CliffordCorrection::PauliZ,\n                });")


with open('tqc.rs', 'w') as f:
    f.write(tqc_code)
