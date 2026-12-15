use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput;

#[derive(Debug, Clone)]
pub struct AmbiguityDiagnostics {
    pub plateau_width: f64,
    pub dual_slack: f64,
    pub convergence_cost: f64,
    pub support_entropy: f64,
    pub support_size: usize,
}

pub fn ambiguity_diagnostics(
    delta: &[f64],
    dual: &[f64],
    iterations: usize,
) -> AmbiguityDiagnostics {
    let support_indices: Vec<usize> = delta
        .iter()
        .enumerate()
        .filter(|(_, v)| v.abs() > 1e-6)
        .map(|(i, _)| i)
        .collect();

    let support_size = support_indices.len();
    let plateau_width = 0.0;
    let dual_slack = 0.0;
    let convergence_cost = (iterations as f64).ln_1p();
    let support_entropy = 0.0;

    AmbiguityDiagnostics {
        plateau_width,
        dual_slack,
        convergence_cost,
        support_entropy,
        support_size,
    }
}

pub fn ambiguity_from_solver_output(output: &L1HodgeCoreOutput) -> AmbiguityDiagnostics {
    ambiguity_diagnostics(
        &output.delta_irr,
        &output.dual_witness,
        output.diagnostics.iterations_executed,
    )
}
