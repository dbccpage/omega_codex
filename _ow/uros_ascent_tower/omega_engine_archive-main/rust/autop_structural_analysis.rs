use crate::obstruction_engine::pipeline::omega_engine_autopoietic_pipeline::CompositionTrace;

#[derive(Debug, Clone)]
pub struct StructuralDiagnostics {
    pub step_count: usize,
    pub descent_steps: usize,
    pub non_descent_steps: usize,
    pub lift_usage_count: usize,
    pub final_phi_observed: Option<f64>,
}

pub fn analyze_trace(trace: &CompositionTrace) -> StructuralDiagnostics {
    let descent_steps = trace
        .steps
        .iter()
        .filter(|s| s.phi_after < s.phi_before)
        .count();

    let step_count = trace.steps.len();

    let lift_usage_count = trace.steps.iter().filter(|s| s.used_lift).count();

    StructuralDiagnostics {
        step_count,
        descent_steps,
        non_descent_steps: step_count - descent_steps,
        lift_usage_count,
        final_phi_observed: trace.steps.last().map(|s| s.phi_after),
    }
}
