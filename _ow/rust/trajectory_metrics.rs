use crate::obstruction_engine::types::alternating_projection_dtos::ProjectionStep;

pub fn compute_step_delta_variation(steps: &[ProjectionStep]) -> f64 {
    if steps.len() < 2 {
        return 0.0;
    }

    (1..steps.len())
        .map(|i| {
            let prev_delta = (steps[i - 1].phi_after - steps[i - 1].phi_before).abs();
            let curr_delta = (steps[i].phi_after - steps[i].phi_before).abs();
            (curr_delta - prev_delta).abs()
        })
        .sum()
}
