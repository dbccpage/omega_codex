//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct AnnealingPolicy<F> {
    pub temperature: f64,
    pub extract_energy: F,
}

impl<S, C, F> SearchPolicy<S, C> for AnnealingPolicy<F>
where
    F: Fn(&C) -> f64,
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        candidates.sort_by(|a, b| {
            let e_a = (self.extract_energy)(a);
            let e_b = (self.extract_energy)(b);
            // In a deterministic setting, order based on a Boltzmann scaling logic surrogate.
            let metric_a = e_a / self.temperature.max(1e-10);
            let metric_b = e_b / self.temperature.max(1e-10);
            metric_a
                .partial_cmp(&metric_b)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        candidates
    }
}
