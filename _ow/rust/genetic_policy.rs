//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct GeneticPolicy<F> {
    pub fitness: F,
    pub survival_rate: f64,
}

impl<S, C, F> SearchPolicy<S, C> for GeneticPolicy<F>
where
    F: Fn(&C) -> f64,
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        candidates.sort_by(|a, b| {
            let fitness_b = (self.fitness)(b);
            let fitness_a = (self.fitness)(a);
            fitness_b
                .partial_cmp(&fitness_a)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let survival_count = ((candidates.len() as f64) * self.survival_rate).max(1.0) as usize;
        candidates.truncate(survival_count);
        candidates
    }
}
