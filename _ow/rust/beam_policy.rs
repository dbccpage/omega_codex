//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct BeamPolicy<F> {
    pub beam_width: usize,
    pub heuristic: F,
}

impl<S, C, F> SearchPolicy<S, C> for BeamPolicy<F>
where
    F: Fn(&C) -> f64,
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        candidates.sort_by(|a, b| {
            let val_b = (self.heuristic)(b);
            let val_a = (self.heuristic)(a);
            val_b
                .partial_cmp(&val_a)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        candidates.truncate(self.beam_width);
        candidates
    }
}
