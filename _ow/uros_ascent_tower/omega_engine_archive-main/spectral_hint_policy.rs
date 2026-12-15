//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct SpectralHintPolicy<F> {
    pub bottleneck_score: F,
}

impl<S, C, F> SearchPolicy<S, C> for SpectralHintPolicy<F>
where
    F: Fn(&C) -> f64,
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        // Prioritize candidates targeting algebraic bottlenecks (e.g. low Fiedler value eigenvectors)
        candidates.sort_by(|a, b| {
            let score_b = (self.bottleneck_score)(b);
            let score_a = (self.bottleneck_score)(a);
            score_b
                .partial_cmp(&score_a)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        candidates
    }
}
