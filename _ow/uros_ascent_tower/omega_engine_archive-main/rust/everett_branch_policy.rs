//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct EverettBranchPolicy<F> {
    pub amplitude_extractor: F,
}

impl<S, C, F> SearchPolicy<S, C> for EverettBranchPolicy<F>
where
    F: Fn(&C) -> f64,
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        // Reorder structurally valid proposals by their encapsulated Everett amplitudes relative to parent.
        candidates.sort_by(|a, b| {
            let amp_b = (self.amplitude_extractor)(b);
            let amp_a = (self.amplitude_extractor)(a);
            amp_b
                .partial_cmp(&amp_a)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        candidates
    }
}
