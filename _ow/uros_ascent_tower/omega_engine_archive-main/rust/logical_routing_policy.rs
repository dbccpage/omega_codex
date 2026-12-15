//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct LogicalRoutingPolicy<F> {
    pub sat_constraint_evaluator: F,
}

impl<S, C, F> SearchPolicy<S, C> for LogicalRoutingPolicy<F>
where
    F: Fn(&C) -> bool,
{
    fn propose(&mut self, _state: &S, candidates: Vec<C>) -> Vec<C> {
        // Suppress candidates that fail internal logical constraints prior to descent.
        // This is a pure scheduling filter and does not assign correctness validation limits.
        let mut filtered = Vec::new();
        for cand in candidates {
            if (self.sat_constraint_evaluator)(&cand) {
                filtered.push(cand);
            }
        }
        filtered
    }
}
