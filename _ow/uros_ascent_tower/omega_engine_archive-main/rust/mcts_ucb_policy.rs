//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;

pub struct MctsUcbPolicy<F> {
    pub exploration_constant: f64,
    pub extract_stats: F,
}

impl<S, C, F> SearchPolicy<S, C> for MctsUcbPolicy<F>
where
    F: Fn(&C) -> (f64, u32, u32), // Returns (win_score, visits, parent_visits)
{
    fn propose(&mut self, _state: &S, mut candidates: Vec<C>) -> Vec<C> {
        candidates.sort_by(|a, b| {
            let (wa, na, np) = (self.extract_stats)(a);
            let (wb, nb, _) = (self.extract_stats)(b);

            let ucb_a = if na == 0 {
                std::f64::MAX
            } else {
                (wa / na as f64) + self.exploration_constant * ((np as f64).ln() / na as f64).sqrt()
            };
            let ucb_b = if nb == 0 {
                std::f64::MAX
            } else {
                (wb / nb as f64) + self.exploration_constant * ((np as f64).ln() / nb as f64).sqrt()
            };

            ucb_b
                .partial_cmp(&ucb_a)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        candidates
    }
}
