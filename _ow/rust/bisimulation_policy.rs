//! Policy sandbox only.
//! This module may schedule proposals but must not decide acceptance.
//! Final state transition is exclusively DescentEvaluator over Φ₁ and Ξ.

use super::traits::SearchPolicy;
use std::collections::HashSet;

pub struct BisimulationPolicy<F> {
    pub seen_hashes: HashSet<u64>,
    pub hasher: F,
}

impl<S, C, F> SearchPolicy<S, C> for BisimulationPolicy<F>
where
    F: Fn(&C) -> u64,
{
    fn propose(&mut self, _state: &S, candidates: Vec<C>) -> Vec<C> {
        let mut novel = Vec::new();
        for cand in candidates {
            let hash = (self.hasher)(&cand);
            if self.seen_hashes.insert(hash) {
                novel.push(cand);
            }
        }
        novel
    }
}
