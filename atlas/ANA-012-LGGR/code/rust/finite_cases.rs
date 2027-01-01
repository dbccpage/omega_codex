//! Two-point refinement floors.
//!
//! Spread on a fiber is max target minus min target. The floor is the max spread,
//! or 0 when the table is empty. AuthorityEffect: None.

use std::collections::BTreeMap;

fn max_fiber_spread(table: &[(i64, i64)]) -> i64 {
    let mut bounds: BTreeMap<i64, (i64, i64)> = BTreeMap::new();
    for &(observation, target) in table {
        let entry = bounds.entry(observation).or_insert((target, target));
        entry.0 = entry.0.min(target);
        entry.1 = entry.1.max(target);
    }
    bounds
        .values()
        .map(|(low, high)| high - low)
        .max()
        .unwrap_or(0)
}

/// Coarse `[(0, 0), (0, 1)]` floors at 1. Refined `[(0, 0), (1, 1)]` floors at 0.
pub fn refinement_floors() -> (i64, i64) {
    (
        max_fiber_spread(&[(0, 0), (0, 1)]),
        max_fiber_spread(&[(0, 0), (1, 1)]),
    )
}

#[cfg(test)]
mod tests {
    #[test]
    fn refinement_floors_two_point() {
        // Coarse [(0, 0), (0, 1)] has spread 1. Refined [(0, 0), (1, 1)] has spread 0.
        assert_eq!(super::refinement_floors(), (1, 0));
    }
}
