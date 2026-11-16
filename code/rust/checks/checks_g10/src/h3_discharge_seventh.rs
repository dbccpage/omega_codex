//! Seventh counted distance, found by search.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `lean4/Seventh/Step.lean`, `lean4/Seventh/Cost.lean`,
//! `paper/seventh/claim_ledger.md`, `code/seventh/cost.py`.
//!
//! Task: reach `n` terms and `m` assertions from `(0, 0)`.
//! Comparison class: add a term, or add an assertion when a term is present.
//! Cost measure: the number of changes the search records.
//! States with a term count above the goal are left unexpanded.

use std::collections::{BTreeSet, VecDeque};

fn bfs(start_n: u8, start_m: u8, goal_n: u8, goal_m: u8) -> Option<u8> {
    let bound = goal_n;
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    queue.push_back((start_n, start_m, 0u16));
    seen.insert((start_n, start_m));
    while let Some((i, j, d)) = queue.pop_front() {
        if i == goal_n && j == goal_m {
            return u8::try_from(d).ok();
        }
        let Some(next_d) = d.checked_add(1) else {
            continue;
        };
        if i < bound {
            let next = (i + 1, j);
            if seen.insert(next) {
                queue.push_back((next.0, next.1, next_d));
            }
        }
        if i > 0 && j < goal_m {
            let next = (i, j + 1);
            if seen.insert(next) {
                queue.push_back((next.0, next.1, next_d));
            }
        }
    }
    None
}

pub fn seventh_distance(n: u8, m: u8) -> Option<u8> {
    bfs(0, 0, n, m)
}

pub fn seventh_distance_from(n0: u8, m0: u8, n: u8, m: u8) -> Option<u8> {
    bfs(n0, m0, n, m)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_empty_is_the_sum() {
        let samples = [
            (0u8, 0u8),
            (1, 0),
            (4, 0),
            (2, 3),
            (5, 1),
            (3, 0),
            (1, 7),
            (6, 2),
        ];
        for (n, m) in samples {
            assert_eq!(seventh_distance(n, m), Some(n + m));
        }
    }

    #[test]
    fn no_assertion_without_a_term() {
        assert_eq!(seventh_distance(0, 1), None);
        assert_eq!(seventh_distance(0, 4), None);
        assert_eq!(seventh_distance(0, 9), None);
    }

    #[test]
    fn from_a_term_is_added_terms_plus_assertions() {
        let rows = [
            (1u8, 0u8, 0u8),
            (1, 2, 3),
            (2, 0, 4),
            (3, 1, 0),
            (4, 2, 2),
            (2, 0, 5),
        ];
        for (n0, added_terms, added_assertions) in rows {
            let goal_n = n0 + added_terms;
            let goal_m = added_assertions;
            assert_eq!(
                seventh_distance_from(n0, 0, goal_n, goal_m),
                Some(added_terms + added_assertions)
            );
        }
    }
}
