//! Finite account of the base answer table.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/xry/orbits.py`, `code/xry/explore.py`, `code/xry/cost.py`,
//! `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`.
//!
//! The six-term census and the exploration (cost of each reached state equals its
//! explored round, and answer failures are 0) stay in `h3_close_base_second`.
//! This module calls those functions and filters the three-orbit table by cost.

use crate::h3_close_base_second;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Orbit {
    GivenA,
    GivenB,
    Looped,
}

fn cost_of(orbit: Orbit) -> u8 {
    match orbit {
        Orbit::GivenA | Orbit::GivenB => 0,
        Orbit::Looped => 1,
    }
}

fn orbits() -> [Orbit; 3] {
    [Orbit::GivenA, Orbit::GivenB, Orbit::Looped]
}

fn answers_at(cost: u8) -> Vec<Orbit> {
    orbits().into_iter().filter(|orbit| cost_of(*orbit) == cost).collect()
}

/// Cost 0 keeps the two anchors. Cost 1 keeps the loop. Built by filtering `orbits`.
pub fn base_answer_table() -> bool {
    answers_at(0) == vec![Orbit::GivenA, Orbit::GivenB]
        && answers_at(1) == vec![Orbit::Looped]
        && answers_at(2).is_empty()
}

pub fn discharge_base() {
    h3_close_base_second::base_orbit_census_matches_pin();
    h3_close_base_second::base_exploration_cost_answers_and_frontier();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base_discharge() {
        discharge_base();
        assert!(base_answer_table());
    }
}
