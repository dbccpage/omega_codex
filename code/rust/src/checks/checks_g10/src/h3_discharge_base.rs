//! Finite account of the base answer table.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/xry/orbits.py`, `code/xry/explore.py`, `code/xry/cost.py`,
//! `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`.
//!
//! The six-term census and the exploration (cost of each reached state equals its
//! explored round, and answer failures are 0) stay in `h3_close_base_second`.
//! This module calls those functions and filters the three-orbit table by cost.
//!
//! Also on this carrier: the Bool obstruction for arb only and for arb plus bra,
//! and the four anchor figures `costA givenA = 3`, `costB givenB = 4`,
//! `lostA givenA = 0`, `lostB givenB = 0`.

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

/// `false` is name 0. `true` is name 1. `v` is replaced by `u`.
fn merge(u: bool, v: bool, x: bool) -> bool {
    if x == v { u } else { x }
}

/// Arb only: `0 r 1`, and not `1 r 0`.
pub fn arb_only(x: bool, y: bool) -> bool {
    !x && y
}

/// Arb and bra: the two off-diagonal atoms, and neither diagonal.
pub fn arb_and_bra(x: bool, y: bool) -> bool {
    x != y
}

fn image_loop(rel: fn(bool, bool) -> bool, u: bool, v: bool) -> bool {
    let q = |x: bool| merge(u, v, x);
    for x in [false, true] {
        for y in [false, true] {
            if rel(x, y) && q(x) == q(y) {
                return true;
            }
        }
    }
    false
}

pub fn identification_obstructed(rel: fn(bool, bool) -> bool, u: bool, v: bool) -> bool {
    image_loop(rel, u, v)
}

fn obstruction_matches(rel: fn(bool, bool) -> bool) -> bool {
    for u in [false, true] {
        for v in [false, true] {
            if identification_obstructed(rel, u, v) != (rel(u, v) || rel(v, u)) {
                return false;
            }
        }
    }
    true
}

/// Legal arb-only table: merging the two names loops, and the iff holds for every pair.
pub fn arb_only_obstruction_holds() -> bool {
    let rel = arb_only;
    !rel(false, false)
        && !rel(true, true)
        && rel(false, true)
        && !rel(true, false)
        && merge(false, true, false) == false
        && merge(false, true, true) == false
        && identification_obstructed(rel, false, true)
        && obstruction_matches(rel)
}

/// Legal arb-plus-bra table: both directions, and the iff holds for every pair.
pub fn arb_and_bra_obstruction_holds() -> bool {
    let rel = arb_and_bra;
    !rel(false, false)
        && !rel(true, true)
        && rel(false, true)
        && rel(true, false)
        && identification_obstructed(rel, false, true)
        && identification_obstructed(rel, true, false)
        && obstruction_matches(rel)
}

struct Anchor {
    a: u32,
    b: u32,
    n_terms: u32,
    atoms: &'static [(u32, u32)],
}

fn given_a() -> Anchor {
    Anchor {
        a: 0,
        b: 1,
        n_terms: 2,
        atoms: &[(0, 1)],
    }
}

fn given_b() -> Anchor {
    Anchor {
        a: 0,
        b: 1,
        n_terms: 2,
        atoms: &[(0, 1), (1, 0)],
    }
}

fn size(s: &Anchor) -> u32 {
    s.n_terms + s.atoms.len() as u32
}

fn miss(s: &Anchor, x: u32, y: u32) -> u32 {
    if s.atoms.contains(&(x, y)) { 0 } else { 1 }
}

fn lost_a(s: &Anchor) -> u32 {
    if s.a == s.b { 2 } else { miss(s, s.a, s.b) }
}

fn lost_b(s: &Anchor) -> u32 {
    if s.a == s.b {
        3
    } else {
        miss(s, s.a, s.b) + miss(s, s.b, s.a)
    }
}

fn cost_a(s: &Anchor) -> u32 {
    size(s) + 2 * lost_a(s)
}

fn cost_b(s: &Anchor) -> u32 {
    size(s) + 2 * lost_b(s)
}

pub fn cost_a_given_a() -> u32 {
    cost_a(&given_a())
}

pub fn cost_b_given_b() -> u32 {
    cost_b(&given_b())
}

pub fn lost_a_given_a() -> u32 {
    lost_a(&given_a())
}

pub fn lost_b_given_b() -> u32 {
    lost_b(&given_b())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base_discharge() {
        discharge_base();
        assert!(base_answer_table());
        assert!(arb_only_obstruction_holds());
        assert!(arb_and_bra_obstruction_holds());
        assert_eq!(cost_a_given_a(), 3);
        assert_eq!(cost_b_given_b(), 4);
        assert_eq!(lost_a_given_a(), 0);
        assert_eq!(lost_b_given_b(), 0);
    }
}
