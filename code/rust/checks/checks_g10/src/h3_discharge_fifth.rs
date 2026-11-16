//! Fifth discharge on one finite carrier.
//!
//! Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//! Sources: `paper/fifth/claim_ledger.md`, `lean4/Fifth/Cost.lean`,
//! `lean4/Fifth/Step.lean`, `code/fifth/cost.py`.
//!
//! Task: reach one term, both names on it, no assertions, from `n = 2`,
//! assertion `(0, 1)`, names `0` and `1`.
//! Comparison class: fifth changes with at most two terms
//! (no added loop, no identification of a related pair).
//! Cost measure: the number of changes, set beside `size + 2 * lost`.
//! `size` counts terms and assertion copies. `lost` is `2` when the names are
//! one term, else `1` when `(a, b)` is absent, else `0`.
//!
//! The no-bra two-term series is `1, 3, 5, 6` and then `2r`
//! (`code/fifth/evidence.py`, `two_term_round_count`).
//! The breadth-first count at `n <= 2` and rounds `<= 8` is the check.
//! The start has `bra` absent. A round `r` state may hold `1 + i` copies.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct St {
    n: u8,
    m01: u8,
    m10: u8,
    a: u8,
    b: u8,
}

fn given() -> St {
    St { n: 2, m01: 1, m10: 0, a: 0, b: 1 }
}

fn cleared() -> St {
    St { n: 1, m01: 0, m10: 0, a: 0, b: 0 }
}

fn merge(u: u8, v: u8, t: u8) -> u8 {
    if t == v {
        u
    } else if v < t {
        t - 1
    } else {
        t
    }
}

fn directed(s: &St, x: u8, y: u8) -> u8 {
    if s.n < 2 {
        0
    } else if x == 0 && y == 1 {
        s.m01
    } else if x == 1 && y == 0 {
        s.m10
    } else {
        0
    }
}

fn lost(s: &St) -> u32 {
    if s.a == s.b {
        2
    } else if directed(s, s.a, s.b) == 0 {
        1
    } else {
        0
    }
}

fn cost(s: &St) -> u32 {
    u32::from(s.n) + u32::from(s.m01) + u32::from(s.m10) + 2 * lost(s)
}

fn neighbors(s: &St, max_n: u8) -> Vec<St> {
    let mut out = Vec::new();
    if s.n < max_n {
        out.push(St { n: s.n + 1, ..*s });
    }
    if s.n >= 2 {
        out.push(St { m01: s.m01.saturating_add(1), ..*s });
        out.push(St { m10: s.m10.saturating_add(1), ..*s });
        if s.m01 > 0 {
            out.push(St { m01: s.m01 - 1, ..*s });
        }
        if s.m10 > 0 {
            out.push(St { m10: s.m10 - 1, ..*s });
        }
        if s.m01 == 0 && s.m10 == 0 {
            out.push(St {
                n: s.n - 1,
                m01: 0,
                m10: 0,
                a: merge(0, 1, s.a),
                b: merge(0, 1, s.b),
            });
        }
    }
    out
}

fn shortest(start: St, goal: St, max_n: u8, max_depth: u32) -> Option<u32> {
    let mut seen = BTreeSet::new();
    let mut q = VecDeque::new();
    seen.insert(start);
    q.push_back((start, 0u32));
    while let Some((s, d)) = q.pop_front() {
        if s == goal {
            return Some(d);
        }
        if d >= max_depth {
            continue;
        }
        for t in neighbors(&s, max_n) {
            if seen.insert(t) {
                q.push_back((t, d + 1));
            }
        }
    }
    None
}

/// `1` at round 0, `3` at round 1, `5` at round 2, then `2r`.
pub fn fifth_two_term_round(r: u32) -> u32 {
    match r {
        0 => 1,
        1 => 3,
        2 => 5,
        n => 2 * n,
    }
}

fn closed_parts(r: u32) -> u32 {
    let mut c = r + 1;
    if r >= 1 {
        c += 1;
    }
    if r == 2 {
        c += 1;
    }
    c + r.saturating_sub(2)
}

fn two_term_counts(max_round: u32) -> Vec<u32> {
    let start = given();
    let mut seen = BTreeSet::new();
    let mut q = VecDeque::new();
    let mut counts = vec![0u32; max_round as usize + 1];
    seen.insert(start);
    q.push_back((start, 0u32));
    counts[0] = 1;
    while let Some((s, d)) = q.pop_front() {
        if d >= max_round {
            continue;
        }
        for t in neighbors(&s, 2) {
            if seen.insert(t) {
                let nd = d + 1;
                counts[nd as usize] += 1;
                q.push_back((t, nd));
            }
        }
    }
    counts
}

/// The cleared walk's computed length equals `cost(cleared) - cost(given)`.
pub fn fifth_cleared_cost_gap() -> bool {
    let g = given();
    let c = cleared();
    let Some(dist) = shortest(g, c, 2, 8) else {
        return false;
    };
    cost(&c) == cost(&g) + 2 && dist == cost(&c) - cost(&g)
}

/// Fifth row D19 says the two readings give the same cost; on this one
/// bra-given identification the costs differ. This file does not assign
/// the row to another seed.
pub fn sum_loop() -> u32 {
    1 + 1
}

pub fn larger_loop() -> u32 {
    u32::max(1, 1)
}

/// One remaining term plus the loop multiplicity.
pub fn cost_of(loop_mult: u32) -> u32 {
    1 + loop_mult
}

pub fn sum_bare() -> u32 {
    1 + 0
}

pub fn larger_bare() -> u32 {
    u32::max(1, 0)
}

pub fn readings_differ_on_one_bra() -> bool {
    sum_loop() != larger_loop()
}

pub fn same_cost_fails_on_one_bra() -> bool {
    cost_of(sum_loop()) == 3
        && cost_of(larger_loop()) == 2
        && cost_of(sum_loop()) != cost_of(larger_loop())
}

pub fn bare_readings_agree() -> bool {
    sum_bare() == larger_bare()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn walk_length_is_the_cost_gap() {
        let g = given();
        let c = cleared();
        assert_eq!(shortest(g, c, 2, 8), Some(2));
        assert!(fifth_cleared_cost_gap());
        assert!(neighbors(&g, 2).iter().all(|t| *t != c));
        let bare = St { m01: 0, ..g };
        assert!(neighbors(&bare, 2).contains(&c));
        assert_eq!(cost(&c), cost(&g) + 2);
    }

    #[test]
    fn two_term_rounds_match_formula() {
        let counts = two_term_counts(8);
        for r in 0..=8u32 {
            assert_eq!(counts[r as usize], fifth_two_term_round(r), "round {r}");
        }
        for r in 0..=12u32 {
            assert_eq!(fifth_two_term_round(r), closed_parts(r));
        }
    }
}
