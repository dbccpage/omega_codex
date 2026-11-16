//! Performed checks for the H3 account carriers.
//!
//! Each function walks the same changes the Lean account names.
//! A test compares the walk's length, or the computed count, with the cost
//! measure stated on that account. Pin `dbccpage/H3V7N5QF` at
//! `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Seventh {
    pub n: u8,
    pub m: u8,
}

/// Breadth-first length of a seventh-seed walk from the empty state.
/// States are kept inside `0 ..= cap` so the search is finite.
pub fn seventh_distance(target: Seventh, cap: u8) -> Option<usize> {
    let start = Seventh { n: 0, m: 0 };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = Vec::new();
        if s.n < cap {
            next.push(Seventh { n: s.n + 1, m: s.m });
        }
        if s.n > 0 && s.m < cap {
            next.push(Seventh { n: s.n, m: s.m + 1 });
        }
        if s.m > 0 {
            next.push(Seventh { n: s.n, m: s.m - 1 });
        }
        if s.n > 1 {
            next.push(Seventh { n: s.n - 1, m: s.m });
        }
        for t in next {
            if seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Tag {
    Add,
    Remove,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fourteenth {
    pub n: u8,
    pub loops: u8,
    pub tag: Tag,
}

pub fn fourteenth_distance(target: Fourteenth, cap: u8) -> Option<usize> {
    let start = Fourteenth { n: 0, loops: 0, tag: Tag::Add };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = vec![Fourteenth { n: s.n.saturating_add(1).min(cap), loops: s.loops, tag: Tag::Add }];
        if s.n > 0 && s.loops < cap {
            next.push(Fourteenth { n: s.n, loops: s.loops + 1, tag: Tag::Add });
        }
        if s.loops > 0 {
            next.push(Fourteenth { n: s.n, loops: s.loops - 1, tag: Tag::Remove });
        }
        if s.n > 1 {
            next.push(Fourteenth { n: s.n - 1, loops: s.loops, tag: Tag::Add });
        }
        for t in next {
            if t.n <= cap && seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fifteenth {
    pub n: u8,
    pub admitted: bool,
}

pub fn fifteenth_distance(target: Fifteenth, cap: u8) -> Option<usize> {
    let start = Fifteenth { n: 0, admitted: false };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = vec![
            Fifteenth { n: s.n.saturating_add(1).min(cap), admitted: false },
            Fifteenth { n: s.n, admitted: false },
            Fifteenth { n: s.n, admitted: true },
        ];
        if s.n > 0 {
            next.push(Fifteenth { n: s.n - 1, admitted: false });
        }
        for t in next {
            if t.n <= cap && seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

pub fn coarse(mr: u32, ms: u32) -> u32 {
    mr + ms
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Recorded {
    pub n: u8,
    pub tagged: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TwelfthKind {
    AddTerm,
    AddAssertion,
    Remove,
    Identify,
}

pub fn twelfth_perform(s: Recorded, k: TwelfthKind) -> Recorded {
    match k {
        TwelfthKind::AddTerm => Recorded { n: s.n + 1, tagged: s.tagged },
        TwelfthKind::AddAssertion | TwelfthKind::Remove => s,
        TwelfthKind::Identify => Recorded { n: s.n.saturating_sub(1), tagged: true },
    }
}

pub fn twelfth_run(mut s: Recorded, ks: &[TwelfthKind]) -> Recorded {
    for k in ks {
        s = twelfth_perform(s, *k);
    }
    s
}

pub fn determines(m: u32, w0: u32, w1: u32) -> bool {
    m == 0 || w0 != w1
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Written {
    pub atom: (u8, u8),
    pub a: u8,
    pub b: u8,
}

pub fn letter_past(n: u32) -> (u32, u32) {
    (0, n + 1)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PartialState {
    pub n: u8,
    pub pair: Option<(u8, u8)>,
}

fn rewrite(old: u8, survivor: u8, t: u8) -> u8 {
    if t == old { survivor } else { t }
}

pub fn nineteenth_rewrite(s: PartialState, old: u8, survivor: u8) -> PartialState {
    match s.pair {
        None => s,
        Some((x, y)) => PartialState {
            n: s.n,
            pair: Some((rewrite(old, survivor, x), rewrite(old, survivor, y))),
        },
    }
}

/// Least term-count among states reached in at most `depth` nineteenth changes.
pub fn nineteenth_min_terms(start: PartialState, depth: usize) -> u8 {
    fn walk(s: PartialState, left: usize, best: &mut u8) {
        if s.n < *best {
            *best = s.n;
        }
        if left == 0 {
            return;
        }
        let branches = [
            PartialState { n: s.n + 1, pair: s.pair },
            PartialState { n: s.n, pair: Some((0, 1)) },
            PartialState { n: s.n, pair: None },
            nineteenth_rewrite(s, 0, 1),
        ];
        for t in branches {
            walk(t, left - 1, best);
        }
    }
    let mut best = start.n;
    walk(start, depth, &mut best);
    best
}

pub fn added_count(n: i64, assertions: i64, given_n: i64, given_a: i64) -> i64 {
    (n + assertions) - (given_n + given_a)
}

pub fn binom(n: u32, k: u32) -> u32 {
    match k {
        0 => 1,
        _ => match n {
            0 => 0,
            _ => binom(n - 1, k - 1) + binom(n - 1, k),
        },
    }
}

pub fn pair_count(n: u32) -> u32 {
    match n {
        0 => 0,
        _ => pair_count(n - 1) + (n - 1),
    }
}

pub fn spike(a: u32, b: u32, i: u32, j: u32) -> i64 {
    if i == a && j == b { 1 } else { 0 }
}

pub fn hol(e: impl Fn(u32, u32) -> i64, x: u32, y: u32, z: u32) -> i64 {
    e(x, y) + e(y, z) - e(x, z)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    pub n: u8,
    pub asserted: bool,
    pub legal: bool,
}

pub fn twentyfirst_identify(s: Refused) -> Refused {
    Refused { n: s.n.saturating_sub(1), asserted: false, legal: false }
}

pub fn twentyfirst_add(s: Refused) -> Refused {
    Refused { n: s.n + 1, ..s }
}

pub fn twentyfirst_remove(s: Refused) -> Refused {
    Refused { asserted: false, ..s }
}
