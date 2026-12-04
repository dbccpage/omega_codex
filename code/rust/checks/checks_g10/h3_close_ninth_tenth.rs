//! Close for the ninth two-relation count and the tenth tagged cost C-L2.
//!
//! Pin `H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/ninth/paper.md` (D11), `paper/ninth/claim_ledger.md`,
//! `paper/tenth/paper.md` (D12), `paper/tenth/claim_ledger.md` (C-L2),
//! `lean4/Ninth/Compare.lean`, `lean4/Tenth/Compare.lean`,
//! `fm/lean/WitnessedDifference/H3SeedNinthTenth.lean`,
//! `evidence/ninth/counts.csv`, `evidence/tenth/tagged.json`.
//!
//! Ninth task: evaluate the two-term closed form at every total, including 7 and 8.
//! Ninth comparison class: orbits of eight multiplicities under swapping the two terms.
//! Ninth cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.
//! This count is not a minimum. Integer division is not linear.
//! The orbit walk is `checks_g10::h3_accounts::relation_orbit_counts` and
//! `relation_burnside_counts`. This module does not copy that walk.
//! `h3_accounts::two_term_orbits` is the twenty-fourth L1 4-tuple reversal
//! (18 at total 2). It is not this count (20 at total 2).
//!
//! Tenth task: reach the one-term state tagged clearable from the empty state
//! tagged nothing-left.
//! Tenth comparison class: add a term, add an atom, remove one asserted atom,
//! identify two terms. The outgoing tag is the outcome of that step.
//! Tenth cost measure: the number of tagged steps. The minimum is 3.
//! The one-term state tagged nothing-left costs 1.
//! OWE-36 is totality of the three-outcome classification. It is not discharged.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// `C(n, k)` by the multiplicative recurrence. Not an orbit walk.
pub fn comb(n: u64, mut k: u64) -> u64 {
    if k > n {
        return 0;
    }
    k = k.min(n - k);
    let mut acc = 1u64;
    for i in 0..k {
        acc = acc * (n - i) / (i + 1);
    }
    acc
}

/// Ninth two-term closed form. The even term is added before the division.
pub fn two_term_closed_form(t: u64) -> u64 {
    let fixed = if t % 2 == 0 { comb(t / 2 + 3, 3) } else { 0 };
    (comb(t + 7, 7) + fixed) / 2
}

/// Round `r` with at most two terms, in the pin's closed form. Not a minimum.
pub fn round_at_most_two(r: u64) -> u64 {
    let mut out = u64::from(r == 0);
    if r >= 1 {
        out += r;
    }
    if r >= 2 {
        let even = if r % 2 == 0 { comb(r / 2 + 2, 3) } else { 0 };
        out += (comb(r + 5, 7) + even) / 2;
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Tag {
    NothingLeft,
    Clearable,
    Uncleared,
}

pub type Atom = (u8, u8, u8);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Tagged {
    pub n: u8,
    pub atoms: Vec<Atom>,
    pub tag: Tag,
}

pub fn start() -> Tagged {
    Tagged { n: 0, atoms: Vec::new(), tag: Tag::NothingLeft }
}

pub fn one_term_nothing() -> Tagged {
    Tagged { n: 1, atoms: Vec::new(), tag: Tag::NothingLeft }
}

pub fn one_term_clearable() -> Tagged {
    Tagged { n: 1, atoms: Vec::new(), tag: Tag::Clearable }
}

fn bare(atoms: &[Atom], term: u8) -> bool {
    atoms.iter().all(|&(_, x, y)| x != term && y != term)
}

fn glue(v: u8, low: u8, high: u8) -> u8 {
    let v = if v == high { low } else { v };
    if v > high { v - 1 } else { v }
}

/// Outgoing tag only. The incoming tag is not an input.
pub fn tagged_neighbours(st: &Tagged) -> Vec<Tagged> {
    let mut out = Vec::new();
    out.push(Tagged { n: st.n + 1, atoms: st.atoms.clone(), tag: Tag::NothingLeft });
    for q in 0..2u8 {
        for x in 0..st.n {
            for y in 0..st.n {
                let mut atoms = st.atoms.clone();
                atoms.push((q, x, y));
                atoms.sort_unstable();
                out.push(Tagged { n: st.n, atoms, tag: Tag::NothingLeft });
            }
        }
    }
    let mut seen = BTreeSet::new();
    for a in &st.atoms {
        if seen.insert(*a) {
            let mut atoms = st.atoms.clone();
            let pos = atoms.iter().position(|b| b == a).expect("atom present");
            atoms.remove(pos);
            out.push(Tagged { n: st.n, atoms, tag: Tag::Clearable });
        }
    }
    for x in 0..st.n {
        for y in (x + 1)..st.n {
            let mut atoms: Vec<Atom> =
                st.atoms.iter().map(|&(q, a, b)| (q, glue(a, x, y), glue(b, x, y))).collect();
            atoms.sort_unstable();
            let tag = if bare(&st.atoms, x) || bare(&st.atoms, y) {
                Tag::Clearable
            } else {
                Tag::Uncleared
            };
            out.push(Tagged { n: st.n - 1, atoms, tag });
        }
    }
    out
}

/// Shortest tagged sequence, or `None` if none has length `<= bound`.
pub fn tagged_distance(start: &Tagged, goal: &Tagged, bound: u8) -> Option<u8> {
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(start.clone(), 0u8);
    queue.push_back(start.clone());
    while let Some(st) = queue.pop_front() {
        let d = dist[&st];
        if st == *goal {
            return Some(d);
        }
        if d == bound {
            continue;
        }
        for nxt in tagged_neighbours(&st) {
            if dist.insert(nxt.clone(), d + 1).is_none() {
                queue.push_back(nxt);
            }
        }
    }
    None
}

/// States reached in at most `bound` steps, with their distances.
pub fn tagged_ball(start: &Tagged, bound: u8) -> BTreeMap<Tagged, u8> {
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(start.clone(), 0u8);
    queue.push_back(start.clone());
    while let Some(st) = queue.pop_front() {
        let d = dist[&st];
        if d == bound {
            continue;
        }
        for nxt in tagged_neighbours(&st) {
            if dist.insert(nxt.clone(), d + 1).is_none() {
                queue.push_back(nxt);
            }
        }
    }
    dist
}

/// Two terms and the assertion `0 r 1`, identified. The tag is uncleared.
/// One example is not the claim that every change has one of the three outcomes.
pub fn cross_assertion_identify() -> Tagged {
    let st = Tagged { n: 2, atoms: vec![(0, 0, 1)], tag: Tag::NothingLeft };
    tagged_neighbours(&st)
        .into_iter()
        .find(|nxt| nxt.n == 1 && nxt.atoms == vec![(0, 0, 0)])
        .expect("identifying 0 with 1 sends the cross assertion to a loop")
}
