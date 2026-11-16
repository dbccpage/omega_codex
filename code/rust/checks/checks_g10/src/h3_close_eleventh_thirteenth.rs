//! Searches for the eleventh, twelfth, and thirteenth seeds.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! The eleventh walk labels ninth states by writings. The twelfth walk keeps the
//! identification record. The thirteenth walk sums the two relations and compares
//! that image with the one-relation search. Counts are sizes of those searches.
#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    R,
    S,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Change {
    pub kind: Kind,
    pub side: Side,
    pub x: usize,
    pub y: usize,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct DState {
    pub n: usize,
    pub r: Vec<u32>,
    pub s: Vec<u32>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct OneState {
    pub n: usize,
    pub mult: Vec<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LoopTag {
    Xx,
    Xy,
    Yx,
    Yy,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct RelRecord {
    pub loop_tags: Vec<LoopTag>,
    pub outgoing: Vec<(bool, bool)>,
    pub incoming: Vec<(bool, bool)>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct IdentRecord {
    pub r: RelRecord,
    pub s: RelRecord,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Recorded {
    pub state: DState,
    pub record: Option<IdentRecord>,
}

pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut used = vec![false; n];
    fn rec(n: usize, cur: &mut Vec<usize>, used: &mut [bool], out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if used[i] {
                continue;
            }
            used[i] = true;
            cur.push(i);
            rec(n, cur, used, out);
            cur.pop();
            used[i] = false;
        }
    }
    rec(n, &mut cur, &mut used, &mut out);
    out
}

pub fn identification_map(n: usize, x: usize, y: usize) -> Vec<usize> {
    (0..n)
        .map(|t| if t == y { x } else { t - usize::from(t > y) })
        .collect()
}

pub fn image_sum(mult: &[u32], n: usize, q: &[usize], n_out: usize) -> Vec<u32> {
    let mut out = vec![0; n_out * n_out];
    for x in 0..n {
        for y in 0..n {
            let k = mult[x * n + y];
            if k != 0 {
                out[q[x] * n_out + q[y]] += k;
            }
        }
    }
    out
}

pub fn add_term_table(mult: &[u32], n: usize) -> Vec<u32> {
    let m = n + 1;
    let mut grown = vec![0; m * m];
    for u in 0..n {
        for v in 0..n {
            grown[u * m + v] = mult[u * n + v];
        }
    }
    grown
}

impl DState {
    pub fn zeros(n: usize) -> DState {
        DState {
            n,
            r: vec![0; n * n],
            s: vec![0; n * n],
        }
    }

    pub fn size(&self) -> u32 {
        self.n as u32 + self.r.iter().sum::<u32>() + self.s.iter().sum::<u32>()
    }

    pub fn cell(&self, side: Side, x: usize, y: usize) -> u32 {
        let table = match side {
            Side::R => &self.r,
            Side::S => &self.s,
        };
        table[x * self.n + y]
    }

    pub fn asserted(&self, side: Side, x: usize, y: usize) -> bool {
        self.cell(side, x, y) > 0
    }
}

impl OneState {
    pub fn zeros(n: usize) -> OneState {
        OneState {
            n,
            mult: vec![0; n * n],
        }
    }

    pub fn size(&self) -> u32 {
        self.n as u32 + self.mult.iter().sum::<u32>()
    }
}

impl RelRecord {
    pub fn is_empty(&self) -> bool {
        self.loop_tags.is_empty() && self.outgoing.is_empty() && self.incoming.is_empty()
    }
}

impl IdentRecord {
    pub fn is_empty(&self) -> bool {
        self.r.is_empty() && self.s.is_empty()
    }
}

pub fn rewrite_two(state: &DState, p: &[usize]) -> DState {
    let n = state.n;
    let mut r = vec![0; n * n];
    let mut s = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            r[p[x] * n + p[y]] = state.r[x * n + y];
            s[p[x] * n + p[y]] = state.s[x * n + y];
        }
    }
    DState { n, r, s }
}

pub fn canonical_two(state: &DState) -> DState {
    let mut best: Option<DState> = None;
    for p in permutations(state.n) {
        let cand = rewrite_two(state, &p);
        if best.as_ref().map(|b| cand < *b).unwrap_or(true) {
            best = Some(cand);
        }
    }
    best.expect("every term count has the identity rewriting")
}

pub fn rewrite_one(state: &OneState, p: &[usize]) -> OneState {
    let n = state.n;
    let mut mult = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            mult[p[x] * n + p[y]] = state.mult[x * n + y];
        }
    }
    OneState { n, mult }
}

pub fn canonical_one(state: &OneState) -> OneState {
    let mut best: Option<OneState> = None;
    for p in permutations(state.n) {
        let cand = rewrite_one(state, &p);
        if best.as_ref().map(|b| cand < *b).unwrap_or(true) {
            best = Some(cand);
        }
    }
    best.expect("every term count has the identity rewriting")
}

pub fn changes_two(state: &DState) -> Vec<Change> {
    let n = state.n;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(Change {
                kind: Kind::Identify,
                side: Side::R,
                x,
                y,
            });
        }
    }
    for side in [Side::R, Side::S] {
        for x in 0..n {
            for y in 0..n {
                if state.asserted(side, x, y) {
                    out.push(Change {
                        kind: Kind::Remove,
                        side,
                        x,
                        y,
                    });
                }
            }
        }
    }
    out.push(Change {
        kind: Kind::AddTerm,
        side: Side::R,
        x: 0,
        y: 0,
    });
    for side in [Side::R, Side::S] {
        for x in 0..n {
            for y in 0..n {
                out.push(Change {
                    kind: Kind::AddAssertion,
                    side,
                    x,
                    y,
                });
            }
        }
    }
    out
}

pub fn perform_two(state: &DState, change: &Change) -> DState {
    match change.kind {
        Kind::Identify => identify_two(state, change.x, change.y),
        Kind::Remove => {
            let mut out = state.clone();
            let i = change.x * state.n + change.y;
            match change.side {
                Side::R => out.r[i] -= 1,
                Side::S => out.s[i] -= 1,
            }
            out
        }
        Kind::AddTerm => DState {
            n: state.n + 1,
            r: add_term_table(&state.r, state.n),
            s: add_term_table(&state.s, state.n),
        },
        Kind::AddAssertion => {
            let mut out = state.clone();
            let i = change.x * state.n + change.y;
            match change.side {
                Side::R => out.r[i] += 1,
                Side::S => out.s[i] += 1,
            }
            out
        }
    }
}

pub fn identify_two(state: &DState, x: usize, y: usize) -> DState {
    let q = identification_map(state.n, x, y);
    let n_out = state.n - 1;
    DState {
        n: n_out,
        r: image_sum(&state.r, state.n, &q, n_out),
        s: image_sum(&state.s, state.n, &q, n_out),
    }
}

pub fn changes_one(state: &OneState) -> Vec<Change> {
    let n = state.n;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(Change {
                kind: Kind::Identify,
                side: Side::R,
                x,
                y,
            });
        }
    }
    for x in 0..n {
        for y in 0..n {
            if state.mult[x * n + y] > 0 {
                out.push(Change {
                    kind: Kind::Remove,
                    side: Side::R,
                    x,
                    y,
                });
            }
        }
    }
    out.push(Change {
        kind: Kind::AddTerm,
        side: Side::R,
        x: 0,
        y: 0,
    });
    for x in 0..n {
        for y in 0..n {
            out.push(Change {
                kind: Kind::AddAssertion,
                side: Side::R,
                x,
                y,
            });
        }
    }
    out
}

pub fn perform_one(state: &OneState, change: &Change) -> OneState {
    match change.kind {
        Kind::Identify => {
            let q = identification_map(state.n, change.x, change.y);
            let n_out = state.n - 1;
            OneState {
                n: n_out,
                mult: image_sum(&state.mult, state.n, &q, n_out),
            }
        }
        Kind::Remove => {
            let mut out = state.clone();
            out.mult[change.x * state.n + change.y] -= 1;
            out
        }
        Kind::AddTerm => OneState {
            n: state.n + 1,
            mult: add_term_table(&state.mult, state.n),
        },
        Kind::AddAssertion => {
            let mut out = state.clone();
            out.mult[change.x * state.n + change.y] += 1;
            out
        }
    }
}

pub fn explore_ninth(bound: usize, rounds: u32) -> BTreeMap<DState, u32> {
    let root = DState::zeros(0);
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for round in 1..=rounds {
        let mut found = Vec::new();
        for state in &wave {
            for change in changes_two(state) {
                let out = perform_two(state, &change);
                if out.n > bound {
                    continue;
                }
                let key = canonical_two(&out);
                if !depth.contains_key(&key) {
                    depth.insert(key.clone(), round);
                    found.push(key);
                }
            }
        }
        found.sort();
        wave = found;
    }
    depth
}

pub fn explore_seventh(bound: usize, rounds: u32) -> BTreeMap<OneState, u32> {
    let root = OneState::zeros(0);
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for round in 1..=rounds {
        let mut found = Vec::new();
        for state in &wave {
            for change in changes_one(state) {
                let out = perform_one(state, &change);
                if out.n > bound {
                    continue;
                }
                let key = canonical_one(&out);
                if !depth.contains_key(&key) {
                    depth.insert(key.clone(), round);
                    found.push(key);
                }
            }
        }
        found.sort();
        wave = found;
    }
    depth
}

pub fn writings(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let mut found = Vec::new();
    fn rec(n: usize, prefix: &mut Vec<usize>, nxt: usize, found: &mut Vec<Vec<usize>>) {
        if prefix.len() == n {
            found.push(prefix.clone());
            return;
        }
        for letter in 0..nxt {
            prefix.push(letter);
            rec(n, prefix, nxt, found);
            prefix.pop();
        }
        prefix.push(nxt);
        rec(n, prefix, nxt + 1, found);
        prefix.pop();
    }
    rec(n, &mut Vec::new(), 0, &mut found);
    found
}

pub fn restricted_growth(writing: &[usize]) -> Vec<usize> {
    let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for &letter in writing {
        let next = seen.len();
        let mapped = *seen.entry(letter).or_insert(next);
        out.push(mapped);
    }
    out
}

pub fn permute_writing(writing: &[usize], p: &[usize]) -> Vec<usize> {
    let n = writing.len();
    let mut moved = vec![0; n];
    for t in 0..n {
        moved[p[t]] = writing[t];
    }
    restricted_growth(&moved)
}

pub fn automorphisms(state: &DState) -> Vec<Vec<usize>> {
    permutations(state.n)
        .into_iter()
        .filter(|p| rewrite_two(state, p) == *state)
        .collect()
}

pub fn writing_orbits(state: &DState) -> Vec<Vec<usize>> {
    let autos = automorphisms(state);
    let mut seen = BTreeSet::new();
    let mut reps = Vec::new();
    for w in writings(state.n) {
        let mut rep: Option<Vec<usize>> = None;
        for p in &autos {
            let cand = permute_writing(&w, p);
            if rep.as_ref().map(|r| cand < *r).unwrap_or(true) {
                rep = Some(cand);
            }
        }
        let rep = rep.expect("a state has an automorphism");
        if seen.insert(rep.clone()) {
            reps.push(rep);
        }
    }
    reps
}

pub fn orbit_count_burnside(state: &DState) -> usize {
    let autos = automorphisms(state);
    let ws = writings(state.n);
    let mut fixed = 0;
    for p in &autos {
        for w in &ws {
            if permute_writing(w, p) == *w {
                fixed += 1;
            }
        }
    }
    fixed / autos.len()
}

pub fn determines_rel(state: &DState, writing: &[usize], side: Side) -> bool {
    let mut rect: BTreeMap<(usize, usize), BTreeSet<u32>> = BTreeMap::new();
    for x in 0..state.n {
        for y in 0..state.n {
            rect.entry((writing[x], writing[y]))
                .or_default()
                .insert(state.cell(side, x, y));
        }
    }
    rect.values().all(|values| values.len() == 1)
}

pub fn coarser_than(writing: &[usize], coarser: &[usize]) -> bool {
    let n = writing.len();
    (0..n).all(|i| {
        (0..n).all(|j| writing[i] != writing[j] || coarser[i] == coarser[j])
    })
}

pub fn record_rel(state: &DState, side: Side, x: usize, y: usize) -> RelRecord {
    let slots = [
        (LoopTag::Xx, x, x),
        (LoopTag::Xy, x, y),
        (LoopTag::Yx, y, x),
        (LoopTag::Yy, y, y),
    ];
    let mut loop_tags = Vec::new();
    for (tag, i, j) in slots {
        if state.asserted(side, i, j) {
            loop_tags.push(tag);
        }
    }
    let mut outgoing = Vec::new();
    let mut incoming = Vec::new();
    for z in 0..state.n {
        if z == x || z == y {
            continue;
        }
        let xz = state.asserted(side, x, z);
        let yz = state.asserted(side, y, z);
        if xz || yz {
            outgoing.push((xz, yz));
        }
        let zx = state.asserted(side, z, x);
        let zy = state.asserted(side, z, y);
        if zx || zy {
            incoming.push((zx, zy));
        }
    }
    outgoing.sort();
    incoming.sort();
    RelRecord {
        loop_tags,
        outgoing,
        incoming,
    }
}

pub fn record_of(state: &DState, x: usize, y: usize) -> IdentRecord {
    IdentRecord {
        r: record_rel(state, Side::R, x, y),
        s: record_rel(state, Side::S, x, y),
    }
}

pub fn zero_side(state: &DState, side: Side) -> DState {
    let mut out = state.clone();
    match side {
        Side::R => out.r.fill(0),
        Side::S => out.s.fill(0),
    }
    out
}

pub fn swap_state(state: &DState) -> DState {
    DState {
        n: state.n,
        r: state.s.clone(),
        s: state.r.clone(),
    }
}

pub fn recorded_perform(recorded: &Recorded, change: &Change) -> Recorded {
    let out = canonical_two(&perform_two(&recorded.state, change));
    if change.kind == Kind::Identify {
        Recorded {
            state: out,
            record: Some(record_of(&recorded.state, change.x, change.y)),
        }
    } else {
        Recorded {
            state: out,
            record: recorded.record.clone(),
        }
    }
}

pub fn explore_recorded(bound: usize, rounds: u32) -> BTreeMap<Recorded, u32> {
    let root = Recorded {
        state: DState::zeros(0),
        record: None,
    };
    let mut depth = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    for round in 1..=rounds {
        let mut found = Vec::new();
        for recorded in &wave {
            for change in changes_two(&recorded.state) {
                let nxt = recorded_perform(recorded, &change);
                if nxt.state.n > bound {
                    continue;
                }
                if !depth.contains_key(&nxt) {
                    depth.insert(nxt.clone(), round);
                    found.push(nxt);
                }
            }
        }
        found.sort();
        wave = found;
    }
    depth
}

pub fn coarse_of(state: &DState) -> OneState {
    let mult = state
        .r
        .iter()
        .zip(state.s.iter())
        .map(|(a, b)| a + b)
        .collect();
    canonical_one(&OneState { n: state.n, mult })
}

pub fn splits_of(state: &DState) -> u64 {
    let mut n = 1u64;
    for (a, b) in state.r.iter().zip(state.s.iter()) {
        n *= u64::from(a + b + 1);
    }
    n
}

pub fn binom(n: u32, k: u32) -> u32 {
    if k > n {
        return 0;
    }
    let mut c = 1u32;
    for i in 0..k {
        c = c * (n - i) / (i + 1);
    }
    c
}

pub fn two_term_count(t: u32) -> u32 {
    let fixed = if t % 2 == 0 { t / 2 + 1 } else { 0 };
    (binom(t + 3, 3) + fixed) / 2
}

pub fn two_term_round_count(r: u32) -> u32 {
    let base = u32::from(r == 0) + u32::from(r >= 1);
    if r >= 2 {
        base + two_term_count(r - 2)
    } else {
        base
    }
}

pub fn count_depth_at_most(depth: &BTreeMap<DState, u32>, rounds: u32) -> usize {
    depth.values().filter(|d| **d <= rounds).count()
}

pub fn two_between() -> DState {
    let mut state = DState::zeros(2);
    state.r[1] = 1;
    state
}

