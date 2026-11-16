//! Base and second seed walks.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/xry/orbits.py`, `code/xry/state.py`, `code/xry/changes.py`,
//! `code/xry/explore.py`, `code/xry/cost.py`, `code/xry/follows.py`, `code/xry/evidence.py`,
//! `code/second/changes.py`, `code/second/cost.py`, `code/second/reach.py`,
//! `code/second/explore.py`, `evidence/summary.json`, `evidence/second/summary.json`.
//!
//! Orbit sums are computed through 6 terms. Base exploration is computed at bounds 4 and 5.
//! The second carrying search is computed at bound 3. These checks are those stated finite bounds.
//! A pass compares the walks with the pin totals. A pass is not a proof of the Lean theorems.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct St {
    n: u8,
    mask: u64,
    names: Option<(u8, u8)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Kind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Change {
    kind: Kind,
    x: u8,
    y: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sameness {
    Free,
    Anchored,
}

struct Canon {
    perms: Vec<Vec<Vec<u8>>>,
    images: Vec<Vec<Vec<u64>>>,
    cache: HashMap<St, St>,
}

struct Expl {
    depth: HashMap<St, u32>,
    new_per_round: Vec<u32>,
    last_new: u32,
    attempts: u64,
    obstructed: u64,
    frontier_entries: u64,
    frontier_attempts: u64,
    frontier_by_state: HashMap<St, u64>,
}

struct AnswerCheck {
    obstructed: u64,
    within: u64,
    beyond: u64,
    failures: u64,
}

struct Ans {
    result: St,
    performed: u32,
}

impl St {
    fn of(n: u8, pairs: &[(u8, u8)], names: Option<(u8, u8)>) -> St {
        let mut mask = 0u64;
        for &(x, y) in pairs {
            mask |= 1u64 << (x as u32 * n as u32 + y as u32);
        }
        St { n, mask, names }
    }

    fn has(self, x: u8, y: u8) -> bool {
        (self.mask >> (x as u32 * self.n as u32 + y as u32)) & 1 == 1
    }

    fn m(self) -> u32 {
        self.mask.count_ones()
    }

    fn legal(self) -> bool {
        (0..self.n).all(|x| !self.has(x, x))
    }

    fn pairs(self) -> Vec<(u8, u8)> {
        let mut out = Vec::new();
        let mut m = self.mask;
        while m != 0 {
            let b = m.trailing_zeros() as u32;
            m &= m - 1;
            out.push(((b / self.n as u32) as u8, (b % self.n as u32) as u8));
        }
        out
    }
}

fn permutations(n: u8) -> Vec<Vec<u8>> {
    fn rec(n: u8, used: &mut [bool], cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == n as usize {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if used[i as usize] {
                continue;
            }
            used[i as usize] = true;
            cur.push(i);
            rec(n, used, cur, out);
            cur.pop();
            used[i as usize] = false;
        }
    }
    let mut out = Vec::new();
    rec(n, &mut vec![false; n as usize], &mut Vec::new(), &mut out);
    out
}

impl Canon {
    fn new() -> Canon {
        let mut perms = Vec::new();
        let mut images = Vec::new();
        for n in 0..=5u8 {
            let ps = if n == 0 {
                vec![Vec::new()]
            } else {
                permutations(n)
            };
            let nn = (n as usize) * (n as usize);
            let mut imgs = Vec::new();
            for p in &ps {
                let mut img = vec![0u64; nn];
                for x in 0..n {
                    for y in 0..n {
                        let b = x as usize * n as usize + y as usize;
                        let nx = p[x as usize];
                        let ny = p[y as usize];
                        img[b] = 1u64 << (nx as u32 * n as u32 + ny as u32);
                    }
                }
                imgs.push(img);
            }
            perms.push(ps);
            images.push(imgs);
        }
        Canon {
            perms,
            images,
            cache: HashMap::new(),
        }
    }

    fn rewrite(&self, n: u8, mask: u64, pi: usize) -> u64 {
        let img = &self.images[n as usize][pi];
        let mut acc = 0u64;
        let mut m = mask;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            acc |= img[b];
        }
        acc
    }

    fn canonical(&mut self, st: St) -> St {
        if let Some(&hit) = self.cache.get(&st) {
            return hit;
        }
        let n = st.n as usize;
        let mut best: Option<(u64, u8, u8)> = None;
        for (pi, p) in self.perms[n].iter().enumerate() {
            let mask = self.rewrite(st.n, st.mask, pi);
            let (a, b) = match st.names {
                None => (0, 0),
                Some((na, nb)) => (p[na as usize], p[nb as usize]),
            };
            let cand = (mask, a, b);
            if best.map(|b0| cand < b0).unwrap_or(true) {
                best = Some(cand);
            }
        }
        let (mask, a, b) = best.expect("a rewriting exists");
        let out = St {
            n: st.n,
            mask,
            names: st.names.map(|_| (a, b)),
        };
        self.cache.insert(st, out);
        self.cache.insert(out, out);
        out
    }
}

fn given(bra: bool, anchored: bool) -> St {
    let pairs: &[(u8, u8)] = if bra { &[(0, 1), (1, 0)] } else { &[(0, 1)] };
    let names = if anchored { Some((0, 1)) } else { None };
    St::of(2, pairs, names)
}

fn map_term(t: u8, x: u8, y: u8) -> u8 {
    if t == y {
        x
    } else if t > y {
        t - 1
    } else {
        t
    }
}

fn perform(st: St, c: Change) -> St {
    match c.kind {
        Kind::AddTerm => {
            let n = st.n;
            let pairs = st.pairs();
            St::of(n + 1, &pairs, st.names)
        }
        Kind::Identify => {
            let (x, y) = (c.x, c.y);
            let pairs: Vec<(u8, u8)> = st
                .pairs()
                .into_iter()
                .map(|(u, v)| (map_term(u, x, y), map_term(v, x, y)))
                .collect();
            let names = st.names.map(|(a, b)| (map_term(a, x, y), map_term(b, x, y)));
            St::of(st.n - 1, &pairs, names)
        }
        Kind::Remove => {
            let bit = 1u64 << (c.x as u32 * st.n as u32 + c.y as u32);
            St {
                mask: st.mask & !bit,
                ..st
            }
        }
        Kind::AddAssertion => {
            let bit = 1u64 << (c.x as u32 * st.n as u32 + c.y as u32);
            St {
                mask: st.mask | bit,
                ..st
            }
        }
    }
}

fn changes(st: St, second: bool) -> Vec<Change> {
    let n = st.n;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(Change {
                kind: Kind::Identify,
                x,
                y,
            });
        }
    }
    if !second {
        for x in 0..n {
            for y in 0..n {
                if st.has(x, y) {
                    out.push(Change {
                        kind: Kind::Remove,
                        x,
                        y,
                    });
                }
            }
        }
    }
    out.push(Change {
        kind: Kind::AddTerm,
        x: 0,
        y: 0,
    });
    for x in 0..n {
        for y in 0..n {
            if !st.has(x, y) {
                out.push(Change {
                    kind: Kind::AddAssertion,
                    x,
                    y,
                });
            }
        }
    }
    out
}

fn obstruction(st: St, c: Change) -> Vec<(u8, u8)> {
    match c.kind {
        Kind::Identify => {
            let mut v = Vec::new();
            if st.has(c.x, c.y) {
                v.push((c.x, c.y));
            }
            if st.has(c.y, c.x) {
                v.push((c.y, c.x));
            }
            v
        }
        Kind::AddAssertion if c.x == c.y => vec![(c.x, c.y)],
        _ => Vec::new(),
    }
}

fn answers(st: St, c: Change, second: bool) -> Vec<Ans> {
    let blocked = obstruction(st, c);
    let mut out = vec![Ans {
        result: st,
        performed: 0,
    }];
    if c.kind == Kind::Identify {
        if !second {
            let mut cleared = st;
            for &(u, v) in &blocked {
                cleared = perform(
                    cleared,
                    Change {
                        kind: Kind::Remove,
                        x: u,
                        y: v,
                    },
                );
            }
            out.push(Ans {
                result: perform(cleared, c),
                performed: blocked.len() as u32 + 1,
            });
        }
        out.push(Ans {
            result: st,
            performed: 0,
        });
        return out;
    }
    let new_t = st.n;
    let grown = perform(
        st,
        Change {
            kind: Kind::AddTerm,
            x: 0,
            y: 0,
        },
    );
    for (a, b) in [(c.x, new_t), (new_t, c.x)] {
        out.push(Ans {
            result: perform(
                grown,
                Change {
                    kind: Kind::AddAssertion,
                    x: a,
                    y: b,
                },
            ),
            performed: 2,
        });
    }
    out
}

fn explore(
    canon: &mut Canon,
    start: St,
    bound: u8,
    rounds: u32,
    second: bool,
    additions_only: bool,
) -> Expl {
    let root = canon.canonical(start);
    let mut depth = HashMap::new();
    depth.insert(root, 0);
    let mut wave = vec![root];
    let mut new_per_round = vec![1u32];
    let mut last_new = 0u32;
    let mut attempts = 0u64;
    let mut obstructed = 0u64;
    let mut frontier_entries = 0u64;
    let mut frontier_keys: HashSet<(St, Change)> = HashSet::new();
    let mut frontier_by_state: HashMap<St, u64> = HashMap::new();
    for r in 1..=rounds {
        if wave.is_empty() {
            break;
        }
        let mut found = Vec::new();
        for state in wave.drain(..) {
            for change in changes(state, second) {
                if additions_only && change.kind == Kind::Identify {
                    continue;
                }
                attempts += 1;
                let blocked = obstruction(state, change);
                if !blocked.is_empty() {
                    obstructed += 1;
                    for ans in answers(state, change, second) {
                        if ans.result.n > bound {
                            frontier_entries += 1;
                            frontier_keys.insert((state, change));
                            *frontier_by_state.entry(state).or_insert(0) += 1;
                        }
                    }
                } else {
                    let out = perform(state, change);
                    if out.n > bound {
                        frontier_entries += 1;
                        frontier_keys.insert((state, change));
                        *frontier_by_state.entry(state).or_insert(0) += 1;
                    } else {
                        let out = canon.canonical(out);
                        if let std::collections::hash_map::Entry::Vacant(slot) = depth.entry(out) {
                            slot.insert(r);
                            found.push(out);
                        }
                    }
                }
            }
        }
        new_per_round.push(found.len() as u32);
        if !found.is_empty() {
            last_new = r;
        }
        wave = found;
    }
    Expl {
        depth,
        new_per_round,
        last_new,
        attempts,
        obstructed,
        frontier_entries,
        frontier_attempts: frontier_keys.len() as u64,
        frontier_by_state,
    }
}

fn check_answers(canon: &mut Canon, expl: &Expl, bound: u8, second: bool) -> AnswerCheck {
    let mut obstructed = 0u64;
    let mut within = 0u64;
    let mut beyond = 0u64;
    let mut failures = 0u64;
    let states: Vec<St> = expl.depth.keys().copied().collect();
    for state in states {
        let depth_s = expl.depth[&state];
        for change in changes(state, second) {
            if obstruction(state, change).is_empty() {
                continue;
            }
            obstructed += 1;
            for ans in answers(state, change, second) {
                if ans.result.n > bound {
                    beyond += 1;
                    continue;
                }
                within += 1;
                let got = canon.canonical(ans.result);
                match expl.depth.get(&got) {
                    Some(&d) if d <= depth_s + ans.performed => {}
                    _ => failures += 1,
                }
            }
        }
    }
    AnswerCheck {
        obstructed,
        within,
        beyond,
        failures,
    }
}

fn fact(n: u32) -> u128 {
    let mut a = 1u128;
    for i in 1..=n {
        a *= i as u128;
    }
    a
}

fn comb(n: u32, k: u32) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut c = 1u128;
    for i in 0..k {
        c = c * (n - i) as u128 / (i + 1) as u128;
    }
    c
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn partitions(n: u32) -> Vec<Vec<u32>> {
    fn rec(rem: u32, largest: u32, cur: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        let mut part = rem.min(largest);
        loop {
            cur.push(part);
            rec(rem - part, part, cur, out);
            cur.pop();
            if part == 1 {
                break;
            }
            part -= 1;
        }
    }
    let mut out = Vec::new();
    rec(n, n, &mut Vec::new(), &mut out);
    out
}

fn class_size(parts: &[u32]) -> u128 {
    let n: u32 = parts.iter().sum();
    let mut size = fact(n);
    let mut seen = [false; 16];
    for &length in parts {
        if seen[length as usize] {
            continue;
        }
        seen[length as usize] = true;
        let count = parts.iter().filter(|&&x| x == length).count() as u32;
        let denom = (length as u128).pow(count) * fact(count);
        assert!(size % denom == 0);
        size /= denom;
    }
    size
}

fn pair_cycles(parts: &[u32], one_way: bool) -> BTreeMap<u32, u32> {
    let mut out = BTreeMap::new();
    for i in 0..parts.len() {
        let p = parts[i];
        let inside = if one_way { (p - 1) / 2 } else { p - 1 };
        if inside > 0 {
            *out.entry(p).or_insert(0) += inside;
        }
        for &q in &parts[i + 1..] {
            let g = gcd(p, q);
            let lcm = p / g * q;
            let add = if one_way { g } else { 2 * g };
            *out.entry(lcm).or_insert(0) += add;
        }
    }
    out
}

fn expand(cycles: &BTreeMap<u32, u32>, weight: u128, degree: u32) -> Vec<u128> {
    let d = degree as usize;
    let mut poly = vec![0u128; d + 1];
    poly[0] = 1;
    for (&length, &exponent) in cycles {
        let max_k = exponent.min(degree / length);
        let mut nxt = vec![0u128; d + 1];
        for k in 0..=max_k {
            let shift = (length * k) as usize;
            let coeff = comb(exponent, k) * weight.pow(k);
            for i in 0..=d - shift {
                nxt[i + shift] += coeff * poly[i];
            }
        }
        poly = nxt;
    }
    poly
}

fn averaged(total: &[u128], n: u32) -> Vec<u128> {
    let order = fact(n);
    total
        .iter()
        .map(|&c| {
            assert!(c % order == 0, "orbit count is a whole number");
            c / order
        })
        .collect()
}

fn degree_of(n: u32, degree: Option<u32>) -> u32 {
    let full = n * n.saturating_sub(1);
    match degree {
        None => full,
        Some(d) => full.min(d),
    }
}

fn count_free(n: u32, degree: Option<u32>) -> Vec<u128> {
    let d = degree_of(n, degree);
    let mut total = vec![0u128; d as usize + 1];
    for parts in partitions(n) {
        let size = class_size(&parts);
        for (m, &c) in expand(&pair_cycles(&parts, false), 1, d).iter().enumerate() {
            total[m] += size * c;
        }
    }
    averaged(&total, n)
}

fn count_one_way(n: u32, degree: Option<u32>) -> Vec<u128> {
    let d = degree_of(n, degree);
    let mut total = vec![0u128; d as usize + 1];
    for parts in partitions(n) {
        let size = class_size(&parts);
        for (m, &c) in expand(&pair_cycles(&parts, true), 2, d).iter().enumerate() {
            total[m] += size * c;
        }
    }
    averaged(&total, n)
}

fn count_named(n: u32, degree: Option<u32>) -> [Vec<u128>; 5] {
    let d = degree_of(n, degree);
    let mut total = [(); 5].map(|_| vec![0u128; d as usize + 1]);
    for parts in partitions(n) {
        let size = class_size(&parts);
        let kept = parts.iter().filter(|&&x| x == 1).count() as u32;
        let cycles = pair_cycles(&parts, false);
        for (m, &c) in expand(&cycles, 1, d).iter().enumerate() {
            total[0][m] += size * kept as u128 * c;
        }
        if kept < 2 {
            continue;
        }
        let mut others = cycles;
        let cur = others.get(&1).copied().unwrap_or(0);
        assert!(cur >= 2);
        others.insert(1, cur - 2);
        let rest = expand(&others, 1, d);
        let ways = size * kept as u128 * (kept as u128 - 1);
        for (idx, between) in [(1usize, 0u32), (2, 1), (3, 1), (4, 2)] {
            let end = d as usize + 1 - between as usize;
            for (m, &c) in rest[..end].iter().enumerate() {
                total[idx][m + between as usize] += ways * c;
            }
        }
    }
    [
        averaged(&total[0], n),
        averaged(&total[1], n),
        averaged(&total[2], n),
        averaged(&total[3], n),
        averaged(&total[4], n),
    ]
}

fn count_states(sameness: Sameness, n: u32) -> Vec<u128> {
    match sameness {
        Sameness::Free => count_free(n, None),
        Sameness::Anchored => {
            let named = count_named(n, None);
            let mut out = vec![0u128; named[0].len()];
            for col in &named {
                for (m, c) in col.iter().enumerate() {
                    out[m] += *c;
                }
            }
            out
        }
    }
}

fn lost_named(bra: bool, kind: usize) -> u32 {
    match (bra, kind) {
        (false, 0) => 2,
        (false, 1) => 1,
        (false, 2) => 0,
        (false, 3) => 1,
        (false, 4) => 0,
        (true, 0) => 3,
        (true, 1) => 2,
        (true, 2) => 1,
        (true, 3) => 1,
        (true, 4) => 0,
        _ => unreachable!(),
    }
}

fn put(layers: &mut [u128], n: u32, m: u32, lost: u32, count: u128, size0: u32, upto: u32) {
    let k = n as i64 + m as i64 - size0 as i64 + 2 * lost as i64;
    if k >= 0 && (k as u32) <= upto {
        layers[k as usize] += count;
    }
}

fn layer_counts(sameness: Sameness, bra: bool, upto: u32) -> Vec<u128> {
    let m0 = if bra { 2 } else { 1 };
    let size0 = 2 + m0;
    let mut layers = vec![0u128; upto as usize + 1];
    for n in 1..=upto + 2 {
        let degree = upto + 4;
        if sameness == Sameness::Anchored {
            let named = count_named(n, Some(degree));
            for (kind, col) in named.iter().enumerate() {
                for (m, &count) in col.iter().enumerate() {
                    put(&mut layers, n, m as u32, lost_named(bra, kind), count, size0, upto);
                }
            }
        } else {
            let every = count_free(n, Some(degree));
            let one_way = count_one_way(n, Some(degree));
            for (m, &count) in every.iter().enumerate() {
                if n == 1 {
                    put(&mut layers, n, m as u32, 1 + m0, count, size0, upto);
                } else if m == 0 {
                    put(&mut layers, n, m as u32, m0, count, size0, upto);
                } else if bra {
                    put(&mut layers, n, m as u32, 1, one_way[m], size0, upto);
                    put(
                        &mut layers,
                        n,
                        m as u32,
                        0,
                        count - one_way[m],
                        size0,
                        upto,
                    );
                } else {
                    put(&mut layers, n, m as u32, 0, count, size0, upto);
                }
            }
        }
    }
    layers
}

fn given_size(bra: bool) -> i64 {
    2 + if bra { 2 } else { 1 }
}

fn destroyed(st: St, bra: bool) -> i64 {
    let (a, b) = st.names.expect("names");
    let initial = if bra { vec![(a, b), (b, a)] } else { vec![(a, b)] };
    if a == b {
        1 + initial.len() as i64
    } else {
        initial.iter().filter(|&&(x, y)| !st.has(x, y)).count() as i64
    }
}

fn cost_anchored(st: St, bra: bool) -> i64 {
    st.n as i64 + st.m() as i64 - given_size(bra) + 2 * destroyed(st, bra)
}

fn has_two_way(st: St) -> bool {
    st.pairs().into_iter().any(|(x, y)| st.has(y, x))
}

fn cost_free(st: St, bra: bool) -> i64 {
    let m0 = if bra { 2 } else { 1 };
    let lost = if st.n == 1 {
        1 + m0
    } else if st.m() == 0 {
        m0
    } else if bra && !has_two_way(st) {
        1
    } else {
        0
    };
    st.n as i64 + st.m() as i64 - given_size(bra) + 2 * lost
}

fn cost_free_by_placement(st: St, bra: bool) -> i64 {
    let mut best = i64::MAX;
    for a in 0..st.n {
        for b in 0..st.n {
            let named = St {
                names: Some((a, b)),
                ..st
            };
            best = best.min(cost_anchored(named, bra));
        }
    }
    best
}

fn cost_of(st: St, bra: bool) -> i64 {
    if st.names.is_none() {
        cost_free(st, bra)
    } else {
        cost_anchored(st, bra)
    }
}

fn rigid(st: St) -> bool {
    let mut any = false;
    let mut all_blocked = true;
    for x in 0..st.n {
        for y in (x + 1)..st.n {
            any = true;
            if obstruction(
                st,
                Change {
                    kind: Kind::Identify,
                    x,
                    y,
                },
            )
            .is_empty()
            {
                all_blocked = false;
            }
        }
    }
    any && all_blocked
}

fn bra_asserted(st: St) -> bool {
    let (a, b) = st.names.unwrap();
    a != b && st.has(b, a)
}

fn arb_asserted(st: St) -> bool {
    let (a, b) = st.names.unwrap();
    a != b && st.has(a, b)
}

fn names_apart(st: St) -> bool {
    let (a, b) = st.names.unwrap();
    a != b
}

fn both_ways_always(st: St) -> bool {
    st.pairs().into_iter().all(|(x, y)| st.has(y, x))
}

fn both_ways_never(st: St) -> bool {
    st.pairs().into_iter().all(|(x, y)| !st.has(y, x))
}

fn passes_on(st: St) -> bool {
    let ps = st.pairs();
    for &(x, y) in &ps {
        for &(y2, z) in &ps {
            if y2 == y && !st.has(x, z) {
                return false;
            }
        }
    }
    true
}

fn any_two_related(st: St) -> bool {
    (0..st.n).all(|x| ((x + 1)..st.n).all(|y| st.has(x, y) || st.has(y, x)))
}

fn every_term_first(st: St) -> bool {
    let mut seen = 0u64;
    for (x, _) in st.pairs() {
        seen |= 1u64 << x;
    }
    st.n == 0 || seen == (1u64 << st.n) - 1
}

fn every_term_mentioned(st: St) -> bool {
    let mut seen = 0u64;
    for (x, y) in st.pairs() {
        seen |= 1u64 << x;
        seen |= 1u64 << y;
    }
    st.n == 0 || seen == (1u64 << st.n) - 1
}

fn follows(expl: &Expl, anchored: bool) -> (BTreeSet<&'static str>, BTreeSet<&'static str>) {
    let named: &[(&str, fn(St) -> bool)] = &[
        ("bra_asserted", bra_asserted),
        ("arb_asserted", arb_asserted),
        ("names_apart", names_apart),
    ];
    let unnamed: &[(&str, fn(St) -> bool)] = &[
        ("both_ways_always", both_ways_always),
        ("both_ways_never", both_ways_never),
        ("passes_on", passes_on),
        ("any_two_related", any_two_related),
        ("every_term_first", every_term_first),
        ("every_term_mentioned", every_term_mentioned),
        ("exactly_two_terms", |s| s.n == 2),
        ("something_asserted", |s| s.m() > 0),
        ("at_least_one_term", |s| s.n >= 1),
        ("no_xrx", St::legal),
    ];
    let mut hold = BTreeSet::new();
    let mut indep = BTreeSet::new();
    let mut consider = Vec::new();
    if anchored {
        consider.extend_from_slice(named);
    }
    consider.extend_from_slice(unnamed);
    for &(name, pred) in &consider {
        let mut some_hold = false;
        let mut some_fail = false;
        for &st in expl.depth.keys() {
            if pred(st) {
                some_hold = true;
            } else {
                some_fail = true;
            }
        }
        if some_hold && !some_fail {
            hold.insert(name);
        }
        if some_hold && some_fail {
            indep.insert(name);
        }
    }
    (hold, indep)
}

fn assert_nm(expl: &Expl, sameness: Sameness, bound: u8) {
    let mut by: BTreeMap<(u8, u32), u128> = BTreeMap::new();
    for st in expl.depth.keys() {
        *by.entry((st.n, st.m())).or_insert(0) += 1;
    }
    for n in 1..=bound {
        let counts = count_states(sameness, n as u32);
        for (m, &c) in counts.iter().enumerate() {
            let got = by.get(&(n, m as u32)).copied().unwrap_or(0);
            assert_eq!(got, c, "term/assertion count n={n} m={m}");
        }
    }
}

fn assert_rounds(expl: &Expl, sameness: Sameness, bra: bool, bound: u8) {
    let upto = bound as u32 - 2;
    let layers = layer_counts(sameness, bra, upto);
    for r in 0..=upto {
        assert_eq!(
            expl.new_per_round[r as usize] as u128,
            layers[r as usize],
            "round {r}"
        );
    }
}

fn frontier_exact(expl: &Expl, bound: u8) -> bool {
    let full: HashSet<St> = expl.depth.keys().copied().filter(|s| s.n == bound).collect();
    let keys: HashSet<St> = expl.frontier_by_state.keys().copied().collect();
    keys == full && expl.frontier_by_state.iter().all(|(&st, &c)| c == 1 + 2 * st.n as u64)
}

fn brute_free(canon: &mut Canon, n: u8) -> Vec<u128> {
    let bits = n as u32 * n as u32;
    let mut seen = HashSet::new();
    for mask in 0..(1u64 << bits) {
        let st = St { n, mask, names: None };
        if st.legal() {
            seen.insert(canon.canonical(st));
        }
    }
    let len = (n as usize) * (n as usize - 1) + 1;
    let mut counts = vec![0u128; len];
    for st in seen {
        counts[st.m() as usize] += 1;
    }
    counts
}

fn brute_anchored(canon: &mut Canon, n: u8) -> Vec<u128> {
    let bits = n as u32 * n as u32;
    let mut seen = HashSet::new();
    for mask in 0..(1u64 << bits) {
        let bare = St { n, mask, names: None };
        if !bare.legal() {
            continue;
        }
        for a in 0..n {
            for b in 0..n {
                seen.insert(canon.canonical(St {
                    names: Some((a, b)),
                    ..bare
                }));
            }
        }
    }
    let len = (n as usize) * (n as usize - 1) + 1;
    let mut counts = vec![0u128; len];
    for st in seen {
        counts[st.m() as usize] += 1;
    }
    counts
}

fn contains_given(st: St, bra: bool) -> bool {
    let (a, b) = st.names.expect("names");
    a != b && st.has(a, b) && (st.has(b, a) || !bra)
}

fn free_second_result(st: St, bra: bool) -> bool {
    st.legal() && if bra { has_two_way(st) } else { st.m() > 0 }
}

fn carries(q: &[u8], s: St, t: St) -> bool {
    if q.len() != s.n as usize || q.iter().any(|&v| v >= t.n) {
        return false;
    }
    if s.names.is_none() != t.names.is_none() {
        return false;
    }
    if let (Some((a, b)), Some((ta, tb))) = (s.names, t.names) {
        if (q[a as usize], q[b as usize]) != (ta, tb) {
            return false;
        }
    }
    s.pairs().into_iter().all(|(x, y)| t.has(q[x as usize], q[y as usize]))
}

fn fits(s: St, t: St, image: &[i16], x: usize, v: u8) -> bool {
    for u in 0..s.n as usize {
        let w = image[u];
        if w < 0 {
            continue;
        }
        let w = w as u8;
        let xu = x as u8;
        let uu = u as u8;
        if s.has(xu, uu) && !t.has(v, w) {
            return false;
        }
        if s.has(uu, xu) && !t.has(w, v) {
            return false;
        }
    }
    true
}

fn place(s: St, t: St, image: &mut [i16], free: &[usize], i: usize) -> bool {
    if i == free.len() {
        return true;
    }
    let x = free[i];
    for v in 0..t.n {
        if fits(s, t, image, x, v) {
            image[x] = v as i16;
            if place(s, t, image, free, i + 1) {
                return true;
            }
            image[x] = -1;
        }
    }
    false
}

fn carrying_map(s: St, t: St) -> Option<Vec<u8>> {
    if s.names.is_none() != t.names.is_none() {
        return None;
    }
    let n = s.n as usize;
    let mut image = vec![-1i16; n];
    if let (Some((a, b)), Some((ta, tb))) = (s.names, t.names) {
        image[a as usize] = ta as i16;
        let already = image[b as usize];
        if already != -1 && already != tb as i16 {
            return None;
        }
        image[b as usize] = tb as i16;
    }
    let free: Vec<usize> = (0..n).filter(|&i| image[i] < 0).collect();
    if !place(s, t, &mut image, &free, 0) {
        return None;
    }
    let q: Vec<u8> = image.into_iter().map(|v| v as u8).collect();
    if carries(&q, s, t) { Some(q) } else { None }
}

fn reachable_by_search(canon: &mut Canon, start: St, bound: u8) -> HashSet<St> {
    let root = canon.canonical(start);
    let mut seen = HashSet::new();
    seen.insert(root);
    let mut wave = vec![root];
    while !wave.is_empty() {
        let mut found = Vec::new();
        for state in wave.drain(..) {
            for change in changes(state, true) {
                if !obstruction(state, change).is_empty() {
                    continue;
                }
                let out = perform(state, change);
                if out.n > bound {
                    continue;
                }
                let out = canon.canonical(out);
                if seen.insert(out) {
                    found.push(out);
                }
            }
        }
        wave = found;
    }
    seen
}

fn pair_search(canon: &mut Canon, states: &[St], bound: u8) -> (u64, u64, u64) {
    let set: HashSet<St> = states.iter().copied().collect();
    let mut ordered = 0u64;
    let mut mutual = 0u64;
    let mut disagreements = 0u64;
    for &s in states {
        let reached = reachable_by_search(canon, s, bound);
        if !reached.is_subset(&set) {
            disagreements += 1;
        }
        for &t in states {
            let by_q = carrying_map(s, t).is_some();
            if by_q != reached.contains(&t) {
                disagreements += 1;
            }
            if by_q {
                ordered += 1;
                if s != t && carrying_map(t, s).is_some() {
                    mutual += 1;
                }
            }
        }
    }
    (ordered, mutual / 2, disagreements)
}

fn brute_second(canon: &mut Canon, bound: u8, anchored: bool, bra: bool) -> HashSet<St> {
    let mut out = HashSet::new();
    for n in 1..=bound {
        let bits = n as u32 * n as u32;
        for mask in 0..(1u64 << bits) {
            let bare = St { n, mask, names: None };
            if !bare.legal() {
                continue;
            }
            if anchored {
                for a in 0..n {
                    for b in 0..n {
                        let st = canon.canonical(St {
                            names: Some((a, b)),
                            ..bare
                        });
                        if contains_given(st, bra) {
                            out.insert(st);
                        }
                    }
                }
            } else {
                let st = canon.canonical(bare);
                if free_second_result(st, bra) {
                    out.insert(st);
                }
            }
        }
    }
    out
}

pub fn base_orbit_census_matches_pin() {
    let free: Vec<u128> = (1..=6).map(|n| count_free(n, None).iter().sum()).collect();
    assert_eq!(free, vec![1, 3, 16, 218, 9608, 1540944]);
    let one_way: Vec<u128> = (1..=6).map(|n| count_one_way(n, None).iter().sum()).collect();
    assert_eq!(one_way, vec![1, 2, 7, 42, 582, 21480]);
    let anchored: Vec<u128> = (1..=6)
        .map(|n| count_named(n, None).iter().flat_map(|c| c.iter().copied()).sum())
        .collect();
    assert_eq!(anchored, vec![1, 8, 100, 2864, 224904, 54411072]);
    assert_eq!(count_free(1, None), vec![1]);
    assert_eq!(count_free(2, None), vec![1, 1, 1]);
    assert_eq!(count_one_way(2, None), vec![1, 1, 0]);
    let mut canon = Canon::new();
    for n in 1..=4u8 {
        assert_eq!(brute_free(&mut canon, n), count_free(n as u32, None));
        assert_eq!(
            brute_anchored(&mut canon, n),
            count_states(Sameness::Anchored, n as u32)
        );
    }
}

pub fn base_exploration_cost_answers_and_frontier() {
    let mut canon = Canon::new();
    let mut checked = 0u64;
    let mut mismatches = 0u64;
    let runs = [
        (true, true, 4u8, 18u32, 67222u64, 24859u64, 51665u64, 22912u64, 564u64, 14320u64, 25776u64, 2864u64, 2973usize),
        (false, true, 4, 17, 67222, 24859, 51665, 22912, 564, 14320, 25776, 2864, 2973),
        (true, false, 5, 21, 351130, 121792, 269296, 96080, 633, 57648, 105688, 9608, 9846),
        (false, false, 5, 22, 351130, 121792, 269296, 96080, 633, 57648, 105688, 9608, 9846),
    ];
    for (
        bra,
        anchored,
        bound,
        last_new,
        attempts,
        obstructed,
        within,
        beyond,
        rigid_n,
        frontier_attempts,
        frontier_entries,
        frontier_states,
        results,
    ) in runs
    {
        let expl = explore(&mut canon, given(bra, anchored), bound, 100, false, false);
        assert_eq!(expl.depth.len(), results);
        assert_eq!(expl.last_new, last_new);
        assert_eq!(expl.attempts, attempts);
        assert_eq!(expl.obstructed, obstructed);
        assert_eq!(expl.frontier_attempts, frontier_attempts);
        assert_eq!(expl.frontier_entries, frontier_entries);
        assert_eq!(expl.frontier_by_state.len() as u64, frontier_states);
        assert!(frontier_exact(&expl, bound));
        let check = check_answers(&mut canon, &expl, bound, false);
        assert_eq!(check.obstructed, obstructed);
        assert_eq!(check.within, within);
        assert_eq!(check.beyond, beyond);
        assert_eq!(check.failures, 0);
        let rigid_count = expl.depth.keys().copied().filter(|st| rigid(*st)).count() as u64;
        assert_eq!(rigid_count, rigid_n);
        for (&st, &round) in &expl.depth {
            assert_eq!(cost_of(st, bra), round as i64);
        }
        let sameness = if anchored { Sameness::Anchored } else { Sameness::Free };
        assert_nm(&expl, sameness, bound);
        assert_rounds(&expl, sameness, bra, bound);
        let (hold, indep) = follows(&expl, anchored);
        assert_eq!(
            hold,
            BTreeSet::from(["at_least_one_term", "no_xrx"])
        );
        let mut expect_indep = BTreeSet::from([
            "both_ways_always",
            "both_ways_never",
            "passes_on",
            "any_two_related",
            "every_term_first",
            "every_term_mentioned",
            "exactly_two_terms",
            "something_asserted",
        ]);
        if anchored {
            expect_indep.extend(["bra_asserted", "arb_asserted", "names_apart"]);
        }
        assert_eq!(indep, expect_indep);
        if !anchored {
            for &st in expl.depth.keys() {
                if st.n <= 4 {
                    checked += 1;
                    if cost_free(st, bra) != cost_free_by_placement(st, bra) {
                        mismatches += 1;
                    }
                }
            }
        }
    }
    assert_eq!(checked, 476);
    assert_eq!(mismatches, 0);
}

pub fn second_carrying_pair_search_matches_pin() {
    let mut canon = Canon::new();
    let expect = [
        (true, false, 34usize, 1156u64, 439u64, 34u64),
        (true, true, 17, 289, 161, 28),
        (false, false, 17, 289, 153, 16),
        (false, true, 10, 100, 62, 10),
    ];
    for (anchored, bra, results, pairs, reachable, both) in expect {
        let start = given(bra, anchored);
        let expl = explore(&mut canon, start, 3, 100, true, false);
        let additions = explore(&mut canon, start, 3, 100, true, true);
        assert_eq!(expl.depth, additions.depth);
        assert_eq!(expl.depth.len(), results);
        assert_eq!((expl.depth.len() * expl.depth.len()) as u64, pairs);
        let g = given_size(bra);
        for (&st, &round) in &expl.depth {
            assert!(st.legal());
            assert_eq!(round as i64, st.n as i64 + st.m() as i64 - g);
            if anchored {
                assert!(contains_given(st, bra));
            } else {
                assert!(free_second_result(st, bra));
            }
        }
        let states: Vec<St> = expl.depth.keys().copied().collect();
        let brute = brute_second(&mut canon, 3, anchored, bra);
        assert_eq!(brute, states.iter().copied().collect());
        let (ordered, mutual, disagreements) = pair_search(&mut canon, &states, 3);
        assert_eq!(ordered, reachable);
        assert_eq!(mutual, both);
        assert_eq!(disagreements, 0);
    }
}
