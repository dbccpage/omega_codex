//! Performed census of the sixteenth carrying criterion.
//!
//! Pin H3V7N5QF `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
//! `code/sixteenth/state.py`, `changes.py`, `explore.py`, `reach.py` (`carries`),
//! `evidence.py` (`write_reach`). Reading C-R1: a per-pair count of leftovers.
//! Results are least writings. The ordered-pair count is `results * results`
//! after the exploration; it is not a constant return.
//!
//! Layer: performed witnessing. Not a lower bound.

use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rel {
    R,
    S,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct State {
    n: u8,
    r: Vec<u32>,
    s: Vec<u32>,
    rec: Vec<u32>,
}

#[derive(Clone, Debug)]
struct Census {
    results: usize,
    ordered_pairs: usize,
    ordered_pairs_reachable: usize,
    ordered_pairs_unreachable: usize,
    unordered_pairs_both_ways: usize,
    ninth_admits: usize,
    ninth_admits_seed_refuses: usize,
    seed_admits_ninth_refuses: usize,
    invariants_admit_criterion_refuses: usize,
    criterion_agrees_with_search: bool,
    disagreements: usize,
    results_in_the_search: usize,
    results_that_reach_empty: usize,
    bound_on_terms: u8,
    rounds: u32,
    search_rounds: u32,
}

fn empty_state() -> State {
    State { n: 0, r: vec![], s: vec![], rec: vec![] }
}

fn cells(n: usize) -> usize {
    n * n
}

fn grow(n: usize, src: &[u32]) -> Vec<u32> {
    let m = n + 1;
    let mut dst = vec![0; m * m];
    for u in 0..n {
        for v in 0..n {
            dst[u * m + v] = src[u * n + v];
        }
    }
    dst
}

fn add_term(st: &State) -> State {
    let n = st.n as usize;
    State {
        n: st.n + 1,
        r: grow(n, &st.r),
        s: grow(n, &st.s),
        rec: grow(n, &st.rec),
    }
}

fn bump(src: &[u32], i: usize, delta: i32) -> Vec<u32> {
    let mut out = src.to_vec();
    if delta >= 0 {
        out[i] += delta as u32;
    } else {
        out[i] -= (-delta) as u32;
    }
    out
}

fn add_assertion(st: &State, rel: Rel, x: usize, y: usize) -> State {
    let n = st.n as usize;
    let i = x * n + y;
    match rel {
        Rel::R => State { n: st.n, r: bump(&st.r, i, 1), s: st.s.clone(), rec: st.rec.clone() },
        Rel::S => State { n: st.n, r: st.r.clone(), s: bump(&st.s, i, 1), rec: st.rec.clone() },
    }
}

fn remove(st: &State, rel: Rel, x: usize, y: usize) -> State {
    let n = st.n as usize;
    let i = x * n + y;
    let rec = bump(&st.rec, i, 1);
    match rel {
        Rel::R => State { n: st.n, r: bump(&st.r, i, -1), s: st.s.clone(), rec },
        Rel::S => State { n: st.n, r: st.r.clone(), s: bump(&st.s, i, -1), rec },
    }
}

fn admit(st: &State, rel: Rel, x: usize, y: usize) -> State {
    let n = st.n as usize;
    let i = x * n + y;
    let rec = bump(&st.rec, i, -1);
    match rel {
        Rel::R => State { n: st.n, r: bump(&st.r, i, 1), s: st.s.clone(), rec },
        Rel::S => State { n: st.n, r: st.r.clone(), s: bump(&st.s, i, 1), rec },
    }
}

fn id_map(n: usize, x: usize, y: usize) -> Vec<usize> {
    (0..n)
        .map(|t| if t == y { x } else { t - usize::from(t > y) })
        .collect()
}

fn image(n: usize, src: &[u32], q: &[usize]) -> Vec<u32> {
    let m = n - 1;
    let mut dst = vec![0; m * m];
    for a in 0..n {
        for b in 0..n {
            let k = src[a * n + b];
            if k != 0 {
                dst[q[a] * m + q[b]] += k;
            }
        }
    }
    dst
}

fn identify(st: &State, x: usize, y: usize) -> State {
    let n = st.n as usize;
    let q = id_map(n, x, y);
    State {
        n: st.n - 1,
        r: image(n, &st.r, &q),
        s: image(n, &st.s, &q),
        rec: image(n, &st.rec, &q),
    }
}

fn perms(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut p: Vec<usize> = (0..n).collect();
    let mut out = vec![p.clone()];
    let mut c = vec![0usize; n];
    let mut i = 0;
    while i < n {
        if c[i] < i {
            if i % 2 == 0 {
                p.swap(0, i);
            } else {
                p.swap(c[i], i);
            }
            out.push(p.clone());
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    out
}

fn apply_perm(n: usize, src: &[u32], p: &[usize]) -> Vec<u32> {
    let mut dst = vec![0; cells(n)];
    for x in 0..n {
        for y in 0..n {
            dst[p[x] * n + p[y]] = src[x * n + y];
        }
    }
    dst
}

fn canonical(st: &State) -> State {
    let n = st.n as usize;
    if n <= 1 {
        return st.clone();
    }
    let mut best_r = st.r.clone();
    let mut best_s = st.s.clone();
    let mut best_rec = st.rec.clone();
    for p in perms(n) {
        let r = apply_perm(n, &st.r, &p);
        let s = apply_perm(n, &st.s, &p);
        let rec = apply_perm(n, &st.rec, &p);
        if (r.as_slice(), s.as_slice(), rec.as_slice())
            < (best_r.as_slice(), best_s.as_slice(), best_rec.as_slice())
        {
            best_r = r;
            best_s = s;
            best_rec = rec;
        }
    }
    State { n: st.n, r: best_r, s: best_s, rec: best_rec }
}

fn changes(st: &State) -> Vec<State> {
    let n = st.n as usize;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(identify(st, x, y));
        }
    }
    for x in 0..n {
        for y in 0..n {
            let i = x * n + y;
            if st.r[i] > 0 {
                out.push(remove(st, Rel::R, x, y));
            }
            if st.s[i] > 0 {
                out.push(remove(st, Rel::S, x, y));
            }
        }
    }
    out.push(add_term(st));
    for x in 0..n {
        for y in 0..n {
            out.push(add_assertion(st, Rel::R, x, y));
            out.push(add_assertion(st, Rel::S, x, y));
        }
    }
    for x in 0..n {
        for y in 0..n {
            if st.rec[x * n + y] > 0 {
                out.push(admit(st, Rel::R, x, y));
                out.push(admit(st, Rel::S, x, y));
            }
        }
    }
    out
}

fn explore(bound: u8, rounds: u32) -> Vec<State> {
    let start = canonical(&empty_state());
    let mut depth: HashMap<State, u32> = HashMap::new();
    depth.insert(start.clone(), 0);
    let mut wave = vec![start];
    for r in 1..=rounds {
        let mut found = Vec::new();
        for st in &wave {
            for nxt in changes(st) {
                if nxt.n > bound {
                    continue;
                }
                let nxt = canonical(&nxt);
                if !depth.contains_key(&nxt) {
                    depth.insert(nxt.clone(), r);
                    found.push(nxt);
                }
            }
        }
        wave = found;
    }
    depth.into_keys().collect()
}

fn pair_mass(st: &State, x: usize, y: usize) -> u32 {
    let n = st.n as usize;
    let i = x * n + y;
    st.r[i] + st.s[i] + st.rec[i]
}

fn mass(st: &State) -> u32 {
    st.r.iter().sum::<u32>() + st.s.iter().sum::<u32>() + st.rec.iter().sum::<u32>()
}

fn diagonal_mass(st: &State) -> u32 {
    let n = st.n as usize;
    (0..n).map(|x| pair_mass(st, x, x)).sum()
}

fn mass_ok(s: &State, t: &State) -> bool {
    t.n == 0 && s.n == 0
        || mass(t) >= mass(s) && diagonal_mass(t) >= diagonal_mass(s)
}

fn map_carries(s: &State, t: &State, f: &[usize]) -> bool {
    let sn = s.n as usize;
    let tn = t.n as usize;
    let mut carried = vec![0u32; tn * tn];
    for x in 0..sn {
        for y in 0..sn {
            let m = pair_mass(s, x, y);
            if m != 0 {
                carried[f[x] * tn + f[y]] += m;
            }
        }
    }
    for u in 0..tn {
        for v in 0..tn {
            if carried[u * tn + v] > pair_mass(t, u, v) {
                return false;
            }
        }
    }
    true
}

/// `s` is empty, or some map of its terms into those of `t` carries each pair mass.
fn carries(s: &State, t: &State) -> bool {
    if s.n == 0 {
        return true;
    }
    if t.n == 0 {
        return false;
    }
    let sn = s.n as usize;
    let tn = t.n as usize;
    let mut f = vec![0usize; sn];
    loop {
        if map_carries(s, t, &f) {
            return true;
        }
        let mut i = 0;
        loop {
            if i == sn {
                return false;
            }
            f[i] += 1;
            if f[i] < tn {
                break;
            }
            f[i] = 0;
            i += 1;
        }
    }
}

fn ninth_reaches(s: &State, t: &State) -> bool {
    s.n == 0 || t.n >= 1
}

fn search_graph(bound: u8, rounds: u32) -> (Vec<State>, Vec<Vec<usize>>) {
    let states = explore(bound, rounds);
    let index: HashMap<State, usize> = states.iter().cloned().enumerate().map(|(i, st)| (st, i)).collect();
    let mut graph = vec![Vec::new(); states.len()];
    for (i, st) in states.iter().enumerate() {
        let mut seen = HashSet::new();
        for nxt in changes(st) {
            if nxt.n > bound {
                continue;
            }
            let nxt = canonical(&nxt);
            if let Some(&j) = index.get(&nxt) {
                if seen.insert(j) {
                    graph[i].push(j);
                }
            }
        }
    }
    (states, graph)
}

fn reached_from(graph: &[Vec<usize>], start: usize) -> Vec<bool> {
    let mut seen = vec![false; graph.len()];
    let mut q = VecDeque::new();
    seen[start] = true;
    q.push_back(start);
    while let Some(i) = q.pop_front() {
        for &j in &graph[i] {
            if !seen[j] {
                seen[j] = true;
                q.push_back(j);
            }
        }
    }
    seen
}

fn carrying_census(bound: u8, rounds: u32, extra: u32) -> Census {
    let narrow = explore(bound, rounds);
    let (wide, graph) = search_graph(bound, rounds + extra);
    let wide_index: HashMap<&State, usize> = wide.iter().enumerate().map(|(i, st)| (st, i)).collect();
    let mut narrow_of_wide = vec![None; wide.len()];
    for (ni, st) in narrow.iter().enumerate() {
        let wi = wide_index[st];
        narrow_of_wide[wi] = Some(ni);
    }
    let n = narrow.len();
    let mut here = vec![vec![false; n]; n];
    for i in 0..n {
        for j in 0..n {
            here[i][j] = carries(&narrow[i], &narrow[j]);
        }
    }
    let mut reachable = 0usize;
    let mut mutual = 0usize;
    let mut ninth_admits = 0usize;
    let mut ninth_only = 0usize;
    let mut seed_only = 0usize;
    let mut invariants_only = 0usize;
    let mut disagreements = 0usize;
    let mut reach_empty = 0usize;
    let empty_slot = narrow.iter().position(|st| st.n == 0);
    for i in 0..n {
        let wi = wide_index[&narrow[i]];
        let hit = reached_from(&graph, wi);
        let mut found = vec![false; n];
        for (w, on) in hit.iter().enumerate() {
            if *on {
                if let Some(nj) = narrow_of_wide[w] {
                    found[nj] = true;
                }
            }
        }
        for j in 0..n {
            if here[i][j] != found[j] {
                disagreements += 1;
            }
            if here[i][j] {
                reachable += 1;
            }
            if here[i][j] && here[j][i] {
                mutual += 1;
            }
            let ninth = ninth_reaches(&narrow[i], &narrow[j]);
            if ninth {
                ninth_admits += 1;
            }
            if ninth && !here[i][j] {
                ninth_only += 1;
            }
            if here[i][j] && !ninth {
                seed_only += 1;
            }
            if mass_ok(&narrow[i], &narrow[j]) && !here[i][j] {
                invariants_only += 1;
            }
        }
        if let Some(e) = empty_slot {
            if here[i][e] {
                reach_empty += 1;
            }
        }
    }
    let ordered_pairs = n * n;
    Census {
        results: n,
        ordered_pairs,
        ordered_pairs_reachable: reachable,
        ordered_pairs_unreachable: ordered_pairs - reachable,
        unordered_pairs_both_ways: (mutual - n) / 2,
        ninth_admits,
        ninth_admits_seed_refuses: ninth_only,
        seed_admits_ninth_refuses: seed_only,
        invariants_admit_criterion_refuses: invariants_only,
        criterion_agrees_with_search: disagreements == 0,
        disagreements,
        results_in_the_search: wide.len(),
        results_that_reach_empty: reach_empty,
        bound_on_terms: bound,
        rounds,
        search_rounds: rounds + extra,
    }
}

fn of_r(n: u8, pairs: &[(usize, usize)]) -> State {
    let nu = n as usize;
    let mut r = vec![0; cells(nu)];
    for &(x, y) in pairs {
        r[x * nu + y] += 1;
    }
    canonical(&State { n, r, s: vec![0; cells(nu)], rec: vec![0; cells(nu)] })
}

#[test]
fn perm_counts_and_headline_maps() {
    assert_eq!(perms(0).len(), 1);
    assert_eq!(perms(1).len(), 1);
    assert_eq!(perms(2).len(), 2);
    assert_eq!(perms(3).len(), 6);
    let one = of_r(1, &[]);
    let ara = of_r(1, &[(0, 0)]);
    assert!(carries(&empty_state(), &one));
    assert!(carries(&one, &ara));
    assert!(!carries(&ara, &one));
    assert!(!carries(&ara, &empty_state()));
    let across = of_r(2, &[(0, 1)]);
    let diagonal = of_r(2, &[(0, 0)]);
    assert!(carries(&across, &diagonal));
    assert!(!carries(&diagonal, &across));
    let mixed = of_r(2, &[(0, 0), (0, 1)]);
    let split = of_r(2, &[(0, 0), (1, 1)]);
    assert!(mass_ok(&mixed, &split));
    assert!(!carries(&mixed, &split));
}

#[test]
fn one_term_two_rounds_is_sixteen_pairs() {
    let c = carrying_census(1, 2, 2);
    assert_eq!(c.results * c.results, c.ordered_pairs);
    assert_eq!(c.results, 4);
    assert_eq!(c.ordered_pairs, 16);
    assert!(c.criterion_agrees_with_search);
    assert_eq!(c.disagreements, 0);
    assert_eq!(c.ordered_pairs_reachable, 11);
    assert_eq!(c.ordered_pairs_unreachable, 5);
    assert_eq!(c.unordered_pairs_both_ways, 1);
    assert_eq!(c.ninth_admits, 13);
    assert_eq!(c.ninth_admits_seed_refuses, 2);
    assert_eq!(c.seed_admits_ninth_refuses, 0);
    assert_eq!(c.invariants_admit_criterion_refuses, 1);
    assert_eq!(c.results_that_reach_empty, 1);
    assert_eq!(c.results_in_the_search, 14);
    assert_eq!(c.search_rounds, 4);
}

#[test]
fn carrying_criterion_search_reports_computed_pair_count() {
    let c = carrying_census(3, 5, 2);
    assert_eq!(c.bound_on_terms, 3);
    assert_eq!(c.rounds, 5);
    assert_eq!(c.search_rounds, 7);
    assert_eq!(c.ordered_pairs, c.results * c.results);
    assert!(c.criterion_agrees_with_search);
    assert_eq!(c.disagreements, 0);
    // Pin `evidence/sixteenth/summary.json` reachability block. The count above is computed.
    assert_eq!(c.results, 167);
    assert_eq!(c.ordered_pairs, 27_889);
    assert_eq!(c.results_in_the_search, 2_651);
    assert_eq!(c.ordered_pairs_reachable, 10_099);
    assert_eq!(c.ordered_pairs_unreachable, 17_790);
    assert_eq!(c.unordered_pairs_both_ways, 596);
    assert_eq!(c.ninth_admits, 27_723);
    assert_eq!(c.ninth_admits_seed_refuses, 17_624);
    assert_eq!(c.seed_admits_ninth_refuses, 0);
    assert_eq!(c.invariants_admit_criterion_refuses, 4_227);
    assert_eq!(c.results_that_reach_empty, 1);
}
