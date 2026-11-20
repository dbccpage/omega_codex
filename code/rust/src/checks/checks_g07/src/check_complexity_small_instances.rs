//! Exact small-instance checks for the computation and complexity nodes.
//!
//! Port of scripts/check_complexity_small_instances.py, itself a port of
//! atlas/archive/090_computation_complexity_pvnp/checks/complexity_checks.py (omega_codex main
//! 416cd75, consolidated from TFQM papers/complexity/checks/complexity_checks.py). Exact
//! integer arithmetic; the instances are the ones CPython's `random.Random(20261027)`
//! produced in the source (see `pyrandom`). Each check prints one line; the exit code is 1
//! if any check fails. These are checks on finite instances; they do not decide P versus
//! NP, ETH, or any hardness statement.
//!
//! Three refusal controls (a decided triangle fixture, a shifted max-cut identity, and the
//! sign-sum CNF without its unit clause) must each reject a deliberately wrong variant;
//! they guard against a broken reduction, not against a consistently wrong pair of helper
//! functions. The tests add decided fixtures for the helpers.
//!
//! The checks that compare two helpers take the helper as a parameter (`*_with`), so the
//! tests can pass a broken helper and see the check fail.

#[path = "pyrandom.rs"]
pub mod pyrandom;

use pyrandom::{PyRandom, P_0_7, P_0_8};
use std::collections::BTreeSet;

pub type Edge = (usize, usize);
pub type Monomial = Vec<usize>;

pub const SEED: u64 = 20261027;

/// Every pair u < v is an edge when `random() < p`; `p53` is p times 2^53.
pub fn random_graph(rng: &mut PyRandom, n: usize, p53: u64) -> Vec<Edge> {
    let mut out = Vec::new();
    for u in 0..n {
        for v in (u + 1)..n {
            if rng.random53() < p53 {
                out.push((u, v));
            }
        }
    }
    out
}

/// All tuples in {0..base-1}^n, as digit vectors.
fn product(base: usize, n: usize) -> impl Iterator<Item = Vec<usize>> {
    let total = base.pow(n as u32);
    (0..total).map(move |mut idx| {
        let mut t = vec![0; n];
        for slot in t.iter_mut().rev() {
            *slot = idx % base;
            idx /= base;
        }
        t
    })
}

// --- Section 3: tags and colourings ---

/// Is there t : V -> {0,1}^bits with t(u) != t(v) on every conflicting pair?
pub fn tag_exists(n: usize, conflicts: &[Edge], bits: u32) -> bool {
    product(1 << bits, n).any(|t| conflicts.iter().all(|&(u, v)| t[u] != t[v]))
}

pub fn chromatic_number(n: usize, edges: &[Edge]) -> usize {
    for k in 1..=n {
        if product(k, n).any(|c| edges.iter().all(|&(u, v)| c[u] != c[v])) {
            return k;
        }
    }
    n
}

/// Two-colouring by graph search: the polynomial-time test for one-bit tags.
pub fn bipartite(n: usize, edges: &[Edge]) -> bool {
    let mut colour: Vec<Option<u8>> = vec![None; n];
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
    }
    for s in 0..n {
        if colour[s].is_some() {
            continue;
        }
        colour[s] = Some(0);
        let mut queue = vec![s];
        while let Some(u) = queue.pop() {
            for &v in &adj[u] {
                match colour[v] {
                    None => {
                        colour[v] = Some(1 - colour[u].unwrap());
                        queue.push(v);
                    }
                    c if c == colour[u] => return false,
                    _ => {}
                }
            }
        }
    }
    true
}

pub fn check_tags(rng: &mut PyRandom) -> bool {
    check_tags_with(rng, &bipartite)
}

pub fn check_tags_with(rng: &mut PyRandom, bipartite: &dyn Fn(usize, &[Edge]) -> bool) -> bool {
    for _ in 0..150 {
        let n = rng.randint(1, 6) as usize;
        let p = rng.random53();
        let e = random_graph(rng, n, p);
        let chi = chromatic_number(n, &e);
        if tag_exists(n, &e, 1) != (chi <= 2) || tag_exists(n, &e, 1) != bipartite(n, &e) {
            return false;
        }
        if tag_exists(n, &e, 2) != (chi <= 4) {
            return false;
        }
    }
    true
}

// --- Section 4: the sign, switching and the frustration index ---

/// Phi_1 over F_2 with unit weights: min over switchings s of the number of negative edges.
pub fn frustration_index(n: usize, edges: &[Edge], neg: &[u8]) -> usize {
    product(2, n)
        .map(|s| edges.iter().zip(neg).map(|(&(u, v), &x)| (x as usize + s[u] + s[v]) % 2).sum())
        .min()
        .expect("at least the empty switching")
}

pub fn max_cut(n: usize, edges: &[Edge]) -> usize {
    product(2, n).map(|s| edges.iter().filter(|&&(u, v)| s[u] != s[v]).count()).max().expect("at least one side assignment")
}

pub type FrustrationFn<'a> = &'a dyn Fn(usize, &[Edge], &[u8]) -> usize;

pub fn check_frustration_maxcut(rng: &mut PyRandom) -> bool {
    check_frustration_maxcut_with(rng, &frustration_index)
}

pub fn check_frustration_maxcut_with(rng: &mut PyRandom, frustration: FrustrationFn) -> bool {
    for _ in 0..200 {
        let n = rng.randint(1, 7) as usize;
        let p = rng.random53();
        let e = random_graph(rng, n, p);
        if frustration(n, &e, &vec![1; e.len()]) != e.len() - max_cut(n, &e) {
            return false;
        }
    }
    true
}

pub fn check_balance_by_chords(rng: &mut PyRandom) -> bool {
    check_balance_by_chords_with(rng, &frustration_index)
}

/// A signing switches to all-positive iff every fundamental cycle of a spanning forest is
/// positive.
pub fn check_balance_by_chords_with(rng: &mut PyRandom, frustration: FrustrationFn) -> bool {
    for _ in 0..200 {
        let n = rng.randint(1, 7) as usize;
        let p = rng.random53();
        let e = random_graph(rng, n, p);
        let neg: Vec<u8> = e.iter().map(|_| rng.randint(0, 1) as u8).collect();
        let mut parent: Vec<usize> = (0..n).collect();
        let find = |parent: &Vec<usize>, mut x: usize| {
            while parent[x] != x {
                x = parent[x];
            }
            x
        };
        // Spanning forest by union-find; potentials along the forest; chord parities decide.
        let mut forest: Vec<Vec<(usize, u8)>> = vec![Vec::new(); n];
        let mut chords = Vec::new();
        for (i, &(u, v)) in e.iter().enumerate() {
            let (ru, rv) = (find(&parent, u), find(&parent, v));
            if ru == rv {
                chords.push(i);
            } else {
                parent[ru] = rv;
                forest[u].push((v, neg[i]));
                forest[v].push((u, neg[i]));
            }
        }
        let mut pot: Vec<Option<u8>> = vec![None; n];
        for s in 0..n {
            if pot[s].is_some() {
                continue;
            }
            pot[s] = Some(0);
            let mut stack = vec![s];
            while let Some(u) = stack.pop() {
                for &(v, x) in &forest[u] {
                    if pot[v].is_none() {
                        pot[v] = Some((pot[u].unwrap() + x) % 2);
                        stack.push(v);
                    }
                }
            }
        }
        let by_chords = chords.iter().all(|&i| (neg[i] + pot[e[i].0].unwrap() + pot[e[i].1].unwrap()) % 2 == 0);
        if by_chords != (frustration(n, &e, &neg) == 0) {
            return false;
        }
    }
    true
}

/// Unit-weight Phi_1 over Z by search over integer potentials in the box [-3, 3]^n, and the
/// best integer dual circulation y in {-1,0,1}^E. Weak duality gives dual <= LP value <=
/// primal; equality pins the rational optimum to the integer one on this instance.
pub fn integer_phi1_and_dual(n: usize, edges: &[Edge], c: &[i64]) -> (i64, i64) {
    let boxr: i64 = 3;
    let primal = product((2 * boxr + 1) as usize, n)
        .map(|g| edges.iter().zip(c).map(|(&(u, v), &ce)| (ce - (g[v] as i64 - g[u] as i64)).abs()).sum::<i64>())
        .min()
        .expect("at least one potential");
    let mut dual = -1_000_000_000i64;
    for y in product(3, edges.len()) {
        let mut flow = vec![0i64; n];
        for (&(u, v), &ye) in edges.iter().zip(&y) {
            let ye = ye as i64 - 1;
            flow[u] -= ye;
            flow[v] += ye;
        }
        if flow.iter().all(|&f| f == 0) {
            dual = dual.max(y.iter().zip(c).map(|(&ye, &ce)| (ye as i64 - 1) * ce).sum());
        }
    }
    (primal, dual)
}

pub fn check_integer_phi1_is_lp(rng: &mut PyRandom) -> bool {
    for _ in 0..60 {
        let n = rng.randint(2, 5) as usize;
        let e = random_graph(rng, n, P_0_8);
        if e.is_empty() || e.len() > 8 {
            continue;
        }
        let c: Vec<i64> = e.iter().map(|_| rng.randint(-2, 2)).collect();
        let (primal, dual) = integer_phi1_and_dual(n, &e, &c);
        if primal != dual {
            return false;
        }
    }
    true
}

// --- Section 5: signed sums of F_2 polynomials as model counts ---

pub fn sign_sum(n: usize, monos: &[Monomial]) -> i64 {
    product(2, n)
        .map(|x| {
            let ones = monos.iter().filter(|m| m.iter().all(|&i| x[i] == 1)).count();
            if ones % 2 == 0 {
                1
            } else {
                -1
            }
        })
        .sum()
}

/// Parsimonious CNF (literals are +-(index+1)) whose models are in bijection with
/// {x : p(x) = 0}. Variables: x_0..x_{n-1}, then y_j (= monomial j) and z_j
/// (= y_0 xor ... xor y_j).
pub fn cnf_for_zero_set(n: usize, monos: &[Monomial]) -> (usize, Vec<Vec<i64>>) {
    let k = monos.len();
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    let y: Vec<i64> = (0..k).map(|j| (n + j + 1) as i64).collect();
    let z: Vec<i64> = (0..k).map(|j| (n + k + j + 1) as i64).collect();
    for (j, m) in monos.iter().enumerate() {
        let lits: Vec<i64> = m.iter().map(|&i| i as i64 + 1).collect();
        for &a in &lits {
            clauses.push(vec![-y[j], a]);
        }
        let mut cl = vec![y[j]];
        cl.extend(lits.iter().map(|a| -a));
        clauses.push(cl);
    }
    for j in 0..k {
        if j == 0 {
            clauses.push(vec![-z[0], y[0]]);
            clauses.push(vec![z[0], -y[0]]);
        } else {
            let (a, b, out) = (z[j - 1], y[j], z[j]);
            clauses.push(vec![-out, a, b]);
            clauses.push(vec![-out, -a, -b]);
            clauses.push(vec![out, -a, b]);
            clauses.push(vec![out, a, -b]);
        }
    }
    if k > 0 {
        clauses.push(vec![-z[k - 1]]);
    }
    (n + 2 * k, clauses)
}

pub fn count_models(nvars: usize, clauses: &[Vec<i64>]) -> i64 {
    product(2, nvars)
        .filter(|a| clauses.iter().all(|cl| cl.iter().any(|&l| (a[l.unsigned_abs() as usize - 1] == 1) == (l > 0))))
        .count() as i64
}

pub type CnfFn<'a> = &'a dyn Fn(usize, &[Monomial]) -> (usize, Vec<Vec<i64>>);

fn random_monomial(rng: &mut PyRandom, n: usize) -> Monomial {
    let size = rng.randint(1, n.min(3) as i64) as usize;
    let mut m = rng.sample_range(n, size);
    m.sort();
    m
}

pub fn check_sign_sum_reduction(rng: &mut PyRandom) -> bool {
    check_sign_sum_reduction_with(rng, &cnf_for_zero_set)
}

pub fn check_sign_sum_reduction_with(rng: &mut PyRandom, cnf: CnfFn) -> bool {
    for _ in 0..80 {
        let n = rng.randint(1, 4) as usize;
        let k = rng.randint(0, 3);
        let monos: Vec<Monomial> = (0..k).map(|_| random_monomial(rng, n)).collect();
        let (nvars, clauses) = cnf(n, &monos);
        if clauses.iter().map(|cl| cl.len()).max().unwrap_or(0) > 4 {
            return false;
        }
        if sign_sum(n, &monos) != 2 * count_models(nvars, &clauses) - (1 << n) {
            return false;
        }
    }
    true
}

// --- Section 4: one-dimensional characters of S_n ---

/// Number of inversions of p, modulo 2.
pub fn inversion_parity(p: &[usize]) -> usize {
    let mut count = 0;
    for i in 0..p.len() {
        for j in (i + 1)..p.len() {
            count += (p[i] > p[j]) as usize;
        }
    }
    count % 2
}

pub fn check_sn_characters() -> bool {
    check_sn_characters_with(&inversion_parity)
}

/// For n = 2..5 the commutator subgroup of S_n (closure of all commutators under
/// composition) equals the set of permutations of parity 0 under `parity`. With the
/// inversion parity that set is the alternating group, of index 2.
pub fn check_sn_characters_with(parity: &dyn Fn(&[usize]) -> usize) -> bool {
    fn compose(p: &[usize], q: &[usize]) -> Vec<usize> {
        q.iter().map(|&i| p[i]).collect()
    }
    fn inverse(p: &[usize]) -> Vec<usize> {
        let mut inv = vec![0; p.len()];
        for (i, &pi) in p.iter().enumerate() {
            inv[pi] = i;
        }
        inv
    }
    fn perms(n: usize) -> Vec<Vec<usize>> {
        if n == 0 {
            return vec![vec![]];
        }
        let mut out = Vec::new();
        for p in perms(n - 1) {
            for pos in 0..n {
                let mut q = p.clone();
                q.insert(pos, n - 1);
                out.push(q);
            }
        }
        out
    }
    for n in 2..6 {
        let group = perms(n);
        let mut sub: BTreeSet<Vec<usize>> = BTreeSet::new();
        for a in &group {
            for b in &group {
                sub.insert(compose(&compose(a, b), &compose(&inverse(a), &inverse(b))));
            }
        }
        loop {
            let mut closed = sub.clone();
            for a in &sub {
                for b in &sub {
                    closed.insert(compose(a, b));
                }
            }
            if closed == sub {
                break;
            }
            sub = closed;
        }
        let even: BTreeSet<Vec<usize>> = group.iter().filter(|p| parity(p) == 0).cloned().collect();
        if sub != even {
            return false;
        }
    }
    true
}

// --- Refusal controls: wrong variants that the checks must reject ---

/// A triangle has no one-bit tag and is not bipartite, but has a two-bit tag.
pub fn refuse_one_bit_tag_on_triangle() -> bool {
    let tri = [(0, 1), (1, 2), (0, 2)];
    !tag_exists(3, &tri, 1) && !bipartite(3, &tri) && tag_exists(3, &tri, 2)
}

/// frustration = |E| - maxcut + 1 must fail on some instance with an edge.
pub fn refuse_shifted_maxcut_identity(rng: &mut PyRandom) -> bool {
    for _ in 0..50 {
        let n = rng.randint(2, 6) as usize;
        let e = random_graph(rng, n, P_0_7);
        if !e.is_empty() && frustration_index(n, &e, &vec![1; e.len()]) != e.len() - max_cut(n, &e) + 1 {
            return true;
        }
    }
    false
}

/// Dropping the final unit clause breaks the model-count identity on some instance.
pub fn refuse_xor_chain_without_unit_clause(rng: &mut PyRandom) -> bool {
    for _ in 0..50 {
        let n = rng.randint(1, 4) as usize;
        let k = rng.randint(1, 3);
        let monos: Vec<Monomial> = (0..k).map(|_| random_monomial(rng, n)).collect();
        let (nvars, clauses) = cnf_for_zero_set(n, &monos);
        if sign_sum(n, &monos) != 2 * count_models(nvars, &clauses[..clauses.len() - 1]) - (1 << n) {
            return true;
        }
    }
    false
}

/// The nine checks in order, with their printed labels. All share one generator seeded
/// with `SEED`, so the order is part of the instance definition.
pub fn run_all() -> Vec<(&'static str, bool)> {
    let mut rng = PyRandom::new(SEED);
    let rng = &mut rng;
    vec![
        ("one-bit tag iff bipartite, two-bit tag iff 4-colourable", check_tags(rng)),
        ("frustration index of the all-negative signing = |E| - maxcut", check_frustration_maxcut(rng)),
        ("balance decided by chord parities of a spanning forest", check_balance_by_chords(rng)),
        ("integer Phi_1 on graphs equals an integer dual certificate", check_integer_phi1_is_lp(rng)),
        ("sum (-1)^p(x) = 2 #models - 2^n for the width-4 CNF", check_sign_sum_reduction(rng)),
        ("commutator subgroup of S_n is A_n (n = 2..5)", check_sn_characters()),
        ("refusal: triangle has no one-bit tag but a two-bit tag", refuse_one_bit_tag_on_triangle()),
        ("refusal: shifted max-cut identity is rejected", refuse_shifted_maxcut_identity(rng)),
        ("refusal: CNF without its unit clause is rejected", refuse_xor_chain_without_unit_clause(rng)),
    ]
}

pub fn main() -> i32 {
    let results = run_all();
    for (label, res) in &results {
        println!("{}{}", if *res { "PASS " } else { "FAIL " }, label);
    }
    if results.iter().all(|(_, r)| *r) {
        0
    } else {
        1
    }
}
