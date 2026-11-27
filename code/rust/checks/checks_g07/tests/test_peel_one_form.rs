//! Checks for DER-11000 (`Computation.PeelOneForm`, Rust module
//! `omega_codex_kernels::spine::information::peel_one_form`).
//!
//! What is compared with what:
//! - the fibre criterion (degree at most 2 on every coset of `K` iff the third-difference form
//!   vanishes on `K`) against truth tables, every cubic part on 4 variables and every subspace
//!   of dimension 3 or 4, and every cubic part on 5 variables with sampled lower terms;
//! - `Form3::solve` against exhaustive search over all families of `k` forms, for `k` = 1, 2, 3
//!   on 6 to 8 variables, including instances with no map;
//! - named instances: the fourth elementary symmetric cubic restricted to `a + b = 0`, two
//!   disjoint triples, and a five-line configuration on 7 points with no rank-2 map;
//! - hidden instances on 64 variables.
//!
//! The form used by the exhaustive side (`t_perm`, monomial by monomial) is written here
//! independently of the tensor code under test. Finite checks are evidence for the cases
//! run; the statement for all sizes is the Lean module, and the candidate count is OWE-9000.

use omega_codex_kernels::spine::information::peel_one_form::{annihilator, branch_bound, rank, Form3};

type Mono = (usize, usize, usize);

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn par(x: u64) -> bool {
    x.count_ones() & 1 == 1
}

/// Third-difference form by the permanent of each 3 x 3 minor.
fn t_perm(monos: &[Mono], u: u64, v: u64, w: u64) -> bool {
    let b = |x: u64, i: usize| (x >> i) & 1 == 1;
    let mut acc = false;
    for &(i, j, k) in monos {
        acc ^= (b(u, i) & b(v, j) & b(w, k))
            ^ (b(u, i) & b(v, k) & b(w, j))
            ^ (b(u, j) & b(v, i) & b(w, k))
            ^ (b(u, j) & b(v, k) & b(w, i))
            ^ (b(u, k) & b(v, i) & b(w, j))
            ^ (b(u, k) & b(v, j) & b(w, i));
    }
    acc
}

/// The row `w -> T(u, v, w)` as a coordinate mask, from the same permanent expansion grouped by `w`.
fn row_perm(monos: &[Mono], u: u64, v: u64) -> u64 {
    let b = |x: u64, i: usize| (x >> i) & 1 == 1;
    let mut row = 0u64;
    for &(i, j, k) in monos {
        row ^= u64::from((b(u, i) & b(v, j)) ^ (b(u, j) & b(v, i))) << k;
        row ^= u64::from((b(u, i) & b(v, k)) ^ (b(u, k) & b(v, i))) << j;
        row ^= u64::from((b(u, j) & b(v, k)) ^ (b(u, k) & b(v, j))) << i;
    }
    row
}

fn null_on(monos: &[Mono], basis: &[u64]) -> bool {
    for a in 0..basis.len() {
        for b in a + 1..basis.len() {
            let row = row_perm(monos, basis[a], basis[b]);
            if basis[b + 1..].iter().any(|&w| par(row & w)) {
                return false;
            }
        }
    }
    true
}

fn all_triples(n: usize) -> Vec<Mono> {
    let mut out = Vec::new();
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                out.push((i, j, k));
            }
        }
    }
    out
}

/// Exhaustive: does some family of `k` independent forms have a null common kernel?
fn brute_exists(monos: &[Mono], n: usize, k: usize) -> bool {
    fn rec(monos: &[Mono], n: usize, k: usize, start: u64, chosen: &mut Vec<u64>) -> bool {
        if chosen.len() == k {
            return rank(chosen) == k && null_on(monos, &annihilator(chosen, n));
        }
        for f in start..(1u64 << n) {
            chosen.push(f);
            if rec(monos, n, k, f + 1, chosen) {
                return true;
            }
            chosen.pop();
        }
        false
    }
    rec(monos, n, k, 1, &mut Vec::new())
}

fn random_invertible(n: usize, rng: &mut Rng) -> Vec<u64> {
    loop {
        let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        let rows: Vec<u64> = (0..n).map(|_| rng.next() & mask).collect();
        if rank(&rows) == n {
            return rows;
        }
    }
}

/// The monomials of the form `T'(u, v, w) = T(A u, A v, A w)`, with `A e_i = cols[i]`.
fn transport(monos: &[Mono], cols: &[u64]) -> Vec<Mono> {
    let n = cols.len();
    all_triples(n)
        .into_iter()
        .filter(|&(i, j, k)| t_perm(monos, cols[i], cols[j], cols[k]))
        .collect()
}

/// Every monomial meets the first `k` coordinates, then the coordinates are mixed.
fn planted(n: usize, k: usize, keep_one_in: u64, rng: &mut Rng) -> Vec<Mono> {
    let base: Vec<Mono> = all_triples(n)
        .into_iter()
        .filter(|&(i, _, _)| i < k)
        .filter(|_| rng.below(keep_one_in) == 0)
        .collect();
    transport(&base, &random_invertible(n, rng))
}

fn random_monos(n: usize, keep_one_in: u64, rng: &mut Rng) -> Vec<Mono> {
    all_triples(n).into_iter().filter(|_| rng.below(keep_one_in) == 0).collect()
}

fn solve(monos: &[Mono], n: usize, k: usize) -> (Option<Vec<u64>>, u64) {
    let mut branches = 0;
    let out = Form3::from_cubic_monomials(n, monos).unwrap().solve(k, &mut branches);
    (out, branches)
}

fn assert_valid(monos: &[Mono], n: usize, k: usize, basis: &[u64]) {
    assert_eq!(basis.len(), n - k, "dimension of the returned subspace");
    assert_eq!(rank(basis), n - k, "returned vectors are independent");
    assert!(null_on(monos, basis), "T vanishes on the returned subspace");
}

// ---------- the fibre criterion against truth tables ----------

fn anf_degree(table: &[bool], d: usize) -> i32 {
    let mut a = table.to_vec();
    for i in 0..d {
        for x in 0..(1usize << d) {
            if (x >> i) & 1 == 1 {
                a[x] ^= a[x ^ (1 << i)];
            }
        }
    }
    (0..(1usize << d)).filter(|&s| a[s]).map(|s| s.count_ones() as i32).max().unwrap_or(-1)
}

fn eval_poly(monos: &[u64], x: u64) -> bool {
    monos.iter().fold(false, |acc, &s| acc ^ (x & s == s))
}

fn subspaces(n: usize, d: usize) -> Vec<Vec<u64>> {
    // one basis per subspace of dimension d, found as kernels of n - d independent forms
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    fn rec(
        n: usize,
        need: usize,
        start: u64,
        chosen: &mut Vec<u64>,
        seen: &mut std::collections::BTreeSet<Vec<u64>>,
        out: &mut Vec<Vec<u64>>,
    ) {
        if chosen.len() == need {
            if rank(chosen) == need {
                let mut span: Vec<u64> = (0..(1u64 << n))
                    .filter(|&x| chosen.iter().all(|&f| !par(f & x)))
                    .collect();
                span.sort_unstable();
                if seen.insert(span) {
                    out.push(annihilator(chosen, n));
                }
            }
            return;
        }
        for f in start..(1u64 << n) {
            chosen.push(f);
            rec(n, need, f + 1, chosen, seen, out);
            chosen.pop();
        }
    }
    rec(n, n - d, 1, &mut Vec::new(), &mut seen, &mut out);
    out
}

fn quadratic_on_every_coset(poly: &[u64], basis: &[u64], n: usize) -> bool {
    let d = basis.len();
    let point = |a: u64, y: usize| (0..d).filter(|r| (y >> r) & 1 == 1).fold(a, |acc, r| acc ^ basis[r]);
    let mut covered = vec![false; 1 << n];
    for a in 0..(1u64 << n) {
        if covered[a as usize] {
            continue;
        }
        let table: Vec<bool> = (0..(1usize << d))
            .map(|y| {
                let x = point(a, y);
                covered[x as usize] = true;
                eval_poly(poly, x)
            })
            .collect();
        if anf_degree(&table, d) > 2 {
            return false;
        }
    }
    true
}

fn fibre_criterion(n: usize, lower_samples: usize, rng: &mut Rng) -> usize {
    let triples = all_triples(n);
    let lower: Vec<u64> = (0..(1u64 << n)).filter(|s| s.count_ones() <= 2).collect();
    let subs: Vec<Vec<u64>> = (3..=n).flat_map(|d| subspaces(n, d)).collect();
    let mut pairs = 0;
    for cm in 0..(1u64 << triples.len()) {
        let monos: Vec<Mono> =
            (0..triples.len()).filter(|i| (cm >> i) & 1 == 1).map(|i| triples[i]).collect();
        let cubic: Vec<u64> = monos.iter().map(|&(i, j, k)| (1 << i) | (1 << j) | (1 << k)).collect();
        for _ in 0..lower_samples {
            let mut poly = cubic.clone();
            poly.extend(lower.iter().filter(|_| rng.below(2) == 0));
            for basis in &subs {
                assert_eq!(
                    quadratic_on_every_coset(&poly, basis, n),
                    null_on(&monos, basis),
                    "fibre criterion, n = {n}"
                );
                pairs += 1;
            }
        }
    }
    pairs
}

#[test]
fn fibre_criterion_matches_truth_tables() {
    let mut rng = Rng(1);
    // 16 cubic parts x 8 lower parts x (15 + 1) subspaces; 1024 x 1 x (155 + 31 + 1)
    assert_eq!(fibre_criterion(4, 8, &mut rng), 16 * 8 * 16);
    assert_eq!(fibre_criterion(5, 1, &mut rng), 1024 * 187);
}

#[test]
fn tensor_agrees_with_the_permanent_formula() {
    let mut rng = Rng(2);
    for _ in 0..50 {
        let n = 3 + rng.below(6) as usize;
        let monos = random_monos(n, 2, &mut rng);
        let t = Form3::from_cubic_monomials(n, &monos).unwrap();
        for _ in 0..40 {
            let m = (1u64 << n) - 1;
            let (u, v, w) = (rng.next() & m, rng.next() & m, rng.next() & m);
            assert_eq!(t.eval(u, v, w), t_perm(&monos, u, v, w));
            assert_eq!(par(row_perm(&monos, u, v) & w), t_perm(&monos, u, v, w));
        }
        // restriction to a kernel agrees with evaluation on the lifted basis
        let l = 1 + rng.below((1u64 << n) - 1);
        let sub = t.restrict_to_kernel(l).unwrap();
        let basis = sub.ambient_basis().to_vec();
        assert_eq!(rank(&basis), n - 1);
        assert!(basis.iter().all(|&y| !par(l & y)));
        for a in 0..n - 1 {
            for b in 0..n - 1 {
                for c in 0..n - 1 {
                    assert_eq!(
                        sub.eval(1 << a, 1 << b, 1 << c),
                        t_perm(&monos, basis[a], basis[b], basis[c])
                    );
                }
            }
        }
    }
}

// ---------- the search against exhaustive search ----------

fn compare(n: usize, k: usize, instances: usize, seed: u64) -> (usize, usize) {
    let mut rng = Rng(seed);
    let (mut with_map, mut without) = (0, 0);
    for it in 0..instances {
        let monos = if it % 3 == 0 {
            planted(n, k, 2, &mut rng)
        } else {
            let keep = 2 + rng.below(4);
            random_monos(n, keep, &mut rng)
        };
        let (found, _) = solve(&monos, n, k);
        let exists = brute_exists(&monos, n, k);
        assert_eq!(found.is_some(), exists, "n = {n}, k = {k}, instance {it}: {monos:?}");
        match found {
            Some(basis) => {
                assert_valid(&monos, n, k, &basis);
                with_map += 1;
            }
            None => without += 1,
        }
    }
    (with_map, without)
}

#[test]
fn search_agrees_with_exhaustive_search_one_form() {
    let (yes, no) = compare(6, 1, 120, 11);
    assert!(yes >= 20 && no >= 20, "both outcomes occur: {yes} with, {no} without");
    let (yes, no) = compare(7, 1, 120, 12);
    assert!(yes >= 20 && no >= 20, "both outcomes occur: {yes} with, {no} without");
}

#[test]
fn search_agrees_with_exhaustive_search_two_forms() {
    let (yes, _) = compare(6, 2, 80, 21);
    assert!(yes >= 20);
    let (yes, no) = compare(7, 2, 80, 22);
    assert!(yes >= 20 && no >= 5, "both outcomes occur: {yes} with, {no} without");
    let (yes, no) = compare(8, 2, 16, 23);
    assert!(yes >= 4 && no >= 4, "both outcomes occur: {yes} with, {no} without");
}

#[test]
fn search_agrees_with_exhaustive_search_three_forms() {
    let (yes, _) = compare(7, 3, 8, 31);
    assert!(yes >= 4);
}

// ---------- named instances ----------

#[test]
fn elementary_symmetric_cubic_has_seven_one_form_maps_and_one_is_a_factor() {
    // e3(a, b, c, d): on a + b = 0 it restricts to a (c + d), quadratic and not zero.
    let monos = all_triples(4);
    let valid: Vec<u64> = (1u64..16).filter(|&l| null_on(&monos, &annihilator(&[l], 4))).collect();
    assert_eq!(valid, vec![0b0011, 0b0101, 0b0110, 0b1001, 0b1010, 0b1100, 0b1111]);
    // the cubic vanishes as a function on the kernel of exactly one of them: a + b + c + d
    // divides it, and the other six maps are not factors
    let cubic: Vec<u64> = monos.iter().map(|&(i, j, k)| (1 << i) | (1 << j) | (1 << k)).collect();
    let vanishing: Vec<u64> = (1u64..16)
        .filter(|&l| (0u64..16).filter(|&x| !par(l & x)).all(|x| !eval_poly(&cubic, x)))
        .collect();
    assert_eq!(vanishing, vec![0b1111]);
    let (found, _) = solve(&monos, 4, 1);
    assert_valid(&monos, 4, 1, &found.unwrap());
    assert!(solve(&monos, 4, 0).0.is_none());
}

#[test]
fn two_disjoint_triples_need_two_forms() {
    let monos = vec![(0, 1, 2), (3, 4, 5)];
    assert!(solve(&monos, 6, 1).0.is_none());
    assert!(!brute_exists(&monos, 6, 1));
    let (found, _) = solve(&monos, 6, 2);
    assert_valid(&monos, 6, 2, &found.unwrap());
}

#[test]
fn five_lines_on_seven_points_have_no_two_form_map() {
    // T = e126 + e147 + e235 + e367 + e456 (1-based). The linear system Omega ^ T = 0 on
    // bivectors has the single solution e12 + e37 + e45, of rank 6, so it yields no map.
    let monos = vec![(0, 1, 5), (0, 3, 6), (1, 2, 4), (2, 5, 6), (3, 4, 5)];
    assert!(solve(&monos, 7, 2).0.is_none());
    assert!(!brute_exists(&monos, 7, 2));
    let (found, _) = solve(&monos, 7, 3);
    assert_valid(&monos, 7, 3, &found.unwrap());
    assert!(brute_exists(&monos, 7, 3));
    // the bivector: for every 5-subset, the sum over its 2 + 3 splits vanishes
    let omega = [(0usize, 1usize), (2, 6), (3, 4)];
    let has = |p: (usize, usize)| omega.contains(&p);
    let tri = |t: Mono| monos.contains(&t);
    let mut five = [0usize; 5];
    fn subsets(n: usize, k: usize, start: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            subsets(n, k, i + 1, cur, out);
            cur.pop();
        }
    }
    let mut all5 = Vec::new();
    subsets(7, 5, 0, &mut Vec::new(), &mut all5);
    assert_eq!(all5.len(), 21);
    for s in &all5 {
        five.copy_from_slice(s);
        let mut acc = false;
        for a in 0..5 {
            for b in a + 1..5 {
                let rest: Vec<usize> = (0..5).filter(|&i| i != a && i != b).map(|i| five[i]).collect();
                acc ^= has((five[a], five[b])) && tri((rest[0], rest[1], rest[2]));
            }
        }
        assert!(!acc, "Omega ^ T vanishes on {s:?}");
    }
}

#[test]
fn disjoint_triples_hidden_by_a_change_of_coordinates() {
    let mut rng = Rng(41);
    for k in 2..=3usize {
        let n = 16;
        let base: Vec<Mono> = (0..k).map(|i| (3 * i, 3 * i + 1, 3 * i + 2)).collect();
        let monos = transport(&base, &random_invertible(n, &mut rng));
        let (found, _) = solve(&monos, n, k);
        assert_valid(&monos, n, k, &found.unwrap());
        assert!(solve(&monos, n, k - 1).0.is_none(), "{k} disjoint triples need {k} forms");
    }
}

// ---------- 64 variables ----------

#[test]
fn hidden_maps_on_64_variables() {
    let mut rng = Rng(51);
    for k in 1..=3usize {
        let monos = planted(64, k, 10, &mut rng);
        let (found, branches) = solve(&monos, 64, k);
        assert_valid(&monos, 64, k, &found.unwrap());
        assert!(u128::from(branches) <= branch_bound(k as u32).unwrap());
    }
    // k = 4 by the sampling shortcut, accepted only after the exact null test
    let monos = planted(64, 4, 10, &mut rng);
    let t = Form3::from_cubic_monomials(64, &monos).unwrap();
    let found = t.sample_generic(4, 2000, 7).expect("a generic hidden instance is found by sampling");
    assert_valid(&monos, 64, 4, &found);
}

#[test]
fn a_generic_cubic_on_64_variables_has_no_map_of_rank_at_most_four() {
    let mut rng = Rng(61);
    let monos = random_monos(64, 2, &mut rng);
    for k in 0..=4usize {
        let (found, branches) = solve(&monos, 64, k);
        assert!(found.is_none(), "k = {k}");
        assert_eq!(branches, 0, "every contraction fails the rank test");
    }
}
