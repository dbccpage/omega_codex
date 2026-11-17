// place_cost_p5.rs: integers only. A place-dependent step cost at p = 5 that keeps mass
// and is no relabelled quadratic (review of PR #293, 2026-11-17), and why p = 3 closed.
//
// Elements of Z[z], z of exact order p prime, in characteristic zero: count vectors
// n[j] (coefficient of z^j), equal in Z[z] iff their difference is a constant vector
// (Phi_p = 1 + x + ... + x^(p-1) is the minimal polynomial of z). This is the carrier
// the census reads K K† = p·I in; in a finite field it fails (F11, z = 3: 2z^3 + 3z^4 = 0).

fn zero_mod(v: &[i64]) -> bool { v.iter().all(|&c| c == v[0]) }
fn zeq(u: &[i64], v: &[i64]) -> bool {
    let d: Vec<i64> = u.iter().zip(v).map(|(a, b)| a - b).collect();
    zero_mod(&d)
}
fn rot(v: &[i64], j: usize) -> Vec<i64> { let p = v.len(); (0..p).map(|i| v[(i + p - j) % p]).collect() }

type Table = Vec<Vec<usize>>; // e[x][y]: K(x, y) = z^(e[x][y])

fn sigma_table(p: usize, s: &[usize]) -> Table {
    (0..p).map(|x| (0..p).map(|y| (x * s[y]) % p).collect()).collect()
}

/// K K† = p·I in Z[z]: every off-diagonal row pairing sum_y z^(e[x][y] - e[x2][y]) is 0.
fn keeps_mass(e: &Table, p: usize) -> bool {
    for x in 0..p { for x2 in 0..p {
        if x == x2 { continue; }
        let mut h = vec![0i64; p];
        for y in 0..p { h[(e[x][y] + p - e[x2][y]) % p] += 1; }
        if !zero_mod(&h) { return false; }
    }}
    true
}

/// Mixed differences W(x+1,y+1) - W(x+1,y) - W(x,y+1) + W(x,y) mod p, all (x, y).
fn mixed(e: &Table, p: usize) -> Vec<usize> {
    let mut out = vec![];
    for x in 0..p { for y in 0..p {
        let (x1, y1) = ((x + 1) % p, (y + 1) % p);
        out.push((e[x1][y1] + 2 * p - e[x1][y] - e[x][y1] + e[x][y]) % p);
    }}
    out
}

/// K K = lam · (phase kernel): K^2(0,0) != 0 and every entry is z^j · K^2(0,0).
fn self_composes(e: &Table, p: usize) -> bool {
    let s = |x: usize, y: usize| {
        let mut v = vec![0i64; p];
        for m in 0..p { v[(e[x][m] + e[m][y]) % p] += 1; }
        v
    };
    let s00 = s(0, 0);
    if zero_mod(&s00) { return false; }
    (0..p).all(|x| (0..p).all(|y| { let v = s(x, y); (0..p).any(|j| zeq(&v, &rot(&s00, j))) }))
}

fn perms(p: usize) -> Vec<Vec<usize>> {
    fn go(a: &mut Vec<usize>, k: usize, out: &mut Vec<Vec<usize>>) {
        if k == a.len() { out.push(a.clone()); return; }
        for i in k..a.len() { a.swap(k, i); go(a, k + 1, out); a.swap(k, i); }
    }
    let mut out = vec![];
    go(&mut (0..p).collect(), 0, &mut out);
    out
}

const SIGMA: [usize; 5] = [0, 2, 1, 3, 4];

#[test]
fn counterexample_keeps_mass() {
    let e = sigma_table(5, &SIGMA);
    assert!(keeps_mass(&e, 5));
    // the 20 off-diagonal pairings each hit every residue once
    for x in 0..5 { for x2 in 0..5 {
        if x == x2 { continue; }
        let mut h = vec![0; 5];
        for y in 0..5 { h[(e[x][y] + 5 - e[x2][y]) % 5] += 1; }
        assert_eq!(h, vec![1; 5], "x={} x'={}", x, x2);
    }}
}

#[test]
fn counterexample_differences() {
    let p = 5;
    let w = sigma_table(p, &SIGMA);
    let mixed_y: Vec<usize> = (0..p).map(|y| (w[1][(y + 1) % p] + 10 - w[1][y] - w[0][(y + 1) % p] + w[0][y]) % p).collect();
    assert_eq!(mixed_y, vec![2, 4, 2, 1, 1]);
    // c(x, d) = W(x, x + d); second difference in d at d = 0 varies with the site
    let c = |x: usize, d: usize| w[x][(x + d) % p];
    let second: Vec<usize> = (0..p).map(|x| (c(x, 2) + 10 - 2 * c(x, 1) + c(x, 0)) % p).collect();
    assert_eq!(second, vec![0, 3, 3, 0, 4]);
}

#[test]
fn relabelled_quadratics_have_constant_mixed_difference() {
    // W(x, y) = a(y-x)^2 + b(y-x) + f(y) - f(x) + g(x) mod p is linear in (f, g), so it is
    // enough to check the quadratic part for every a, b and each basis f = δ_j, g = δ_j.
    for &p in &[3usize, 5, 7] {
        for a in 1..p { for b in 0..p {
            let e: Table = (0..p).map(|x| (0..p).map(|y| { let d = (y + p - x) % p; (a * d * d + b * d) % p }).collect()).collect();
            assert!(mixed(&e, p).iter().all(|&m| m == (2 * p - 2 * a) % p), "p={} a={} b={}", p, a, b);
        }}
        for j in 0..p {
            let f: Table = (0..p).map(|x| (0..p).map(|y| ((y == j) as usize + p - (x == j) as usize) % p).collect()).collect();
            let g: Table = (0..p).map(|x| (0..p).map(|_| (x == j) as usize).collect()).collect();
            assert!(mixed(&f, p).iter().all(|&m| m == 0));
            assert!(mixed(&g, p).iter().all(|&m| m == 0));
        }
    }
    // so the counterexample, whose mixed differences are not constant, is outside the family
    let m = mixed(&sigma_table(5, &SIGMA), 5);
    assert!(m.iter().any(|&v| v != m[0]));
}

#[test]
fn p5_has_100_outside_p3_has_none() {
    // K = z^(x σ(y)) keeps mass for every permutation σ; its mixed differences are
    // σ(y+1) − σ(y), constant iff σ is affine. Z/3: all 6 permutations are affine, which is
    // why the p = 3 census closed. Z/5: 120 permutations, 20 affine, 100 outside.
    for &(p, all, affine) in &[(3usize, 6usize, 6usize), (5, 120, 20)] {
        let ps = perms(p);
        assert_eq!(ps.len(), all);
        assert!(ps.iter().all(|s| keeps_mass(&sigma_table(p, s), p)));
        let aff = ps.iter().filter(|s| { let m = mixed(&sigma_table(p, s), p); m.iter().all(|&v| v == m[0]) }).count();
        assert_eq!(aff, affine, "p={}", p);
    }
}

#[test]
fn none_of_the_sigma_kernels_self_composes() {
    // a candidate extra term: K K = lam · (phase kernel). It rules out all 120 at p = 5.
    let ps = perms(5);
    assert_eq!(ps.iter().filter(|s| self_composes(&sigma_table(5, s), 5)).count(), 0);
    // a translation-invariant quadratic does self-compose (control)
    let q: Table = (0..5).map(|x| (0..5).map(|y| { let d = (y + 5 - x) % 5; d * d % 5 }).collect()).collect();
    assert!(keeps_mass(&q, 5) && self_composes(&q, 5));
}

#[test]
fn onsite_phase_g_changes_the_spectrum() {
    // p = 3, a = 1, f = 0: g = 0 gives trace 3; g = (0, 0, 1) gives trace 2 + z.
    // g keeps K K† = 3·I but is an onsite operation, not a change of basis.
    let p = 3;
    let trace = |g: [usize; 3]| { let mut v = vec![0i64; p]; for x in 0..p { v[g[x] % p] += 1; } v };
    let t0 = trace([0, 0, 0]);
    let t1 = trace([0, 0, 1]);
    assert!(zeq(&t0, &vec![3, 0, 0]));
    assert!(zeq(&t1, &vec![2, 1, 0]));
    assert!(!zeq(&t0, &t1));
    let e: Table = (0..p).map(|x| (0..p).map(|y| { let d = (y + p - x) % p; (d * d + [0, 0, 1][x]) % p }).collect()).collect();
    assert!(keeps_mass(&e, p));
}

#[test]
fn finite_field_breaks_the_histogram_converse() {
    // F11, z = 3 has order 5; counts (0,0,0,2,3) are not flat, yet 2 z^3 + 3 z^4 = 0 in F11.
    let pw: Vec<u64> = (0..5).map(|j| 3u64.pow(j) % 11).collect();
    assert_eq!(pw, vec![1, 3, 9, 5, 4]);
    assert_eq!((2 * pw[3] + 3 * pw[4]) % 11, 0);
    // in Z[z] (characteristic zero) the same counts are not zero
    assert!(!zero_mod(&[0, 0, 0, 2, 3]));
}

#[test]
fn p3_keepers_that_self_compose() {
    // all 3^9 place-dependent tables c[x][d] at p = 3: 486 keep mass, 324 of those self-compose,
    // and 18 of the 324 are translation invariant (the quadratics of §3)
    let p = 3;
    let (mut keep, mut sc, mut ti) = (0, 0, 0);
    for m in 0..3usize.pow(9) {
        let mut c = [0usize; 9];
        let mut t = m;
        for i in 0..9 { c[i] = t % p; t /= p; }
        let e: Table = (0..p).map(|x| (0..p).map(|y| c[x * p + (y + p - x) % p]).collect()).collect();
        if !keeps_mass(&e, p) { continue; }
        keep += 1;
        if self_composes(&e, p) {
            sc += 1;
            if (0..p).all(|d| (0..p).all(|x| c[x * p + d] == c[d])) { ti += 1; }
        }
    }
    assert_eq!((keep, sc, ti), (486, 324, 18));
}
