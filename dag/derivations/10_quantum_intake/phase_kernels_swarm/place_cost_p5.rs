// place_cost_p5.rs: integers only. Place-dependent p = 5 kernels outside the
// fixed-coordinate quadratic family, including one that also self-composes.
// Simultaneous site permutation, diagonal gauge, and onsite phases are distinct.
// Review regressions added 2026-11-17 await native Rust replay.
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

fn conjugated_quadratic_table() -> Table {
    (0..5).map(|x| (0..5).map(|y| {
        let d = (SIGMA[y] + 5 - SIGMA[x]) % 5;
        d * d % 5
    }).collect()).collect()
}

#[test]
fn a_site_permuted_quadratic_keeps_mass_and_self_composes() {
    let e = conjugated_quadratic_table();
    assert_eq!(e, vec![
        vec![0, 4, 1, 4, 1], vec![4, 0, 1, 1, 4],
        vec![1, 1, 0, 4, 4], vec![4, 1, 4, 0, 1], vec![1, 4, 4, 1, 0],
    ]);
    assert!(keeps_mass(&e, 5));
    assert!(self_composes(&e, 5));
    let gauss2 = vec![1i64, 0, 2, 2, 0];
    assert!(!zero_mod(&gauss2));
    for x in 0..5 { for y in 0..5 {
        let mut square = vec![0i64; 5];
        for m in 0..5 { square[(e[x][m] + e[m][y]) % 5] += 1; }
        // K^2(x,y) = G(2) z^{3 (sigma(y)-sigma(x))^2}, 2^{-1} = 3 mod 5.
        // Equality of these count vectors is stronger than cyclotomic equality.
        assert_eq!(square, rot(&gauss2, 3 * e[x][y] % 5));
    }}
}

#[test]
fn self_composition_does_not_force_quadratic_in_the_fixed_shift_coordinate() {
    let e = conjugated_quadratic_table();
    let m = mixed(&e, 5);
    assert_eq!(&m[..5], &[2, 4, 2, 1, 1]);
    assert_ne!(m[0], m[1]);
    // Every a(y-x)^2+b(y-x)+f(y)-f(x)+g(x) has constant mixed difference.
    // This excludes precisely that fixed-coordinate family. The witness IS a
    // simultaneous site-permutation conjugate of the ordinary quadratic kernel;
    // it does not refute equivalence classes allowing arbitrary site bijections.
    for x in 0..5 { for y in 0..5 {
        let d = (SIGMA[y] + 5 - SIGMA[x]) % 5;
        assert_eq!(e[x][y], d * d % 5);
    }}
}

/// Every mass-keeping p = 5 phase table can be dephased to a table A whose first
/// row and column are zero. Each remaining row is (0, a permutation of 1..4),
/// and every pair of rows has each difference residue exactly once.
fn all_dephased_mass_tables_p5() -> Vec<Table> {
    let rows: Vec<Vec<usize>> = perms(5).into_iter().filter(|r| r[0] == 0).collect();
    assert_eq!(rows.len(), 24);
    fn extend(prefix: &mut Table, rows: &[Vec<usize>], out: &mut Vec<Table>) {
        if prefix.len() == 5 {
            out.push(prefix.clone());
            return;
        }
        for row in rows {
            let compatible = prefix.iter().all(|other| {
                let mut h = [0usize; 5];
                for y in 0..5 { h[(row[y] + 5 - other[y]) % 5] += 1; }
                h == [1; 5]
            });
            if compatible {
                prefix.push(row.clone());
                extend(prefix, rows, out);
                prefix.pop();
            }
        }
    }
    let mut out = Vec::new();
    extend(&mut vec![vec![0; 5]], &rows, &mut out);
    out
}

#[test]
fn complete_p5_census_modulo_diagonal_conjugacy_and_global_phase() {
    // For any exponent table W, let
    //   A[x][y] = W[x][y] - W[x][0] - W[0][y] + W[0][0],
    //   r[x] = W[x][0] - W[0][0], c[y] = W[0][y].
    // Then W=A+r[x]+c[y]. Diagonal conjugacy by z^r[x] leaves A+s[y]
    // with s=r+c; a global phase makes s[0]=0. Both operations preserve
    // mass keeping and scalar-times-phase self-composition. Thus the 144
    // dephased A and 5^4 profiles s cover ALL p=5 tables, modulo those two
    // operations. Each orbit has 5^5 raw tables. This uses Z[zeta_5]: exact
    // order in an arbitrary characteristic is insufficient.
    let dephased = all_dephased_mass_tables_p5();
    assert_eq!(dephased.len(), 144);
    assert!(dephased.iter().all(|a| keeps_mass(a, 5)));

    // Finite classification to compare with the exhaustive census:
    // A[x][y]=k*u[x]*u[y], s[y]=c*u[y]^2+d*u[y], all modulo 5,
    // with u a permutation fixing 0 and 1, k,c != 0, and d arbitrary.
    // There are 6*4*4*5 = 480 distinct canonical candidates.
    let mut expected = std::collections::HashSet::new();
    for u in perms(5).into_iter().filter(|u| u[0] == 0 && u[1] == 1) {
        for k in 1..5 {
            let a: Vec<usize> = (0..25).map(|i| k * u[i / 5] * u[i % 5] % 5).collect();
            for c in 1..5 { for d in 0..5 {
                let s: Vec<usize> = (0..5).map(|y| (c * u[y] * u[y] + d * u[y]) % 5).collect();
                assert!(expected.insert((a.clone(), s)));
            }}
        }
    }
    assert_eq!(expected.len(), 480);

    let (mut checked, mut accepted, mut accepting_a) = (0usize, 0usize, 0usize);
    for a in &dephased {
        let key_a: Vec<usize> = a.iter().flatten().copied().collect();
        let mut per_a = 0;
        for code in 0..5usize.pow(4) {
            let mut n = code;
            let mut s = vec![0usize; 5];
            for y in 1..5 { s[y] = n % 5; n /= 5; }
            let e: Table = (0..5).map(|x| (0..5).map(|y| (a[x][y] + s[y]) % 5).collect()).collect();
            let actual = self_composes(&e, 5);
            let predicted = expected.contains(&(key_a.clone(), s.clone()));
            assert_eq!(actual, predicted, "A={a:?}, s={s:?}");
            checked += 1;
            per_a += actual as usize;
        }
        let symmetric = (0..5).all(|x| (0..5).all(|y| a[x][y] == a[y][x]));
        assert_eq!(per_a, if symmetric { 20 } else { 0 });
        accepted += per_a;
        accepting_a += (per_a != 0) as usize;
    }
    assert_eq!((checked, accepted, accepting_a), (90_000, 480, 24));
    assert_eq!(dephased.len() * 5usize.pow(9), 281_250_000); // all raw mass keepers
    assert_eq!(accepted * 5usize.pow(5), 1_500_000); // all raw self-composing keepers
}
// Repeated-composition control using exact characteristic-zero cyclotomic helpers.
// Native Rust replay is pending.

#[test]
fn p7_self_composition_is_not_closed_under_repeated_squaring() {
    // In Z[zeta_7], W(x,y) = xy + 2y^2 keeps mass. Completing the square gives
    // K^2 = G(2) K', with W'(x,y) = 6x^2 + 5xy + y^2 and
    // G(2) = sum_m zeta_7^(2m^2) != 0. However, (K')^2 = 7J, where
    // J(x,y) = 1 exactly when y = -x. Thus K self-composes but K' does not.
    // Both identities below check all 49 entries as exact integer histograms.
    let p = 7usize;
    let w: Table = (0..p).map(|x| (0..p).map(|y|
        (x * y + 2 * y * y) % p
    ).collect()).collect();
    let next: Table = (0..p).map(|x| (0..p).map(|y|
        (6 * x * x + 5 * x * y + y * y) % p
    ).collect()).collect();

    assert!(keeps_mass(&w, p));
    assert!(keeps_mass(&next, p));
    assert!(self_composes(&w, p));
    assert!(!self_composes(&next, p));

    let mut gauss2 = vec![0i64; p];
    for m in 0..p { gauss2[2 * m * m % p] += 1; }
    assert_eq!(gauss2, vec![1, 2, 2, 0, 2, 0, 0]);
    assert!(!zero_mod(&gauss2));

    // G(2) conjugate(G(2)) = 7; the difference from 7 is 6 Phi_7.
    let mut gauss_norm = vec![0i64; p];
    for m in 0..p { for n in 0..p {
        let a = 2 * m * m % p;
        let b = 2 * n * n % p;
        gauss_norm[(a + p - b) % p] += 1;
    }}
    assert_eq!(gauss_norm, vec![13, 6, 6, 6, 6, 6, 6]);
    assert!(zeq(&gauss_norm, &[7, 0, 0, 0, 0, 0, 0]));

    let (mut nonzero, mut zero) = (0usize, 0usize);
    for x in 0..p { for y in 0..p {
        let mut square = vec![0i64; p];
        let mut next_square = vec![0i64; p];
        for m in 0..p {
            square[(w[x][m] + w[m][y]) % p] += 1;
            next_square[(next[x][m] + next[m][y]) % p] += 1;
        }

        // 8 = 1 mod 7, so 2y^2 - (x+y)^2/(4*2)
        // equals 6x^2 + 5xy + y^2. Count equality is stronger than zeq.
        assert_eq!(square, rot(&gauss2, next[x][y]),
            "first square at ({},{})", x, y);
        assert!(!zero_mod(&square));

        if (x + y) % p == 0 {
            // The intermediate phase is constantly zero: sum = 7.
            assert_eq!(next_square, vec![7, 0, 0, 0, 0, 0, 0],
                "second square at ({},{})", x, y);
            assert!(!zero_mod(&next_square));
            nonzero += 1;
        } else {
            // The intermediate phase hits every residue once: sum = 0.
            assert_eq!(next_square, vec![1; p],
                "second square at ({},{})", x, y);
            assert!(zero_mod(&next_square));
            zero += 1;
        }
    }}
    assert_eq!((nonzero, zero), (7, 42));
    // Consequently K^4 = 7 G(2)^2 J is sparse. One selfcomposition receipt
    // does not certify closure under repeated squaring or arbitrary products.
}
