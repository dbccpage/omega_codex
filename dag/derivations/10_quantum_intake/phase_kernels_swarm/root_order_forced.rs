//! Which root order is forced. Kernel K(x,y) = z^(c(y-x)) on Z/N, z of exact order M,
//! c: Z/N -> Z/M with c(0) = 0. Mass keeping: for every d != 0,
//! sum_x z^(c(x+d)-c(x)) = 0, decided exactly as "count polynomial divisible by Phi_M".
//! Self-composition: K K = lam K' with K' a shift-invariant phase kernel.
//! Integers only.

fn polydiv(a: &[i64], b: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let mut r = a.to_vec();
    let db = b.len() - 1;
    if r.len() < b.len() { return (vec![0], r); }
    let mut q = vec![0i64; r.len() - db];
    for i in (0..q.len()).rev() {
        let c = r[i + db];
        q[i] = c;
        if c != 0 { for j in 0..=db { r[i + j] -= c * b[j]; } }
    }
    r.truncate(db.max(1));
    (q, r)
}

fn phi(m: usize) -> Vec<i64> {
    let mut p = vec![0i64; m + 1];
    p[0] = -1;
    p[m] = 1;
    for d in 1..m { if m % d == 0 { p = polydiv(&p, &phi(d)).0; } }
    while p.len() > 1 && *p.last().unwrap() == 0 { p.pop(); }
    p
}

fn vanishes(n: &[i64], ph: &[i64]) -> bool { polydiv(n, ph).1.iter().all(|&x| x == 0) }

fn mass_keep(n: usize, m: usize, ph: &[i64], c: &[usize]) -> bool {
    (1..n).all(|d| {
        let mut v = vec![0i64; m];
        for x in 0..n { v[(c[(x + d) % n] + m - c[x]) % m] += 1; }
        vanishes(&v, ph)
    })
}

fn self_compose(n: usize, m: usize, ph: &[i64], c: &[usize]) -> bool {
    let s: Vec<Vec<i64>> = (0..n).map(|d| {
        let mut v = vec![0i64; m];
        for k in 0..n { v[(c[k] + c[(d + n - k) % n]) % m] += 1; }
        v
    }).collect();
    if vanishes(&s[0], ph) { return false; }
    (1..n).all(|d| (0..m).any(|j| {
        let mut w = s[d].clone();
        for e in 0..m { w[(e + j) % m] -= s[0][e]; }
        vanishes(&w, ph)
    }))
}

fn in_order(k: usize, m: usize, c: &[usize]) -> bool { m % k == 0 && c.iter().all(|&v| v % (m / k) == 0) }

/// (mass keeping, mass keeping and self-composing, mass keeping with a phase outside order k)
fn census(n: usize, m: usize, k: usize) -> (u64, u64, u64) {
    let ph = phi(m);
    let mut c = vec![0usize; n];
    let (mut a, mut b, mut o) = (0, 0, 0);
    for idx in 0..(m as u64).pow((n - 1) as u32) {
        let mut t = idx;
        for x in 1..n { c[x] = (t % m as u64) as usize; t /= m as u64; }
        if mass_keep(n, m, &ph, &c) {
            a += 1;
            if self_compose(n, m, &ph, &c) { b += 1; }
            if !in_order(k, m, &c) { o += 1; }
        }
    }
    (a, b, o)
}

#[test]
fn cyclotomic_sanity() {
    assert_eq!(phi(12), vec![1, 0, -1, 0, 1]);
    assert_eq!(phi(8), vec![1, 0, 0, 0, 1]);
    assert_eq!(phi(6), vec![1, -1, 1]);
    assert_eq!(phi(9), vec![1, 0, 0, 1, 0, 0, 1]);
    // five sixth roots can vanish: 1 + z^3 + 1 + z^2 + z^4 = 0
    assert!(vanishes(&[2, 0, 1, 1, 1, 0], &phi(6)));
}

#[test]
fn two_sites_force_order_four() {
    for m in 1..=24 {
        let expect = if m % 4 == 0 { (2, 0, 0) } else { (0, 0, 0) };
        assert_eq!(census(2, m, 4), expect, "N=2 M={}", m);
    }
}

#[test]
fn odd_primes_force_order_p() {
    for &(p, mmax) in &[(3usize, 30usize), (5, 20), (7, 14)] {
        for m in 1..=mmax {
            let e = (p * (p - 1)) as u64;
            let expect = if m % p == 0 { (e, e, 0) } else { (0, 0, 0) };
            assert_eq!(census(p, m, p), expect, "N={} M={}", p, m);
        }
    }
}

#[test]
fn survivors_at_p5_are_quadratic() {
    let (p, ph) = (5usize, phi(5));
    let mut found = Vec::new();
    for idx in 0..625usize {
        let c: Vec<usize> = (0..p).map(|x| if x == 0 { 0 } else { idx / 5usize.pow(x as u32 - 1) % 5 }).collect();
        if mass_keep(p, p, &ph, &c) { found.push(c); }
    }
    let mut quad = Vec::new();
    for a in 1..p { for b in 0..p { quad.push((0..p).map(|x| (a * x * x + b * x) % p).collect::<Vec<_>>()); } }
    found.sort(); quad.sort();
    assert_eq!(found, quad);
}

#[test]
fn even_sites_never_self_compose() {
    let n4: Vec<u64> = (1..=16).map(|m| census(4, m, 8).0).collect();
    assert_eq!(n4, vec![0, 4, 0, 8, 0, 12, 0, 16, 0, 20, 0, 24, 0, 28, 0, 32]);
    for m in 1..=16 { assert_eq!(census(4, m, 8).1, 0, "N=4 M={}", m); }
    let n6: Vec<u64> = (1..=12).map(|m| census(6, m, 12).0).collect();
    assert_eq!(n6, vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]);
    assert_eq!(census(6, 12, 12).1, 0);
    let n8: Vec<u64> = (1..=8).map(|m| census(8, m, 16).0).collect();
    assert_eq!(n8, vec![0, 0, 0, 32, 0, 0, 0, 64]);
    for m in 1..=8 { assert_eq!(census(8, m, 16).1, 0, "N=8 M={}", m); }
    // the real rival at N = 4: circ(1,1,1,-1) keeps mass, does not self-compose
    assert!(mass_keep(4, 2, &phi(2), &[0, 0, 0, 1]));
    assert!(!self_compose(4, 2, &phi(2), &[0, 0, 0, 1]));
}

#[test]
fn even_sites_do_not_confine_the_phase() {
    // N=2: mass keeping needs 4 | M and every phase stays in the order-4 subgroup.
    assert_eq!(census(2, 8, 4), (2, 0, 0));
    assert_eq!(census(2, 16, 4), (2, 0, 0));
    // N=4: mass keeping needs only 2 | M, and phases leave the order-2 subgroup as M grows.
    assert_eq!(census(4, 8, 2), (16, 0, 12));
    assert_eq!(census(4, 16, 8), (32, 0, 16));
    // N=8: mass keeping needs 4 | M for M <= 8, but at M=8 half the kernels use order-8 phases.
    assert_eq!(census(8, 8, 4), (64, 0, 32));
}
