// Integers only. Exact check in Z[zeta_M] (reduce mod the cyclotomic polynomial Phi_M).
// Kernel on Z/N: K(x,y) = zeta_M^(A*(y-x)^2). Mass keeping: K K^dagger = N I.

fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }

// polynomial division of p by monic q over Z; returns (quotient, remainder)
fn divmod(p: &[i64], q: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let mut r = p.to_vec();
    let dq = q.len() - 1;
    if r.len() < q.len() { return (vec![0], r); }
    let mut quo = vec![0i64; r.len() - dq];
    for i in (0..quo.len()).rev() {
        let c = r[i + dq];
        quo[i] = c;
        for j in 0..=dq { r[i + j] -= c * q[j]; }
    }
    r.truncate(dq.max(1));
    (quo, r)
}

fn cyclotomic(m: usize) -> Vec<i64> {
    // x^m - 1 divided by Phi_d for every proper divisor d of m
    let mut p = vec![0i64; m + 1];
    p[0] = -1; p[m] = 1;
    for d in 1..m {
        if m % d == 0 {
            let (q, r) = divmod(&p, &cyclotomic(d));
            assert!(r.iter().all(|&c| c == 0));
            p = q;
        }
    }
    p
}

fn is_zero_in_cyclo(h: &[i64], phi: &[i64]) -> bool {
    let (_, r) = divmod(h, phi);
    r.iter().all(|&c| c == 0)
}

fn wd(n: u64, m: u64, a: u64) -> bool {
    (0..m.max(n)).all(|d| (a * ((d + n) * (d + n) - d * d)) % m == 0)
}

fn orth(n: u64, m: u64, a: u64) -> bool {
    (1..n).all(|u| (2 * a * u) % m != 0)
}

fn dn(n: u64) -> u64 { if n % 2 == 1 { n } else { 2 * n } }

fn mass_keeping(n: u64, m: u64, a: u64, phi: &[i64]) -> bool {
    let cost = |r: u64| (a * r * r) % m;
    for x in 0..n {
        for y in 0..n {
            if x == y { continue; }
            let mut h = vec![0i64; m as usize];
            for d in 0..n {
                let rx = (d + n - x) % n;
                let ry = (d + n - y) % n;
                let j = (cost(rx) + m - cost(ry)) % m;
                h[j as usize] += 1;
            }
            if !is_zero_in_cyclo(&h, phi) { return false; }
        }
    }
    true
}

fn readout(m: u64, a: u64, d: u64) -> (u64, u64) {
    let r = a * d * d % m;
    let g = gcd(r, m);
    (r / g, m / g)
}

#[test]
fn cyclotomic_sanity() {
    assert_eq!(cyclotomic(4), vec![1, 0, 1]);
    assert_eq!(cyclotomic(8), vec![1, 0, 0, 0, 1]);
    assert_eq!(cyclotomic(6), vec![1, -1, 1]);
}

#[test]
fn census_forces_least_units_per_turn() {
    let mut rows = Vec::new();
    for n in 1..=8u64 {
        let mut least: Option<u64> = None;
        let mut count = 0;
        for m in 1..=24u64 {
            let phi = cyclotomic(m as usize);
            for a in 0..m {
                if !wd(n, m, a) { continue; }
                let mk = mass_keeping(n, m, a, &phi);
                // exact mass keeping == the arithmetic Orth test
                assert_eq!(mk, orth(n, m, a), "n={} m={} a={}", n, m, a);
                if mk {
                    count += 1;
                    // forced reduced denominator
                    assert_eq!(m / gcd(a, m), dn(n), "n={} m={} a={}", n, m, a);
                    assert_eq!(m % dn(n), 0);
                    if least.is_none() { least = Some(m); }
                }
            }
        }
        assert_eq!(least, Some(dn(n)));
        rows.push((n, least.unwrap(), count));
    }
    println!("(N, least units per turn, mass-keeping (M<=24, A) pairs) = {:?}", rows);
    assert_eq!(rows.iter().map(|r| r.1).collect::<Vec<_>>(), vec![1, 4, 3, 8, 5, 12, 7, 16]);
}

#[test]
fn n4_with_4_units_fails_but_8_works() {
    let phi4 = cyclotomic(4);
    for a in 0..4 { assert!(!(wd(4, 4, a) && mass_keeping(4, 4, a, &phi4))); }
    assert!(wd(4, 8, 1) && mass_keeping(4, 8, 1, &cyclotomic(8)));
}

#[test]
fn relabelling_keeps_every_readout() {
    for n in 1..=8u64 {
        let d0 = dn(n);
        for k in 1..=3u64 {
            let (m, a) = (k * d0, k);
            assert!(wd(n, m, a) && orth(n, m, a));
            if m <= 24 { assert!(mass_keeping(n, m, a, &cyclotomic(m as usize))); }
            for d in 0..n { assert_eq!(readout(m, a, d), readout(d0, 1, d)); }
        }
    }
    // concrete: N = 3, step 2: 4/3 of a turn -> (1, 3) whether M = 3 or M = 9
    assert_eq!(readout(3, 1, 2), (1, 3));
    assert_eq!(readout(9, 3, 2), (1, 3));
}

#[test]
fn denominator_does_not_fix_the_coefficient_phase() {
    for a in [1u64, 2] {
        assert!(wd(5, 5, a) && orth(5, 5, a));
        assert!(mass_keeping(5, 5, a, &cyclotomic(5)));
        assert_eq!(5 / gcd(a, 5), 5);
    }
    assert_eq!(readout(5, 1, 1), (1, 5));
    assert_eq!(readout(5, 2, 1), (2, 5));
    assert_ne!(readout(5, 1, 1), readout(5, 2, 1));
    // With A = 2, the actual one-displacement phases are 0, 2/5 and 3/5.
    // Their generated phase group has order five; the least positive phase
    // appearing in this single-step kernel is 2/5, not 1/5.
    assert_eq!((0..5).map(|d| 2 * d * d % 5).collect::<Vec<_>>(), vec![0, 2, 3, 3, 2]);
}
