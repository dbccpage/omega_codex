// quadratic_cycle.rs: integers only. Elements of Z[z], z of exact order p, are
// length-p integer vectors over z^0..z^(p-1), taken modulo the all-ones vector
// (1 + z + ... + z^(p-1) = 0). Rows of circulant operators on Z/p with entries in
// Z[z] are p*p integer arrays: entry (d, j) = coefficient of z^j in K(x, x+d).

fn md(x: i64, p: i64) -> usize { (((x % p) + p) % p) as usize }

fn row(p: usize, a: i64) -> Vec<i64> {
    let mut r = vec![0i64; p * p];
    for d in 0..p { r[d * p + md(a * (d * d) as i64, p as i64)] += 1; }
    r
}

fn conv(p: usize, u: &[i64], v: &[i64]) -> Vec<i64> {
    let mut w = vec![0i64; p * p];
    for d1 in 0..p { for j1 in 0..p {
        let c = u[d1 * p + j1]; if c == 0 { continue; }
        for d2 in 0..p { for j2 in 0..p {
            w[((d1 + d2) % p) * p + (j1 + j2) % p] += c * v[d2 * p + j2];
        }}
    }}
    w
}

fn zero_mod(v: &[i64]) -> bool { v.iter().all(|&c| c == v[0]) }

fn scalar(p: usize, u: &[i64]) -> bool {
    (1..p).all(|d| zero_mod(&u[d * p..d * p + p]))
}

/// least t in 1..=bound with K_a^t a scalar, or None
fn least_period(p: usize, a: i64, bound: usize) -> Option<usize> {
    let r = row(p, a);
    let mut cur = r.clone();
    for t in 1..=bound {
        if scalar(p, &cur) { return Some(t); }
        cur = conv(p, &cur, &r);
    }
    None
}

// Z[z] product (cyclic convolution of length p)
fn zmul(p: usize, u: &[i64], v: &[i64]) -> Vec<i64> {
    let mut w = vec![0i64; p];
    for i in 0..p { for j in 0..p { w[(i + j) % p] += u[i] * v[j]; } }
    w
}
fn zeq(u: &[i64], v: &[i64]) -> bool {
    let d: Vec<i64> = u.iter().zip(v).map(|(x, y)| x - y).collect();
    zero_mod(&d)
}
fn zmono(p: usize, e: usize) -> Vec<i64> { let mut v = vec![0; p]; v[e % p] = 1; v }

/// eigenvalue of K_a on e_k(x) = z^(kx): lam_k = sum_d z^(a d^2 + k d)
fn eig(p: usize, a: i64, k: i64) -> Vec<i64> {
    let mut v = vec![0i64; p];
    for d in 0..p as i64 { v[md(a * d * d + k * d, p as i64)] += 1; }
    v
}

/// e with 4a e + k^2 = 0 mod p, by search
fn eigenphase(p: usize, a: i64, k: i64) -> usize {
    (0..p).find(|&e| md(4 * a * e as i64 + k * k, p as i64) == 0).unwrap()
}

/// order of the relative phase z^(t e_k): least t>0 with p | t e_k
fn mode_order(p: usize, e: usize) -> usize { (1..=p).find(|&t| (t * e) % p == 0).unwrap() }

#[test]
fn period_is_p_for_every_a() {
    for &p in &[3usize, 5, 7, 11, 13] {
        for a in 1..p as i64 {
            assert_eq!(least_period(p, a, 2 * p), Some(p), "p={} a={}", p, a);
        }
    }
    // a multiple of p: K is the all-ones matrix J, J^t = p^(t-1) J, no power is scalar (checked t <= p+1; entries p^(t-1) overflow i64 beyond)
    for &p in &[3usize, 5, 7, 11, 13] {
        for &m in &[1i64, 2] {
            assert_eq!(least_period(p, m * p as i64, p + 1), None, "p={} a={}p", p, m);
        }
    }
    // p = 2, a = 1: z = -1, K = [[1,-1],[-1,1]], K^t = 2^(t-1) K, no power is scalar
    assert_eq!(least_period(2, 1, 20), None);
}

#[test]
fn plane_waves_turn_by_minus_k2_over_4a() {
    for &p in &[3usize, 5, 7, 11, 13] {
        for a in 1..p as i64 {
            let l0 = eig(p, a, 0);
            for k in 0..p as i64 {
                let e = eigenphase(p, a, k);
                assert!(zeq(&eig(p, a, k), &zmul(p, &zmono(p, e), &l0)), "p={} a={} k={}", p, a, k);
                // every nonzero mode returns with exact period p; mode 0 never moves
                assert_eq!(mode_order(p, e), if k == 0 { 1 } else { p });
            }
        }
    }
    // a specific instance: p = 7, a = 1, k = 1: 4 e + 1 = 0 mod 7 gives e = 5
    assert_eq!(eigenphase(7, 1, 1), 5);
}

/// census: lam in Z[z] (coeffs of 1..z^(p-2) in [-2,2]) with lam^p = 1
fn roots_census(p: usize) -> Vec<Vec<i64>> {
    let n = p - 1;
    let total = 5usize.pow(n as u32);
    let mut out = vec![];
    for code in 0..total {
        let mut c = code; let mut lam = vec![0i64; p];
        for i in 0..n { lam[i] = (c % 5) as i64 - 2; c /= 5; }
        let mut pw = zmono(p, 0);
        for _ in 0..p { pw = zmul(p, &pw, &lam); }
        if zeq(&pw, &zmono(p, 0)) { out.push(lam); }
    }
    out
}

#[test]
fn shift_eigenvalues_are_powers_of_z() {
    for &p in &[3usize, 5, 7] {
        let roots = roots_census(p);
        assert_eq!(roots.len(), p, "p={}", p);
        for r in &roots { assert!((0..p).any(|j| zeq(r, &zmono(p, j)))); }
    }
}

/// conjugate in Z[z]: z^j -> z^(-j)
fn zconj(p: usize, u: &[i64]) -> Vec<i64> { (0..p).map(|j| u[(p - j) % p]).collect() }

fn kpow(p: usize, a: i64, t: usize) -> Vec<i64> {
    let r = row(p, a);
    let mut cur = r.clone();
    for _ in 1..t { cur = conv(p, &cur, &r); }
    cur
}

#[test]
fn raw_kernel_returns_up_to_the_gauss_scalar() {
    // K K† = p·I is scaled mass keeping, and K^p is the scalar G(a)^p, not I. The step that
    // keeps mass exactly is U = K / G(a) (G(a) is invertible in Q(z) since G G* = p); then
    // U U† = I and U^p = I. So p is K's projective period and U's period.
    for &p in &[3usize, 5, 7, 11] {
        for a in 1..p as i64 {
            let g = eig(p, a, 0);
            let mut pp = vec![0i64; p]; pp[0] = p as i64;
            assert!(zeq(&zmul(p, &g, &zconj(p, &g)), &pp), "G G* = p, p={} a={}", p, a);
            let kp = kpow(p, a, p);
            assert!(scalar(p, &kp));
            let mut gp = zmono(p, 0);
            for _ in 0..p { gp = zmul(p, &gp, &g); }
            assert!(zeq(&kp[0..p], &gp), "K^p = G^p I, p={} a={}", p, a);
        }
    }
    // p = 3, a = 1: G = 1 + 2z, G^2 = -3, K^3 = (-3 - 6z) I, which is not I
    let g = eig(3, 1, 0);
    assert!(zeq(&g, &[1, 2, 0]));
    assert!(zeq(&zmul(3, &g, &g), &[-3, 0, 0]));
    let k3 = kpow(3, 1, 3);
    assert!(zeq(&k3[0..3], &[-3, -6, 0]) && !zeq(&k3[0..3], &[1, 0, 0]));
}

#[test]
fn linear_term_keeps_mode_minus_2b_in_step() {
    // c(d) = a d^2 + b d: the eigenvalue on e_k is eig(a, k + b). Mode k = -2b has the same
    // eigenvalue as mode 0 (d -> -d), so "every nonzero mode returns only at multiples of p"
    // needs b = 0, or momentum measured from -b.
    for &p in &[3usize, 5, 7, 11] {
        for a in 1..p as i64 { for b in 1..p as i64 {
            let k = md(-2 * b, p as i64) as i64;
            assert!(k != 0);
            assert!(zeq(&eig(p, a, k + b), &eig(p, a, b)), "p={} a={} b={}", p, a, b);
        }}
    }
}
