//! Exact arithmetic in `Z[z]`, `z` of exact order `N`, characteristic zero.
//!
//! An element is a count vector `v[j]`, the coefficient of `z^j`, read in `Z[x]/(x^N - 1)`.
//! It is zero in `Z[z]` exactly when the cyclotomic polynomial `Phi_N` (the minimal polynomial
//! of `z`) divides it. For `N = p` prime, `Phi_p = 1 + x + ... + x^(p-1)`, so a count vector of
//! length `p` is zero exactly when it is constant. In a finite field this converse fails
//! (`F_11`, `z = 3` of order 5: `2 z^3 + 3 z^4 = 0` with counts `(0, 0, 0, 2, 3)`), which is
//! why the censuses are read here and not in a finite field.

/// `a mod n` in `0..n`.
pub fn md(a: i64, n: i64) -> usize {
    (((a % n) + n) % n) as usize
}

/// Greatest common divisor, `gcd(a, 0) = a`.
pub fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

/// Division of `num` by the monic polynomial `den` (coefficients low to high). Returns the
/// quotient and the remainder, the remainder cut to `max(deg den, 1)` coefficients.
pub fn divmod(num: &[i64], den: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let dd = den.len() - 1;
    assert_eq!(den[dd], 1, "divisor must be monic");
    let mut r = num.to_vec();
    if r.len() < den.len() {
        return (vec![0], r);
    }
    let mut q = vec![0i64; r.len() - dd];
    for i in (0..q.len()).rev() {
        let c = r[i + dd];
        q[i] = c;
        if c != 0 {
            for j in 0..=dd {
                r[i + j] -= c * den[j];
            }
        }
    }
    r.truncate(dd.max(1));
    (q, r)
}

/// `Phi_n`, computed exactly as `x^n - 1` divided by `Phi_d` for every proper divisor `d`.
pub fn cyclotomic(n: usize) -> Vec<i64> {
    let mut f = vec![0i64; n + 1];
    f[0] = -1;
    f[n] = 1;
    for d in 1..n {
        if n % d == 0 {
            let (q, r) = divmod(&f, &cyclotomic(d));
            assert!(r.iter().all(|&c| c == 0), "division is not exact");
            f = q;
        }
    }
    f
}

/// Is the count vector `v` zero in `Z[z]`, where `phi` is the cyclotomic polynomial of `z`?
pub fn vanishes(v: &[i64], phi: &[i64]) -> bool {
    divmod(v, phi).1.iter().all(|&c| c == 0)
}

/// Is `u` equal to the integer `k` in `Z[z]`?
pub fn equals_integer(u: &[i64], k: i64, phi: &[i64]) -> bool {
    let mut d = u.to_vec();
    d[0] -= k;
    vanishes(&d, phi)
}

/// Zero in `Z[z]`, `z` of exact prime order `p = v.len()`: the counts are all equal.
pub fn is_zero_prime(v: &[i64]) -> bool {
    v.iter().all(|&c| c == v[0])
}

/// Equality in `Z[z]`, `z` of exact prime order `p = u.len()`.
pub fn eq_prime(u: &[i64], v: &[i64]) -> bool {
    let d: Vec<i64> = u.iter().zip(v).map(|(a, b)| a - b).collect();
    is_zero_prime(&d)
}

/// Product in `Z[x]/(x^N - 1)`: cyclic convolution of count vectors.
pub fn cyclic_mul(u: &[i64], v: &[i64]) -> Vec<i64> {
    let n = u.len();
    let mut w = vec![0i64; n];
    for i in 0..n {
        for j in 0..n {
            w[(i + j) % n] += u[i] * v[j];
        }
    }
    w
}

/// The pairing `z^j -> z^(-j)`.
pub fn conj(u: &[i64]) -> Vec<i64> {
    let n = u.len();
    (0..n).map(|j| u[(n - j) % n]).collect()
}

/// `z^e` as a count vector of length `n`.
pub fn monomial(n: usize, e: usize) -> Vec<i64> {
    let mut v = vec![0i64; n];
    v[e % n] = 1;
    v
}

/// `z^r` times `v`.
pub fn rotate(v: &[i64], r: usize) -> Vec<i64> {
    let n = v.len();
    (0..n).map(|j| v[(j + n - r % n) % n]).collect()
}
