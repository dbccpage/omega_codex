//! Exact rational linear algebra used by the certificate checks, and the weighted l1
//! projection `phi1` with its dual certificate.
//!
//! `phi1`, `solve_exact`, `rank_exact` and `verify_dual` are a port of the functions of the
//! same names in the former `scripts/check_cycle_balance_phi1.py`, which the checks of this
//! crate imported. They are repeated here so this crate stands on its own.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;
pub type Mat = Vec<Vec<Q>>;

pub const PHI1_CAP: u64 = 100_000;

/// A check outcome that is not a pass.
#[derive(Clone, Debug, PartialEq)]
pub enum Fail {
    /// An input or a certificate was rejected by a guard (the expected outcome of an
    /// adversarial control).
    Refusal(String),
    /// A stated value of a valid control did not come out as stated.
    Check(String),
    /// A broken invariant of the checker itself; never a verdict about the input.
    Internal(String),
}

impl Fail {
    pub fn kind(&self) -> &'static str {
        match self {
            Fail::Refusal(_) => "Refusal",
            Fail::Check(_) => "CheckFailed",
            Fail::Internal(_) => "InternalError",
        }
    }
    pub fn message(&self) -> &str {
        match self {
            Fail::Refusal(m) | Fail::Check(m) | Fail::Internal(m) => m,
        }
    }
    pub fn is_refusal(&self) -> bool {
        matches!(self, Fail::Refusal(_))
    }
}

pub type Res<T> = Result<T, Fail>;

pub fn refuse<T>(msg: impl Into<String>) -> Res<T> {
    Err(Fail::Refusal(msg.into()))
}

/// `req!(cond)` / `req!(cond, "detail {}", x)`: an explicit check of a valid control.
#[macro_export]
macro_rules! req {
    ($cond:expr) => {
        if !($cond) {
            return Err($crate::exact::Fail::Check(format!("check failed: {}", stringify!($cond))));
        }
    };
    ($cond:expr, $($arg:tt)+) => {
        if !($cond) {
            return Err($crate::exact::Fail::Check(format!($($arg)+)));
        }
    };
}

pub fn qi(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn qr(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

pub fn qv(v: &[i64]) -> Vec<Q> {
    v.iter().map(|&x| qi(x)).collect()
}

pub fn qm(m: &[&[i64]]) -> Mat {
    m.iter().map(|r| qv(r)).collect()
}

pub fn zero() -> Q {
    Q::zero()
}

pub fn sign_q(x: &Q) -> Q {
    if x.is_positive() {
        Q::one()
    } else if x.is_negative() {
        -Q::one()
    } else {
        Q::zero()
    }
}

pub fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter().zip(b).fold(Q::zero(), |acc, (x, y)| acc + x * y)
}

/// `n` choose `k`, saturating at `u64::MAX`.
pub fn comb(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 0..k {
        acc = acc * (n - i) as u128 / (i + 1) as u128;
        if acc > u64::MAX as u128 {
            return u64::MAX;
        }
    }
    acc as u64
}

/// Rank over Q by elimination. An empty matrix has rank 0.
pub fn rank_exact(a: &[Vec<Q>]) -> usize {
    if a.is_empty() {
        return 0;
    }
    let (m, n) = (a.len(), a[0].len());
    let mut mat: Mat = a.to_vec();
    let mut r = 0;
    for c in 0..n {
        let Some(p) = (r..m).find(|&i| !mat[i][c].is_zero()) else { continue };
        mat.swap(r, p);
        for i in r + 1..m {
            if !mat[i][c].is_zero() {
                let f = &mat[i][c] / &mat[r][c];
                for j in 0..n {
                    let t = &f * &mat[r][j];
                    mat[i][j] -= t;
                }
            }
        }
        r += 1;
    }
    r
}

/// Solve `A x = b` over Q with free variables 0; `None` when inconsistent. `n` is the number
/// of unknowns (given apart so that a matrix with no rows is well defined).
pub fn solve_exact_n(a: &[Vec<Q>], b: &[Q], n: usize) -> Option<Vec<Q>> {
    let m = a.len();
    let mut mat: Mat = (0..m)
        .map(|i| {
            let mut row = a[i].clone();
            row.push(b[i].clone());
            row
        })
        .collect();
    let mut piv = Vec::new();
    let mut r = 0;
    for c in 0..n {
        let Some(p) = (r..m).find(|&i| !mat[i][c].is_zero()) else { continue };
        mat.swap(r, p);
        let lead = mat[r][c].clone();
        for x in mat[r].iter_mut() {
            *x = &*x / &lead;
        }
        for i in 0..m {
            if i != r && !mat[i][c].is_zero() {
                let f = mat[i][c].clone();
                for j in 0..=n {
                    let t = &f * &mat[r][j];
                    mat[i][j] -= t;
                }
            }
        }
        piv.push(c);
        r += 1;
    }
    if (r..m).any(|i| !mat[i][n].is_zero()) {
        return None;
    }
    let mut x = vec![Q::zero(); n];
    for (i, &c) in piv.iter().enumerate() {
        x[c] = mat[i][n].clone();
    }
    Some(x)
}

pub fn solve_exact(a: &[Vec<Q>], b: &[Q]) -> Option<Vec<Q>> {
    let n = a.first().map_or(0, |r| r.len());
    solve_exact_n(a, b, n)
}

/// Determinant of a square rational matrix by elimination (1 for the 0 x 0 matrix).
pub fn det_exact(m: &[Vec<Q>]) -> Q {
    let n = m.len();
    let mut a: Mat = m.to_vec();
    let mut d = Q::one();
    for c in 0..n {
        let Some(p) = (c..n).find(|&r| !a[r][c].is_zero()) else { return Q::zero() };
        if p != c {
            a.swap(c, p);
            d = -d;
        }
        d *= &a[c][c];
        for r in c + 1..n {
            let f = &a[r][c] / &a[c][c];
            if !f.is_zero() {
                for j in 0..n {
                    let t = &f * &a[c][j];
                    a[r][j] -= t;
                }
            }
        }
    }
    d
}

fn l1_cost(d0: &[Vec<Q>], w: &[Q], a: &[Q]) -> Q {
    (0..d0.len()).fold(Q::zero(), |acc, e| acc + (&w[e] - dot(&d0[e], a)).abs())
}

/// Dual feasibility and value: `|y_e| <= 1`, `d0^T y = 0`, `y . w == value`.
pub fn verify_dual(d0: &[Vec<Q>], w: &[Q], y: &[Q], value: &Q) -> Res<()> {
    if y.len() != d0.len() {
        return refuse("dual: wrong length");
    }
    if y.iter().any(|v| v.abs() > Q::one()) {
        return refuse("forged dual: outside the box |y_e| <= 1");
    }
    let n = d0.first().map_or(0, |r| r.len());
    for j in 0..n {
        let s = (0..d0.len()).fold(Q::zero(), |acc, e| acc + &y[e] * &d0[e][j]);
        if !s.is_zero() {
            return refuse("forged dual: d0^T y != 0");
        }
    }
    if &dot(y, w) != value {
        return refuse("forged dual: y . w differs from the claimed value");
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct Phi1 {
    pub value: Q,
    /// True when a dual with zero gap was found and replayed (`CERTIFIED`).
    pub certified: bool,
    pub a: Vec<Q>,
    pub y: Option<Vec<Q>>,
    pub active_sets: usize,
    pub rank: usize,
}

fn next_combination(idx: &mut [usize], m: usize) -> bool {
    let r = idx.len();
    let mut i = r;
    while i > 0 {
        i -= 1;
        if idx[i] != i + m - r {
            idx[i] += 1;
            for j in i + 1..r {
                idx[j] = idx[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// `min_a sum_e |w_e - (d0 a)_e|` over rational `a`, by enumeration of the active sets of
/// size rank(d0) (a minimiser exists at a point where rank(d0) independent rows have zero
/// residual), with a dual `y` found from an optimal active set and replayed by
/// `verify_dual`. Refuses when the number of active sets C(m, rank) exceeds `cap`.
pub fn phi1(d0: &[Vec<Q>], w: &[Q], cap: u64) -> Res<Phi1> {
    if d0.is_empty() {
        return refuse("d0: not a nonempty matrix");
    }
    if d0.iter().any(|r| r.is_empty() || r.len() != d0[0].len()) {
        return refuse("d0: ragged rows");
    }
    if w.len() != d0.len() {
        return refuse("w: wrong length");
    }
    let (m, n) = (d0.len(), d0[0].len());
    let r = rank_exact(d0);
    let count = comb(m as u64, r as u64);
    if count > cap {
        return refuse(format!("active-set cap exceeded: C({m},{r}) = {count} > {cap}"));
    }
    let a0 = solve_exact(d0, w);
    let total = w.iter().fold(Q::zero(), |acc, x| acc + x.abs());
    if r == 0 && a0.is_none() {
        let y0: Vec<Q> = w.iter().map(sign_q).collect();
        verify_dual(d0, w, &y0, &total)?;
        return Ok(Phi1 { value: total, certified: true, a: vec![Q::zero(); n], y: Some(y0), active_sets: 1, rank: 0 });
    }
    if let Some(a0) = a0 {
        return Ok(Phi1 { value: Q::zero(), certified: true, a: a0, y: Some(vec![Q::zero(); m]), active_sets: 0, rank: r });
    }
    let mut best: Option<Q> = None;
    let mut bests: Vec<(Vec<usize>, Vec<Q>)> = Vec::new();
    let mut idx: Vec<usize> = (0..r).collect();
    loop {
        let rows: Mat = idx.iter().map(|&e| d0[e].clone()).collect();
        if rank_exact(&rows) == r {
            let rhs: Vec<Q> = idx.iter().map(|&e| w[e].clone()).collect();
            if let Some(a) = solve_exact(&rows, &rhs) {
                let c = l1_cost(d0, w, &a);
                match &best {
                    Some(b) if &c > b => {}
                    Some(b) if &c == b => bests.push((idx.clone(), a)),
                    _ => {
                        best = Some(c);
                        bests = vec![(idx.clone(), a)];
                    }
                }
            }
        }
        if !next_combination(&mut idx, m) {
            break;
        }
    }
    let Some(value) = best else {
        return Err(Fail::Internal("phi1: no active set of full rank".into()));
    };
    let mut y = None;
    let mut a_opt = bests[0].1.clone();
    for (set, a) in &bests {
        let res: Vec<Q> = (0..m).map(|e| &w[e] - dot(&d0[e], a)).collect();
        let rest: Vec<usize> = (0..m).filter(|e| !set.contains(e)).collect();
        // d0_S^T y_S = - d0_rest^T sgn
        let at: Mat = (0..n).map(|j| set.iter().map(|&e| d0[e][j].clone()).collect()).collect();
        let rhs: Vec<Q> = (0..n).map(|j| -rest.iter().fold(Q::zero(), |acc, &e| acc + sign_q(&res[e]) * &d0[e][j])).collect();
        let Some(ys) = solve_exact_n(&at, &rhs, set.len()) else { continue };
        let mut cand = vec![Q::zero(); m];
        for (k, &e) in set.iter().enumerate() {
            cand[e] = ys[k].clone();
        }
        for &e in &rest {
            cand[e] = sign_q(&res[e]);
        }
        if verify_dual(d0, w, &cand, &value).is_ok() {
            y = Some(cand);
            a_opt = a.clone();
            break;
        }
    }
    Ok(Phi1 { value, certified: y.is_some(), a: a_opt, y, active_sets: bests.len(), rank: r })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phi1_on_the_filled_triangle_is_two_with_a_replayed_dual() {
        // d0 of the triangle 0->1, 1->2, 0->2 and the cochain (1, 1, 0): value 2.
        let d0 = qm(&[&[-1, 1, 0], &[0, -1, 1], &[-1, 0, 1]]);
        let w = qv(&[1, 1, 0]);
        let r = phi1(&d0, &w, PHI1_CAP).unwrap();
        assert_eq!(r.value, qi(2));
        assert!(r.certified);
        verify_dual(&d0, &w, r.y.as_ref().unwrap(), &qi(2)).unwrap();
        assert!(verify_dual(&d0, &w, &qv(&[1, 1, 1]), &qi(2)).is_err());
    }

    #[test]
    fn rank_solve_det_small() {
        let a = qm(&[&[1, 2], &[2, 4], &[0, 1]]);
        assert_eq!(rank_exact(&a), 2);
        assert_eq!(solve_exact(&a, &qv(&[3, 6, 1])), Some(qv(&[1, 1])));
        assert_eq!(solve_exact(&a, &qv(&[3, 7, 1])), None);
        assert_eq!(det_exact(&qm(&[&[2, 1], &[1, 1]])), qi(1));
        assert_eq!(comb(13, 7), 1716);
    }
}
