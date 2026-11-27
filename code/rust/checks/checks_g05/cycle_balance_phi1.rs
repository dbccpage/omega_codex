//! Exact check of integer cycle balance (Smith normal form) and of Phi1 (L1 repair
//! distance over the rationals, unit weights). Every figure is FINITE_COMPUTATION.
//!
//! Port of the former `scripts/check_cycle_balance_phi1.py`. Sources of the statements
//! (read-only references, reconstructed from the stated claims; no legacy data file is
//! loaded): PFP 8050c66900899771766f33e8f5fdd200b7dd9120, `pfp/infrastructure/exact_math.py`
//! (`evaluate_genesis_cycle_balance`, `compute_phi1` with its cap of 100000 active sets),
//! `pfp/infrastructure/retraction_benchmark.py` (six integer difference-constraint graphs,
//! rebuilt below as literals) and the K0 chord square problem.
//!
//! Legacy status, recorded and not hidden. At the pinned revision the Phi1 path of
//! `exact_math.py` raises NameError, so `compute_phi1` never ran there. Phi1 is therefore
//! RECONSTRUCTED here from its description, not ported. The repository stores no verified
//! receipt for the chord-square candidate, so no legacy verdict is reproduced.
//!
//! Cycle balance. Data: integer matrices d1 (vertices x edges) and d2 (edges x faces) with
//! d1 d2 = 0 (checked), and an integer 1-chain z with d1 z = 0 (checked). Compute
//! U d2 V = D with U, V unimodular (determinant +-1 and the product identity re-checked)
//! and D diagonal. z lies in the image of d2 over Z iff for every i, (U z)_i is divisible
//! by d_i and (U z)_i = 0 where d_i = 0. BALANCED returns c = V y with d2 c = z, replayed.
//! OBSTRUCTED returns a witness (u, M): a row u of U and a modulus M (M = 0 for a free
//! row, M = d_i > 1 for a torsion row) such that u d2 = 0 (mod M) and u . z != 0 (mod M),
//! re-checked from d2 and z alone. A free row is preferred when one exists; otherwise the
//! first torsion row. The torsion case is checked here only; it is not claimed as a Lean
//! statement.
//!
//! Phi1. TASK: the least L1 distance from w to the image of d0. COMPARISON CLASS:
//! rational potentials a (all of Q^n), unit weights. COST MEASURE: sum_e |w_e - (d0 a)_e|.
//! Method: enumerate sets of rank(d0) independent rows forced to zero residual, solve
//! exactly, keep the least cost; 0 if w is in the image. A hard cap on the number of
//! active sets (default 100000) refuses larger instances. The value is then certified by
//! an independent zero-gap dual: y with |y_e| <= 1, d0^T y = 0 and y . w equal to the
//! cost. A value with no matching dual is reported UNCERTIFIED, never as the optimum.
//! Known limit: the dual search sets y_e = sign(residual) off the active set, so at a
//! degenerate optimum it can miss an existing dual and report UNCERTIFIED for an optimal
//! value (fixture phi1_degenerate_uncertified).
//!
//! Differences from the Python script, stated plainly:
//! - Entries are `BigInt` / `BigRational` by type, so the four Python controls that
//!   injected a float (`refusal:dual_float_value`, `refusal:float_in_z`,
//!   `refusal:float_in_d1`, `refusal:float_in_phi1`) have no counterpart and are dropped.
//! - The RP^2 control no longer compares against the education Python Smith normal form.
//!   It compares the product of the invariant factors with the gcd of all maximal minors
//!   (the top determinantal divisor), computed independently by fraction-free elimination.
//! - The 40 pseudo-random matrices come from a fixed linear congruential generator, not
//!   from Python's Mersenne Twister, so they are different matrices.
//!
//! Not checked: anything beyond these finite matrices; no claim about real potentials.
//!
//! Usage: `check_cycle_balance_phi1 [--json]`. Exit status 0 exactly when every valid
//! control is accepted and every adversarial control is refused.

use crate::jsonw::{self, frac_str, py_int_list, py_str_list, J};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::fmt;

pub type Z = BigInt;
pub type Q = BigRational;
pub type IMat = Vec<Vec<Z>>;
pub type QMat = Vec<Vec<Q>>;

pub const PHI1_CAP: u64 = 100000;

/// An input or a certificate was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal(pub String);

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

pub fn refuse<T>(msg: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal(msg.into()))
}

// ---------------------------------------------------------------- constructors
pub fn z(x: i64) -> Z {
    Z::from(x)
}
pub fn q(x: i64) -> Q {
    Q::from_integer(Z::from(x))
}
/// The rational p/d (d != 0).
pub fn qf(p: i64, d: i64) -> Q {
    Q::new(Z::from(p), Z::from(d))
}
pub fn ivec(v: &[i64]) -> Vec<Z> {
    v.iter().map(|&x| Z::from(x)).collect()
}
pub fn imat<R: AsRef<[i64]>>(rows: &[R]) -> IMat {
    rows.iter().map(|r| ivec(r.as_ref())).collect()
}
pub fn qvec(v: &[i64]) -> Vec<Q> {
    v.iter().map(|&x| q(x)).collect()
}
pub fn qmat<R: AsRef<[i64]>>(rows: &[R]) -> QMat {
    rows.iter().map(|r| qvec(r.as_ref())).collect()
}
pub fn to_q(a: &IMat) -> QMat {
    a.iter().map(|r| r.iter().map(|x| Q::from_integer(x.clone())).collect()).collect()
}
pub fn to_qv(a: &[Z]) -> Vec<Q> {
    a.iter().map(|x| Q::from_integer(x.clone())).collect()
}
pub fn identity(n: usize) -> IMat {
    (0..n).map(|i| (0..n).map(|j| if i == j { Z::one() } else { Z::zero() }).collect()).collect()
}

// ---------------------------------------------------------------- basic matrices
/// Nonempty, rectangular, at least one column.
pub fn check_int_matrix(m: &IMat, name: &str) -> Result<(), Refusal> {
    if m.is_empty() {
        return refuse(format!("{name}: not a nonempty matrix"));
    }
    let width = m[0].len();
    if width < 1 || m.iter().any(|r| r.len() != width) {
        return refuse(format!("{name}: ragged or empty rows"));
    }
    Ok(())
}

pub fn check_int_vec(v: &[Z], name: &str, n: usize) -> Result<(), Refusal> {
    if v.len() != n {
        return refuse(format!("{name}: wrong length"));
    }
    Ok(())
}

pub trait Ring: Clone + Zero + std::ops::Mul<Output = Self> {}
impl<T: Clone + Zero + std::ops::Mul<Output = T>> Ring for T {}

pub fn dot<T: Ring>(a: &[T], b: &[T]) -> T {
    a.iter().zip(b).fold(T::zero(), |s, (x, y)| s + x.clone() * y.clone())
}

pub fn mat_mul<T: Ring>(a: &[Vec<T>], b: &[Vec<T>]) -> Vec<Vec<T>> {
    let cols = if b.is_empty() { 0 } else { b[0].len() };
    a.iter()
        .map(|row| {
            (0..cols)
                .map(|j| (0..b.len()).fold(T::zero(), |s, k| s + row[k].clone() * b[k][j].clone()))
                .collect()
        })
        .collect()
}

pub fn mat_vec<T: Ring>(a: &[Vec<T>], x: &[T]) -> Vec<T> {
    a.iter().map(|row| dot(row, x)).collect()
}

pub fn vec_mat<T: Ring>(u: &[T], a: &[Vec<T>]) -> Vec<T> {
    let cols = if a.is_empty() { 0 } else { a[0].len() };
    (0..cols).map(|j| (0..a.len()).fold(T::zero(), |s, i| s + u[i].clone() * a[i][j].clone())).collect()
}

/// Determinant of a square integer matrix by fraction-free (Bareiss) elimination.
pub fn det_exact(m: &IMat) -> Z {
    let n = m.len();
    let mut a: IMat = m.clone();
    let mut sign = Z::one();
    let mut prev = Z::one();
    for c in 0..n {
        let p = match (c..n).find(|&r| !a[r][c].is_zero()) {
            Some(p) => p,
            None => return Z::zero(),
        };
        if p != c {
            a.swap(c, p);
            sign = -sign;
        }
        for r in c + 1..n {
            for k in c + 1..n {
                let v = &a[r][k] * &a[c][c] - &a[r][c] * &a[c][k];
                a[r][k] = v / &prev; // exact by Bareiss
            }
            a[r][c] = Z::zero();
        }
        prev = a[c][c].clone();
    }
    if n == 0 {
        Z::one()
    } else {
        sign * &a[n - 1][n - 1]
    }
}

// ---------------------------------------------------------------- Smith normal form
/// Return (U, D, V) with U A V = D, U and V unimodular, D diagonal with
/// d_0 | d_1 | ... and d_i >= 0. `a` must be nonempty and rectangular.
pub fn snf(a: &IMat) -> (IMat, IMat, IMat) {
    let (m, n) = (a.len(), a[0].len());
    let mut d: IMat = a.clone();
    let mut u = identity(m);
    let mut v = identity(n);

    // row dst -= q * row src
    fn radd(d: &mut IMat, u: &mut IMat, dst: usize, src: usize, q: &Z) {
        for mat in [d, u] {
            let s = mat[src].clone();
            for (x, y) in mat[dst].iter_mut().zip(&s) {
                *x -= q * y;
            }
        }
    }
    // col dst -= q * col src
    fn cadd(d: &mut IMat, v: &mut IMat, dst: usize, src: usize, q: &Z) {
        for mat in [d, v] {
            for row in mat.iter_mut() {
                let s = row[src].clone();
                row[dst] -= q * s;
            }
        }
    }

    for t in 0..m.min(n) {
        loop {
            let mut best: Option<(Z, usize, usize)> = None;
            for i in t..m {
                for j in t..n {
                    if !d[i][j].is_zero() {
                        let cand = (d[i][j].abs(), i, j);
                        if best.as_ref().map_or(true, |b| cand < *b) {
                            best = Some(cand);
                        }
                    }
                }
            }
            let (_, i, j) = match best {
                Some(b) => b,
                None => break,
            };
            d.swap(t, i);
            u.swap(t, i);
            for row in d.iter_mut() {
                row.swap(t, j);
            }
            for row in v.iter_mut() {
                row.swap(t, j);
            }
            let p = d[t][t].clone();
            for i in t + 1..m {
                if !d[i][t].is_zero() {
                    let f = d[i][t].div_floor(&p);
                    radd(&mut d, &mut u, i, t, &f);
                }
            }
            for j in t + 1..n {
                if !d[t][j].is_zero() {
                    let f = d[t][j].div_floor(&p);
                    cadd(&mut d, &mut v, j, t, &f);
                }
            }
            if (t + 1..m).any(|i| !d[i][t].is_zero()) || (t + 1..n).any(|j| !d[t][j].is_zero()) {
                continue;
            }
            let mut bad = None;
            'outer: for i in t + 1..m {
                for j in t + 1..n {
                    if !d[i][j].mod_floor(&p).is_zero() {
                        bad = Some(i);
                        break 'outer;
                    }
                }
            }
            match bad {
                None => break,
                Some(b) => radd(&mut d, &mut u, t, b, &-Z::one()), // row t += row bad, reduce again
            }
        }
        if d[t][t].is_negative() {
            for x in d[t].iter_mut() {
                *x = -x.clone();
            }
            for x in u[t].iter_mut() {
                *x = -x.clone();
            }
        }
    }
    (u, d, v)
}

fn is_unit(x: &Z) -> bool {
    x.abs().is_one()
}

/// The nonzero diagonal entries of D, in order.
pub fn invariant_factors(d: &IMat) -> Vec<Z> {
    let k = d.len().min(d[0].len());
    (0..k).map(|i| d[i][i].clone()).filter(|x| !x.is_zero()).collect()
}

/// Checks unimodularity of U and V by determinant, the product identity U A V = D,
/// diagonality, non-negativity and the divisibility chain (zeros last).
pub fn verify_snf(a: &IMat, u: &IMat, d: &IMat, v: &IMat) -> Result<(), Refusal> {
    let (m, n) = (a.len(), a[0].len());
    let square = |x: &IMat, k: usize| x.len() == k && x.iter().all(|r| r.len() == k);
    if !square(u, m) || !square(v, n) || d.len() != m || d.iter().any(|r| r.len() != n) {
        return refuse("U, D or V has the wrong shape");
    }
    if !is_unit(&det_exact(u)) || !is_unit(&det_exact(v)) {
        return refuse("U or V is not unimodular");
    }
    if mat_mul(&mat_mul(u, a), v) != *d {
        return refuse("U d2 V != D");
    }
    for i in 0..m {
        for j in 0..n {
            if i != j && !d[i][j].is_zero() {
                return refuse("D is not diagonal");
            }
        }
    }
    let ds: Vec<Z> = (0..m.min(n)).map(|i| d[i][i].clone()).collect();
    if ds.iter().any(|x| x.is_negative()) {
        return refuse("D has a negative entry");
    }
    let nz: Vec<Z> = ds.iter().filter(|x| !x.is_zero()).cloned().collect();
    let mut padded = nz.clone();
    padded.resize(ds.len(), Z::zero());
    if nz.windows(2).any(|w| !w[1].mod_floor(&w[0]).is_zero()) || ds != padded {
        return refuse("D breaks the divisibility chain");
    }
    Ok(())
}

/// gcd of all r x r minors of `a`, r = rank over Q (0 for the zero matrix).
/// Independent of `snf`: minors by fraction-free elimination.
pub fn top_determinantal_divisor(a: &IMat) -> Z {
    let r = rank_exact(&to_q(a));
    if r == 0 {
        return Z::zero();
    }
    let (m, n) = (a.len(), a[0].len());
    let mut g = Z::zero();
    for rows in combinations(m, r) {
        for cols in combinations(n, r) {
            let sub: IMat = rows.iter().map(|&i| cols.iter().map(|&j| a[i][j].clone()).collect()).collect();
            g = g.gcd(&det_exact(&sub));
        }
    }
    g
}

/// Cross-check of `snf` against the top determinantal divisor: the product of the
/// invariant factors must equal the gcd of the maximal minors. Returns the factors.
/// (The Python script compared against the education Smith normal form instead.)
pub fn minor_cross_check(d2: &IMat) -> Result<Vec<Z>, Refusal> {
    let (_, d, _) = snf(d2);
    let mine = invariant_factors(&d);
    let prod = mine.iter().fold(Z::one(), |p, x| p * x);
    let top = top_determinantal_divisor(d2);
    if (mine.is_empty() && !top.is_zero()) || (!mine.is_empty() && prod != top) {
        return refuse("gcd of maximal minors disagrees with the invariant factors");
    }
    Ok(mine)
}

// ---------------------------------------------------------------- cycle balance
pub fn check_complex(d1: &IMat, d2: &IMat, zc: &[Z]) -> Result<(), Refusal> {
    check_int_matrix(d1, "d1")?;
    check_int_matrix(d2, "d2")?;
    if d1[0].len() != d2.len() {
        return refuse("d1 columns != d2 rows");
    }
    if mat_mul(d1, d2).iter().any(|r| r.iter().any(|x| !x.is_zero())) {
        return refuse("d1 d2 != 0");
    }
    check_int_vec(zc, "z", d2.len())?;
    if mat_vec(d1, zc).iter().any(|x| !x.is_zero()) {
        return refuse("z is not a cycle (d1 z != 0)");
    }
    Ok(())
}

pub fn verify_preimage(d2: &IMat, zc: &[Z], c: &[Z]) -> Result<(), Refusal> {
    check_int_vec(c, "c", d2[0].len())?;
    if mat_vec(d2, c) != zc {
        return refuse("forged preimage: d2 c != z");
    }
    Ok(())
}

/// u d2 == 0 and u . z != 0 modulo `modulus` (modulus 0 means exactly).
pub fn verify_cocycle_witness(d2: &IMat, zc: &[Z], u: &[Z], modulus: &Z) -> Result<(), Refusal> {
    check_int_vec(u, "u", d2.len())?;
    if modulus.is_negative() {
        return refuse("bad modulus");
    }
    let (r, p) = (vec_mat(u, d2), dot(u, zc));
    let (ok_ann, ok_val) = if modulus.is_zero() {
        (r.iter().all(|x| x.is_zero()), !p.is_zero())
    } else {
        (r.iter().all(|x| x.mod_floor(modulus).is_zero()), !p.mod_floor(modulus).is_zero())
    };
    if !ok_ann {
        return refuse("forged cocycle row: u d2 does not vanish");
    }
    if !ok_val {
        return refuse("witness row does not separate z: u . z vanishes");
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Balance {
    /// `kind` is "free" (modulus 0) or "torsion" (modulus d_i > 1).
    Obstructed { kind: &'static str, row: Vec<Z>, modulus: Z },
    Balanced { preimage: Vec<Z>, invariant_factors: Vec<Z> },
}

impl Balance {
    pub fn verdict(&self) -> &'static str {
        match self {
            Balance::Obstructed { .. } => "OBSTRUCTED",
            Balance::Balanced { .. } => "BALANCED",
        }
    }
    pub fn kind(&self) -> Option<&'static str> {
        match self {
            Balance::Obstructed { kind, .. } => Some(kind),
            _ => None,
        }
    }
    pub fn modulus(&self) -> Option<&Z> {
        match self {
            Balance::Obstructed { modulus, .. } => Some(modulus),
            _ => None,
        }
    }
    pub fn row(&self) -> Option<&Vec<Z>> {
        match self {
            Balance::Obstructed { row, .. } => Some(row),
            _ => None,
        }
    }
    pub fn preimage(&self) -> Option<&Vec<Z>> {
        match self {
            Balance::Balanced { preimage, .. } => Some(preimage),
            _ => None,
        }
    }
}

pub fn cycle_balance(d1: &IMat, d2: &IMat, zc: &[Z]) -> Result<Balance, Refusal> {
    check_complex(d1, d2, zc)?;
    let (u, d, v) = snf(d2);
    verify_snf(d2, &u, &d, &v)?;
    let (m, n) = (d2.len(), d2[0].len());
    let uz = mat_vec(&u, zc);
    let mut y = vec![Z::zero(); n];
    let mut tors: Option<(Vec<Z>, Z)> = None;
    for i in 0..m {
        let di = if i < m.min(n) { d[i][i].clone() } else { Z::zero() };
        if di.is_zero() {
            if !uz[i].is_zero() {
                verify_cocycle_witness(d2, zc, &u[i], &Z::zero())?;
                return Ok(Balance::Obstructed { kind: "free", row: u[i].clone(), modulus: Z::zero() });
            }
        } else if !uz[i].mod_floor(&di).is_zero() {
            if tors.is_none() {
                tors = Some((u[i].clone(), di));
            }
        } else {
            y[i] = &uz[i] / &di;
        }
    }
    if let Some((row, modulus)) = tors {
        verify_cocycle_witness(d2, zc, &row, &modulus)?;
        return Ok(Balance::Obstructed { kind: "torsion", row, modulus });
    }
    let c = mat_vec(&v, &y);
    verify_preimage(d2, zc, &c)?;
    Ok(Balance::Balanced { preimage: c, invariant_factors: invariant_factors(&d) })
}

// ---------------------------------------------------------------- exact linear solve
/// Solve A x = b over Q (free variables 0); None when inconsistent.
pub fn solve_exact(a: &QMat, b: &[Q]) -> Option<Vec<Q>> {
    let (m, n) = (a.len(), if a.is_empty() { 0 } else { a[0].len() });
    let mut mm: QMat = (0..m)
        .map(|i| {
            let mut r = a[i].clone();
            r.push(b[i].clone());
            r
        })
        .collect();
    let mut piv = Vec::new();
    let mut r = 0;
    for c in 0..n {
        let p = match (r..m).find(|&i| !mm[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        mm.swap(r, p);
        let lead = mm[r][c].clone();
        for x in mm[r].iter_mut() {
            *x = &*x / &lead;
        }
        let pivot_row = mm[r].clone();
        for i in 0..m {
            if i != r && !mm[i][c].is_zero() {
                let f = mm[i][c].clone();
                for (x, y) in mm[i].iter_mut().zip(&pivot_row) {
                    *x = &*x - &f * y;
                }
            }
        }
        piv.push(c);
        r += 1;
    }
    if (r..m).any(|i| !mm[i][n].is_zero()) {
        return None;
    }
    let mut x = vec![Q::zero(); n];
    for (i, &c) in piv.iter().enumerate() {
        x[c] = mm[i][n].clone();
    }
    Some(x)
}

/// Rank over Q by elimination.
pub fn rank_exact(a: &QMat) -> usize {
    let (m, n) = (a.len(), if a.is_empty() { 0 } else { a[0].len() });
    let mut mm: QMat = a.clone();
    let mut r = 0;
    for c in 0..n {
        let p = match (r..m).find(|&i| !mm[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        mm.swap(r, p);
        let pivot_row = mm[r].clone();
        for i in r + 1..m {
            if !mm[i][c].is_zero() {
                let f = &mm[i][c] / &pivot_row[c];
                for (x, y) in mm[i].iter_mut().zip(&pivot_row) {
                    *x = &*x - &f * y;
                }
            }
        }
        r += 1;
    }
    r
}

/// All k-subsets of 0..n in lexicographic order (as Python's `itertools.combinations`).
pub fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    if k > n {
        return out;
    }
    let mut idx: Vec<usize> = (0..k).collect();
    loop {
        out.push(idx.clone());
        let mut i = k;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            if idx[i] != i + n - k {
                break;
            }
        }
        idx[i] += 1;
        for j in i + 1..k {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

/// The binomial coefficient C(n, k), exactly.
pub fn comb(n: usize, k: usize) -> Z {
    if k > n {
        return Z::zero();
    }
    let k = k.min(n - k);
    let mut c = Z::one();
    for i in 0..k {
        c = c * Z::from(n - i) / Z::from(i + 1);
    }
    c
}

// ---------------------------------------------------------------- Phi1
fn check_frac_matrix(d0: &QMat, w: &[Q]) -> Result<(), Refusal> {
    if d0.is_empty() {
        return refuse("d0: not a nonempty matrix");
    }
    if d0[0].is_empty() || d0.iter().any(|r| r.len() != d0[0].len()) {
        return refuse("d0: ragged rows");
    }
    if w.len() != d0.len() {
        return refuse("w: wrong length");
    }
    Ok(())
}

pub fn l1_cost(d0: &QMat, w: &[Q], a: &[Q]) -> Q {
    (0..d0.len()).fold(Q::zero(), |s, e| s + (&w[e] - dot(&d0[e], a)).abs())
}

/// Dual feasibility and value check: |y_e| <= 1, d0^T y = 0, y . w == value.
/// This is a lower-bound certificate; the zero-gap statement belongs to `phi1`.
pub fn verify_dual(d0: &QMat, w: &[Q], y: &[Q], value: &Q) -> Result<(), Refusal> {
    check_frac_matrix(d0, w)?;
    if y.len() != d0.len() {
        return refuse("dual: wrong length");
    }
    if y.iter().any(|v| v.abs() > Q::one()) {
        return refuse("forged dual: outside the box |y_e| <= 1");
    }
    if vec_mat(y, d0).iter().any(|x| !x.is_zero()) {
        return refuse("forged dual: d0^T y != 0");
    }
    if dot(y, w) != *value {
        return refuse("forged dual: y . w differs from the claimed value");
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phi1 {
    pub value: Q,
    /// "CERTIFIED" (a zero-gap dual was found and verified) or "UNCERTIFIED".
    pub status: &'static str,
    pub a: Vec<Q>,
    pub y: Option<Vec<Q>>,
    pub active_sets: usize,
    pub rank: usize,
}

fn sign_q(x: &Q) -> Q {
    if x.is_positive() {
        Q::one()
    } else if x.is_negative() {
        -Q::one()
    } else {
        Q::zero()
    }
}

pub type DualVerifier<'a> = &'a dyn Fn(&QMat, &[Q], &[Q], &Q) -> Result<(), Refusal>;

pub fn phi1(d0: &QMat, w: &[Q]) -> Result<Phi1, Refusal> {
    phi1_with(d0, w, PHI1_CAP, &verify_dual)
}

pub fn phi1_cap(d0: &QMat, w: &[Q], cap: u64) -> Result<Phi1, Refusal> {
    phi1_with(d0, w, cap, &verify_dual)
}

/// `phi1` with the cap and the dual verifier supplied (the verifier is a parameter so a
/// test can show that a value whose dual is refused is reported UNCERTIFIED).
pub fn phi1_with(d0: &QMat, w: &[Q], cap: u64, verifier: DualVerifier) -> Result<Phi1, Refusal> {
    check_frac_matrix(d0, w)?;
    let (m, n) = (d0.len(), d0[0].len());
    let r = rank_exact(d0);
    let count = comb(m, r);
    if count > Z::from(cap) {
        return refuse(format!("active-set cap exceeded: C({m},{r}) = {count} > {cap}"));
    }
    let a0 = solve_exact(d0, w);
    if r == 0 && a0.is_none() {
        let y0: Vec<Q> = w.iter().map(sign_q).collect();
        let total = w.iter().fold(Q::zero(), |s, x| s + x.abs());
        verifier(d0, w, &y0, &total)?;
        return Ok(Phi1 { value: total, status: "CERTIFIED", a: vec![Q::zero(); n], y: Some(y0), active_sets: 1, rank: 0 });
    }
    if let Some(a0) = a0 {
        return Ok(Phi1 { value: Q::zero(), status: "CERTIFIED", a: a0, y: Some(vec![Q::zero(); m]), active_sets: 0, rank: r });
    }
    let mut best: Option<Q> = None;
    let mut bests: Vec<(Vec<usize>, Vec<Q>)> = Vec::new();
    for s in combinations(m, r) {
        let rows: QMat = s.iter().map(|&e| d0[e].clone()).collect();
        if rank_exact(&rows) < r {
            continue;
        }
        let rhs: Vec<Q> = s.iter().map(|&e| w[e].clone()).collect();
        let a = match solve_exact(&rows, &rhs) {
            Some(a) => a,
            None => continue, // cannot happen: the rows are independent
        };
        let c = l1_cost(d0, w, &a);
        match &best {
            Some(b) if c > *b => {}
            Some(b) if c == *b => bests.push((s, a)),
            _ => {
                best = Some(c);
                bests = vec![(s, a)];
            }
        }
    }
    let value = match best {
        Some(v) => v,
        None => return refuse("no independent active set found"),
    };
    let mut y = None;
    let mut a_opt = bests[0].1.clone();
    for (s, a) in &bests {
        let res: Vec<Q> = (0..m).map(|e| &w[e] - dot(&d0[e], a)).collect();
        let rest: Vec<usize> = (0..m).filter(|e| !s.contains(e)).collect();
        // d0_S^T y_S = - d0_rest^T sgn
        let at: QMat = (0..n).map(|j| s.iter().map(|&e| d0[e][j].clone()).collect()).collect();
        let rhs: Vec<Q> =
            (0..n).map(|j| -rest.iter().fold(Q::zero(), |t, &e| t + sign_q(&res[e]) * &d0[e][j])).collect();
        let ys = if !s.is_empty() {
            solve_exact(&at, &rhs)
        } else if rhs.iter().all(|x| x.is_zero()) {
            Some(Vec::new())
        } else {
            None
        };
        let ys = match ys {
            Some(v) => v,
            None => continue,
        };
        let mut cand = vec![Q::zero(); m];
        for (k, &e) in s.iter().enumerate() {
            cand[e] = ys[k].clone();
        }
        for &e in &rest {
            cand[e] = sign_q(&res[e]);
        }
        if verifier(d0, w, &cand, &value).is_err() {
            continue;
        }
        y = Some(cand);
        a_opt = a.clone();
        break;
    }
    let status = if y.is_some() { "CERTIFIED" } else { "UNCERTIFIED" };
    Ok(Phi1 { value, status, a: a_opt, y, active_sets: bests.len(), rank: r })
}

// ---------------------------------------------------------------- fixtures
/// K0 chord square: V=4, E=5 (e0:0->1, e1:1->2, e2:2->3, e3:3->0, e4:0->2); d1[v][e].
pub fn k0_d1() -> IMat {
    imat(&[[-1, 0, 0, 1, -1], [1, -1, 0, 0, 0], [0, 1, -1, 0, 1], [0, 0, 1, -1, 0]])
}
/// f0 = e0 + e1 - e4.
pub fn k0_d2() -> IMat {
    imat(&[[1], [1], [0], [0], [-1]])
}
/// e2 + e3 + e4.
pub fn k0_z() -> Vec<Z> {
    ivec(&[0, 0, 1, 1, 1])
}
pub fn k0_d2_with_f1() -> IMat {
    imat(&[[1, 0], [1, 0], [0, 1], [0, 1], [-1, 1]])
}

pub const RP2_TRIANGLES: [(usize, usize, usize); 10] =
    [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 0), (4, 0, 1), (0, 2, 5), (2, 4, 5), (4, 1, 5), (1, 3, 5), (3, 0, 5)];

/// The minimal 6-vertex triangulation of RP^2 (6 vertices, 15 edges, 10 triangles),
/// built as in the education module: edges sorted as (min, max); d1[v][e] = +1 at the
/// larger end, -1 at the smaller; d2 from the oriented triangle boundary.
pub fn build_rp2_complex() -> (IMat, IMat, Vec<(usize, usize)>) {
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for &(u, v, w) in &RP2_TRIANGLES {
        for (a, b) in [(u, v), (u, w), (v, w)] {
            let e = (a.min(b), a.max(b));
            if !edges.contains(&e) {
                edges.push(e);
            }
        }
    }
    edges.sort();
    let mut d1 = vec![vec![Z::zero(); edges.len()]; 6];
    for (j, &(u, v)) in edges.iter().enumerate() {
        d1[v][j] += 1;
        d1[u][j] -= 1;
    }
    let mut d2 = vec![vec![Z::zero(); RP2_TRIANGLES.len()]; edges.len()];
    for (j, &(u, v, w)) in RP2_TRIANGLES.iter().enumerate() {
        for (a, b) in [(v, w), (w, u), (u, v)] {
            let e = (a.min(b), a.max(b));
            let row = edges.iter().position(|x| *x == e).expect("edge of a triangle");
            d2[row][j] += if a < b { 1 } else { -1 };
        }
    }
    (d1, d2, edges)
}

/// RP^2 with z = the first triangle of K6 (lexicographic) that is not a face.
pub fn rp2_data() -> (IMat, IMat, Vec<Z>) {
    let (d1, d2, edges) = build_rp2_complex();
    let faces: Vec<[usize; 3]> = RP2_TRIANGLES
        .iter()
        .map(|&(a, b, c)| {
            let mut t = [a, b, c];
            t.sort();
            t
        })
        .collect();
    let t = combinations(6, 3)
        .into_iter()
        .find(|t| !faces.contains(&[t[0], t[1], t[2]]))
        .expect("K6 has 20 triangles, RP^2 uses 10");
    let (a, b, c) = (t[0], t[1], t[2]);
    let mut zc = vec![Z::zero(); edges.len()];
    for (p, qq) in [(a, b), (b, c), (c, a)] {
        let e = edges.iter().position(|x| *x == (p.min(qq), p.max(qq))).expect("edge of K6");
        zc[e] += if p < qq { 1 } else { -1 };
    }
    (d1, d2, zc)
}

pub type GraphEdge = (char, char, i64);

/// Difference-constraint graph as (d0, w): row of edge (u,v,c) has -1 at u, +1 at v; w = c.
pub fn graph_rows(vertices: &str, edges: &[GraphEdge]) -> (QMat, Vec<Q>) {
    let vs: Vec<char> = vertices.chars().collect();
    let ix = |c: char| vs.iter().position(|&v| v == c).expect("edge end is a vertex");
    let mut d0 = vec![vec![Q::zero(); vs.len()]; edges.len()];
    for (e, &(u, v, _)) in edges.iter().enumerate() {
        d0[e][ix(u)] -= Q::one();
        d0[e][ix(v)] += Q::one();
    }
    (d0, edges.iter().map(|&(_, _, c)| q(c)).collect())
}

pub struct Graph {
    pub id: &'static str,
    pub vertices: &'static str,
    pub edges: Vec<GraphEdge>,
    pub consistent: bool,
}

pub fn graphs() -> Vec<Graph> {
    let g = |id, vertices, edges: &[GraphEdge], consistent| Graph { id, vertices, edges: edges.to_vec(), consistent };
    vec![
        g("retract_01_tree_clean", "ABC", &[('A', 'B', 2), ('B', 'C', 3)], true),
        g("retract_02_triangle_clean", "ABC", &[('A', 'B', 2), ('B', 'C', 3), ('A', 'C', 5)], true),
        g("retract_03_triangle_poisoned", "ABC", &[('A', 'B', 2), ('B', 'C', 3), ('A', 'C', 6)], false),
        g("retract_04_diamond_clean", "ABCD", &[('A', 'B', 1), ('B', 'D', 4), ('A', 'C', 2), ('C', 'D', 3)], true),
        g(
            "retract_05_diamond_entangled_poisoned",
            "ABCD",
            &[('A', 'B', 1), ('B', 'D', 4), ('A', 'C', 2), ('C', 'D', 4)],
            false,
        ),
        g(
            "retract_06_k4_rank3_poisoned",
            "ABCD",
            &[('A', 'B', 1), ('B', 'C', 2), ('C', 'A', -3), ('B', 'D', 3), ('D', 'C', -2), ('A', 'D', 4)],
            false,
        ),
    ]
}

// ---------------------------------------------------------------- cases
/// One control: its name, whether it must be accepted or refused, the outcome, a detail line.
#[derive(Clone, Debug)]
pub struct CaseResult {
    pub case: String,
    pub expect: &'static str,
    pub ok: bool,
    pub detail: String,
}

impl CaseResult {
    pub fn to_json(&self) -> J {
        J::obj([
            ("case", J::s(self.case.clone())),
            ("expect", J::s(self.expect)),
            ("ok", J::Bool(self.ok)),
            ("detail", J::s(self.detail.clone())),
        ])
    }
}

/// Fail a valid control with a message unless `cond` holds.
pub fn ensure(cond: bool, what: impl FnOnce() -> String) -> Result<(), String> {
    if cond {
        Ok(())
    } else {
        Err(format!("assertion failed: {}", what()))
    }
}

fn rf<T>(r: Result<T, Refusal>) -> Result<T, String> {
    r.map_err(|e| format!("Refusal: {e}"))
}

/// A fixed linear congruential generator (Knuth MMIX constants) for the SNF control.
pub struct Lcg(pub u64);

impl Lcg {
    pub fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as u32
    }
    /// An integer in lo..=hi (hi - lo small; the modulo bias is irrelevant here).
    pub fn randint(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_u32() as i64) % (hi - lo + 1)
    }
}

type ValidCase = (String, Box<dyn Fn() -> Result<String, String>>);
type RefusalCase = (&'static str, Box<dyn Fn() -> Result<(), Refusal>>);

fn valid_cases() -> Vec<ValidCase> {
    fn k0_free() -> Result<String, String> {
        let r = rf(cycle_balance(&k0_d1(), &k0_d2(), &k0_z()))?;
        ensure(r.verdict() == "OBSTRUCTED" && r.kind() == Some("free"), || format!("{r:?}"))?;
        Ok(format!("OBSTRUCTED free, row {}", py_int_list(r.row().unwrap())))
    }
    fn k0_balanced() -> Result<String, String> {
        let d2 = k0_d2_with_f1();
        let r = rf(cycle_balance(&k0_d1(), &d2, &k0_z()))?;
        let pre = r.preimage().cloned().ok_or_else(|| format!("assertion failed: {r:?}"))?;
        ensure(mat_vec(&d2, &pre) == k0_z(), || format!("{r:?}"))?;
        Ok(format!("BALANCED, preimage {}", py_int_list(&pre)))
    }
    fn k0_boundary() -> Result<String, String> {
        let r = rf(cycle_balance(&k0_d1(), &k0_d2(), &ivec(&[1, 1, 0, 0, -1])))?;
        ensure(r.preimage() == Some(&ivec(&[1])), || format!("{r:?}"))?;
        Ok(format!("BALANCED, preimage {}", py_int_list(r.preimage().unwrap())))
    }
    fn moore() -> Result<String, String> {
        let r = rf(cycle_balance(&imat(&[[0]]), &imat(&[[2]]), &ivec(&[1])))?;
        let r2 = rf(cycle_balance(&imat(&[[0]]), &imat(&[[2]]), &ivec(&[2])))?;
        ensure(r.kind() == Some("torsion") && r.modulus() == Some(&z(2)), || format!("{r:?}"))?;
        ensure(r2.preimage() == Some(&ivec(&[1])), || format!("{r2:?}"))?;
        Ok("z=1 OBSTRUCTED mod 2, 2z BALANCED".into())
    }
    fn rp2() -> Result<String, String> {
        let (d1, d2, zc) = rp2_data();
        let r = rf(cycle_balance(&d1, &d2, &zc))?;
        let z2: Vec<Z> = zc.iter().map(|x| x * 2).collect();
        let r2 = rf(cycle_balance(&d1, &d2, &z2))?;
        ensure(r.kind() == Some("torsion") && r.modulus() == Some(&z(2)), || format!("{r:?}"))?;
        ensure(r2.verdict() == "BALANCED", || format!("{r2:?}"))?;
        let f = rf(minor_cross_check(&d2))?;
        let mut want = ivec(&[1; 9]);
        want.push(z(2));
        ensure(f == want, || py_int_list(&f))?;
        Ok("z OBSTRUCTED mod 2, 2z BALANCED; invariant factors 1x9, 2; product equals the gcd of the maximal minors".into())
    }
    fn snf_random() -> Result<String, String> {
        let mut rnd = Lcg(15);
        for _ in 0..40 {
            let (m, n) = (rnd.randint(1, 4) as usize, rnd.randint(1, 4) as usize);
            let a: IMat = (0..m).map(|_| (0..n).map(|_| z(rnd.randint(-5, 5))).collect()).collect();
            let (u, d, v) = snf(&a);
            rf(verify_snf(&a, &u, &d, &v))?;
            let ds = invariant_factors(&d);
            if ds.iter().any(|x| !x.is_positive()) || ds.windows(2).any(|w| !w[1].mod_floor(&w[0]).is_zero()) {
                return Err("Refusal: SNF divisibility chain broken".into());
            }
        }
        Ok("40 pseudo-random matrices: U A V = D, det +-1, chain d_i | d_(i+1)".into())
    }
    fn mixed() -> Result<String, String> {
        let r = rf(cycle_balance(&imat(&[[0, 0]]), &imat(&[[2], [0]]), &ivec(&[1, 1])))?;
        ensure(r.kind() == Some("free"), || format!("{r:?}"))?;
        Ok("torsion row and free row present: free witness preferred".into())
    }
    fn degenerate() -> Result<String, String> {
        let d0 = qmat(&[[-1, 1]; 4]);
        let w = qvec(&[0, 0, 1, 1]);
        let r = rf(phi1(&d0, &w))?;
        ensure(r.value == q(2) && r.status == "UNCERTIFIED" && r.y.is_none(), || format!("{r:?}"))?;
        rf(verify_dual(&d0, &w, &qvec(&[-1, -1, 1, 1]), &q(2)))?; // a dual exists; the search misses it
        Ok("value 2, UNCERTIFIED (known limit); a dual exists and verifies".into())
    }
    fn rank0() -> Result<String, String> {
        let r = rf(phi1(&qmat(&[[0], [0]]), &qvec(&[1, -2])))?;
        ensure(r.value == q(3) && r.status == "CERTIFIED" && r.y == Some(qvec(&[1, -1])), || format!("{r:?}"))?;
        Ok("rank 0: Phi1 = sum |w| = 3, dual y = sign(w)".into())
    }

    let fixed: [(&str, fn() -> Result<String, String>); 9] = [
        ("fixture:mixed_free_and_torsion_prefers_free", mixed),
        ("fixture:phi1_degenerate_uncertified", degenerate),
        ("fixture:phi1_rank_zero", rank0),
        ("fixture:k0_chord_square_free_obstruction", k0_free),
        ("fixture:k0_chord_square_boundary", k0_boundary),
        ("fixture:k0_attach_f1_balanced", k0_balanced),
        ("fixture:moore_space_torsion", moore),
        ("fixture:rp2_torsion", rp2),
        ("fixture:snf_random_matrices", snf_random),
    ];
    let mut cases: Vec<ValidCase> =
        fixed.into_iter().map(|(n, f)| (n.to_string(), Box::new(f) as Box<dyn Fn() -> Result<String, String>>)).collect();
    for g in graphs() {
        let name = format!("fixture:{}", g.id);
        cases.push((
            name,
            Box::new(move || {
                let (d0, w) = graph_rows(g.vertices, &g.edges);
                let r = rf(phi1(&d0, &w))?;
                ensure(r.status == "CERTIFIED", || format!("{r:?}"))?;
                ensure(r.value.is_zero() == g.consistent, || format!("{r:?}"))?;
                if g.consistent {
                    ensure(l1_cost(&d0, &w, &r.a).is_zero(), || "potential has nonzero cost".into())?;
                    let a: Vec<String> = r.a.iter().map(frac_str).collect();
                    return Ok(format!("CONSISTENT, potential {}", py_str_list(&a)));
                }
                let y = r.y.clone().ok_or("assertion failed: certified without a dual")?;
                rf(verify_dual(&d0, &w, &y, &r.value))?;
                let ys: Vec<String> = y.iter().map(frac_str).collect();
                Ok(format!("INCONSISTENT, Phi1 = {}, dual y = {}", frac_str(&r.value), py_str_list(&ys)))
            }),
        ));
    }
    cases
}

fn refusal_cases() -> Vec<RefusalCase> {
    fn tri() -> (QMat, Vec<Q>) {
        let g = &graphs()[2];
        graph_rows(g.vertices, &g.edges)
    }
    fn k4() -> (QMat, Vec<Q>) {
        let g = &graphs()[5];
        graph_rows(g.vertices, &g.edges)
    }
    fn good() -> Result<(Phi1, Vec<Q>), Refusal> {
        let (d0, w) = tri();
        let g = phi1(&d0, &w)?;
        let y = g.y.clone().ok_or(Refusal("setup: triangle has no dual".into()));
        // A missing dual here is a broken setup, reported as a refusal of the wrong thing;
        // `run_cases` cannot tell, so the tests assert the triangle is CERTIFIED separately.
        Ok((g, y?))
    }
    let v: Vec<RefusalCase> = vec![
        (
            "refusal:d1_d2_nonzero",
            Box::new(|| cycle_balance(&imat(&[[1, 0, 0, 0]]), &imat(&[[1], [0], [0], [0]]), &ivec(&[0, 0, 0, 0])).map(|_| ())),
        ),
        ("refusal:z_not_a_cycle", Box::new(|| cycle_balance(&k0_d1(), &k0_d2(), &ivec(&[1, 0, 0, 0, 0])).map(|_| ()))),
        ("refusal:forged_preimage", Box::new(|| verify_preimage(&k0_d2_with_f1(), &k0_z(), &ivec(&[1, 0])))),
        ("refusal:forged_cocycle_row", Box::new(|| verify_cocycle_witness(&k0_d2(), &k0_z(), &ivec(&[0, 0, 1, 0, 1]), &z(0)))),
        (
            "refusal:cocycle_row_does_not_separate",
            Box::new(|| verify_cocycle_witness(&k0_d2(), &ivec(&[1, 1, 0, 0, -1]), &ivec(&[0, 0, 0, 0, 0]), &z(0))),
        ),
        (
            "refusal:forged_dual_outside_box",
            Box::new(|| {
                let (d0, w) = tri();
                let (g, y) = match good() {
                    Ok(x) => x,
                    Err(_) => return Ok(()),
                };
                let y2: Vec<Q> = y.iter().map(|v| v * q(2)).collect();
                verify_dual(&d0, &w, &y2, &(g.value * q(2)))
            }),
        ),
        (
            "refusal:forged_dual_not_annihilated",
            Box::new(|| {
                let (d0, w) = tri();
                verify_dual(&d0, &w, &qvec(&[1, 0, 0]), &w[0])
            }),
        ),
        (
            "refusal:forged_dual_wrong_value",
            Box::new(|| {
                let (d0, w) = tri();
                let (g, y) = match good() {
                    Ok(x) => x,
                    Err(_) => return Ok(()),
                };
                verify_dual(&d0, &w, &y, &(g.value + q(1)))
            }),
        ),
        (
            "refusal:dual_below_optimum_zero_gap",
            Box::new(|| {
                let (d0, w) = k4();
                let value = match phi1(&d0, &w) {
                    Ok(p) => p.value,
                    Err(_) => return Ok(()),
                };
                verify_dual(&d0, &w, &qvec(&[0; 6]), &value)
            }),
        ),
        (
            "refusal:active_set_cap_exceeded",
            Box::new(|| {
                let (d0, w) = k4();
                phi1_cap(&d0, &w, 19).map(|_| ())
            }),
        ),
        (
            "refusal:active_set_default_cap_exceeded",
            Box::new(|| {
                let mut rows: Vec<Vec<i64>> = (0..25).map(|i| (0..25).map(|j| (i == j) as i64).collect()).collect();
                rows.extend((0..35usize).map(|i| (0..25).map(|j| (j == i % 25 || j == (i + 1) % 25) as i64).collect::<Vec<i64>>()));
                // rank 25 of 60 rows: C(60,25) is far above 100000
                phi1(&qmat(&rows), &qvec(&[1; 60])).map(|_| ())
            }),
        ),
        ("refusal:snf_not_unimodular", Box::new(|| verify_snf(&imat(&[[1]]), &imat(&[[2]]), &imat(&[[2]]), &imat(&[[1]])))),
        ("refusal:snf_wrong_product", Box::new(|| verify_snf(&imat(&[[2]]), &imat(&[[1]]), &imat(&[[4]]), &imat(&[[1]])))),
        (
            "refusal:snf_not_diagonal",
            Box::new(|| {
                let i2 = imat(&[[1, 0], [0, 1]]);
                let a = imat(&[[1, 1], [0, 1]]);
                verify_snf(&a, &i2, &a, &i2)
            }),
        ),
        ("refusal:snf_negative_entry", Box::new(|| verify_snf(&imat(&[[-2]]), &imat(&[[1]]), &imat(&[[-2]]), &imat(&[[1]])))),
        (
            "refusal:snf_broken_chain",
            Box::new(|| {
                let i2 = imat(&[[1, 0], [0, 1]]);
                let a = imat(&[[2, 0], [0, 3]]);
                verify_snf(&a, &i2, &a, &i2)
            }),
        ),
    ];
    v
}

/// Run every control. A valid control must return Ok; an adversarial one must be refused.
pub fn run_cases() -> Vec<CaseResult> {
    let mut out = Vec::new();
    for (name, f) in valid_cases() {
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            Err(e) => (format!("valid control failed: {e}"), false),
        };
        out.push(CaseResult { case: name, expect: "accept", ok, detail });
    }
    for (name, f) in refusal_cases() {
        let (detail, ok) = match f() {
            Ok(()) => ("NOT refused".to_string(), false),
            Err(e) => (format!("refused: {e}"), true),
        };
        out.push(CaseResult { case: name.to_string(), expect: "refuse", ok, detail });
    }
    out
}

/// Shared report printer for the `--json` / text layout the case-based checks use.
/// Returns the exit status: 0 when every case is ok, else 1.
pub fn report_cases(res: &[CaseResult], json: bool) -> i32 {
    let good = res.iter().all(|r| r.ok);
    if json {
        let rep = J::obj([
            ("label", J::s("FINITE_COMPUTATION")),
            ("ok", J::Bool(good)),
            ("cases", J::arr(res.iter().map(|r| r.to_json()))),
        ]);
        println!("{}", jsonw::dumps_indent(&rep, 1));
    } else {
        for r in res {
            println!("{} {}: {}", if r.ok { "ok  " } else { "FAIL" }, r.case, r.detail);
        }
        let na = res.iter().filter(|r| r.expect == "accept").count();
        let nr = res.iter().filter(|r| r.expect == "refuse").count();
        println!(
            "summary: {}/{} cases ok ({} valid accepted, {} adversarial refused) FINITE_COMPUTATION: {}",
            res.iter().filter(|r| r.ok).count(),
            res.len(),
            na,
            nr,
            if good { "PASS" } else { "FAIL" }
        );
    }
    if good {
        0
    } else {
        1
    }
}

/// Parse the only flag these checks take. Err carries the exit status (2, as argparse).
pub fn parse_json_flag(prog: &str, args: &[String]) -> Result<bool, i32> {
    let mut json = false;
    for a in args {
        match a.as_str() {
            "--json" => json = true,
            "-h" | "--help" => {
                println!("usage: {prog} [-h] [--json]");
                return Err(0);
            }
            other => {
                eprintln!("usage: {prog} [-h] [--json]\n{prog}: error: unrecognized arguments: {other}");
                return Err(2);
            }
        }
    }
    Ok(json)
}

pub fn main(args: &[String]) -> i32 {
    match parse_json_flag("check_cycle_balance_phi1", args) {
        Ok(json) => report_cases(&run_cases(), json),
        Err(code) => code,
    }
}
