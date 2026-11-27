//! The Trotter response matrix `G^{(2)}_{4,M}` on the four-site CAR Fock space, its
//! zero modes, staggered Rayleigh quotient, inertia and characteristic polynomial.
//!
//! Ported from two Python sources:
//! - `code/python/src/wdp/quantum_supplements/trotter_poly.py`: one function returning
//!   `8 * m`, kept as [`evaluate_trotter_m1_dimension`]. `8M = 4 sites x 2M layers` is
//!   the size of `G` by construction, not a computed rank; the tests compare it with
//!   the size of the matrix actually built.
//! - `scripts/trotter_characteristic_polynomials.py` (forwarded by the shim
//!   `code/trotter_characteristic_polynomials.py`): the construction of `G`, exact rank
//!   and nullity, Faddeev-LeVerrier, and the closed forms for `M = 1, 2`.
//!
//! Construction (as in the script). On `C^16` with modes `x = 0..3`: Jordan-Wigner
//! `c_x`, `n_x = c_x^dagger c_x`, sources `a_x = (-1)^x (n_x - 1/2)`, and pair
//! projectors `P_x = 1/2 (n_x + n_y - 2 n_x n_y + c_x^dagger c_y + c_y^dagger c_x)`,
//! `y = x + 1 mod 4`. With `s = r/M`, layers `T_0 = (I + s P_0)(I + s P_2)` and
//! `T_1 = (I + s P_1)(I + s P_3)` alternate `2M` times, `X(J) = (1 + s)^{-M} Tr(T_{2M-1}
//! ... T_0)` with source `J_{j,x} a_x / (2M)` inserted after layer `j`, and
//! `G = (2M)^2 (d^2 X / X_0 - dX dX^T / X_0^2)` at `J = 0`. Traces are evaluated by
//! cyclic rearrangement of the same products, so the script's
//! `O((8M)^2)` full products per call are not repeated.
//!
//! Changes from the script:
//! - The script returned a hard-coded eigenvalue table for `r = 1/10, M = 1..4`, and
//!   for any other `r` listed the Rayleigh quotient as an eigenvalue. Its
//!   `negative_count` was read from that table, defaulting to the literal `1`. Here no
//!   table is returned; [`TrotterResponse::inertia`] counts positive, negative and zero
//!   eigenvalues of the symmetric `G` by exact congruence. The table is kept only as
//!   test data, checked against `nullity(G - lambda I)`.
//! - `closed_form_lambda_stag_m3` returned a recorded value for `r = 1/10` only and
//!   raised otherwise. It is dropped; the tests compare that value with the computed
//!   Rayleigh quotient at `M = 3`.
//! - `M` is capped at [`MAX_TROTTER_M`].

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::core::{qi, refuse, Outcome, RefusalCode, Q};

/// A dense rational matrix.
pub type QMatrix = Vec<Vec<Q>>;

/// Largest `M` accepted by [`compute_exact_response_matrix`].
pub const MAX_TROTTER_M: usize = 8;

/// Fock-space dimension `2^4`.
pub const FOCK_DIM: usize = 16;

pub fn mat_zeros(r: usize, c: usize) -> QMatrix {
    vec![vec![Q::zero(); c]; r]
}

pub fn mat_eye(n: usize) -> QMatrix {
    let mut m = mat_zeros(n, n);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    m
}

/// Product of conformable matrices, skipping zero entries.
pub fn mat_mul(a: &[Vec<Q>], b: &[Vec<Q>]) -> QMatrix {
    let cols = b.first().map_or(0, Vec::len);
    let mut out = mat_zeros(a.len(), cols);
    for (i, row) in a.iter().enumerate() {
        for (k, aik) in row.iter().enumerate() {
            if aik.is_zero() {
                continue;
            }
            for (j, bkj) in b[k].iter().enumerate() {
                if !bkj.is_zero() {
                    out[i][j] += aik * bkj;
                }
            }
        }
    }
    out
}

fn mat_add_scaled(a: &[Vec<Q>], s: &Q, b: &[Vec<Q>]) -> QMatrix {
    a.iter()
        .zip(b)
        .map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x + s * y).collect())
        .collect()
}

pub fn mat_trace(a: &[Vec<Q>]) -> Q {
    (0..a.len()).map(|i| a[i][i].clone()).sum()
}

/// Rank over `Q` by Gaussian elimination.
pub fn matrix_rank(a: &[Vec<Q>]) -> usize {
    let mut m = a.to_vec();
    let rows = m.len();
    let cols = m.first().map_or(0, Vec::len);
    let mut rank = 0;
    for c in 0..cols {
        let Some(p) = (rank..rows).find(|&r| !m[r][c].is_zero()) else {
            continue;
        };
        m.swap(rank, p);
        let pivot_row = m[rank].clone();
        for row in m.iter_mut().skip(rank + 1) {
            if !row[c].is_zero() {
                let f = &row[c] / &pivot_row[c];
                for j in c..cols {
                    let sub = &f * &pivot_row[j];
                    row[j] -= sub;
                }
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}

/// `cols - rank`.
pub fn matrix_nullity(a: &[Vec<Q>]) -> usize {
    a.first().map_or(0, Vec::len) - matrix_rank(a)
}

/// `nullity(A - lambda I)`: the geometric multiplicity of `lambda`.
pub fn matrix_nullity_shift(a: &[Vec<Q>], lambda: &Q) -> usize {
    let mut m = a.to_vec();
    for (i, row) in m.iter_mut().enumerate() {
        row[i] -= lambda;
    }
    matrix_nullity(&m)
}

/// `(positive, negative, zero)` eigenvalue counts of a symmetric rational matrix, by
/// Sylvester's law of inertia applied to an exact congruence diagonalisation.
/// `None` if the matrix is not square and symmetric.
pub fn symmetric_inertia(a: &[Vec<Q>]) -> Option<(usize, usize, usize)> {
    let n = a.len();
    if a.iter().any(|r| r.len() != n) || (0..n).any(|i| (0..i).any(|j| a[i][j] != a[j][i])) {
        return None;
    }
    let mut m = a.to_vec();
    let (mut pos, mut neg) = (0, 0);
    for k in 0..n {
        if m[k][k].is_zero() {
            if let Some(p) = (k + 1..n).find(|&p| !m[p][p].is_zero()) {
                m.swap(k, p);
                for row in m.iter_mut() {
                    row.swap(k, p);
                }
            } else if let Some(p) = (k + 1..n).find(|&p| !m[k][p].is_zero()) {
                // Replace e_k by e_k + e_p: new m[k][k] = 2 m[k][p] != 0.
                for j in 0..n {
                    let v = m[p][j].clone();
                    m[k][j] += v;
                }
                for row in m.iter_mut() {
                    let v = row[p].clone();
                    row[k] += v;
                }
            } else {
                continue;
            }
        }
        let d = m[k][k].clone();
        if d.is_positive() {
            pos += 1;
        } else {
            neg += 1;
        }
        let pivot_row = m[k].clone();
        for i in k + 1..n {
            if m[i][k].is_zero() {
                continue;
            }
            let f = &m[i][k] / &d;
            for j in k..n {
                let sub = &f * &pivot_row[j];
                m[i][j] -= sub;
            }
        }
        for row in m.iter_mut().skip(k + 1) {
            row[k] = Q::zero();
        }
    }
    Some((pos, neg, n - pos - neg))
}

/// Characteristic polynomial `[1, c_1, ..., c_n]` of `det(lambda I - A)` (descending
/// powers), by Faddeev-LeVerrier.
pub fn characteristic_polynomial(a: &[Vec<Q>]) -> Vec<Q> {
    let n = a.len();
    let mut coeffs = vec![Q::one()];
    let mut mk = mat_eye(n);
    for k in 1..=n {
        let am = mat_mul(a, &mk);
        let ck = -mat_trace(&am) / qi(k as i64);
        if k < n {
            mk = am;
            for (i, row) in mk.iter_mut().enumerate() {
                row[i] += &ck;
            }
        }
        coeffs.push(ck);
    }
    coeffs
}

/// Horner evaluation of descending coefficients.
pub fn evaluate_polynomial(coeffs: &[Q], x: &Q) -> Q {
    coeffs.iter().fold(Q::zero(), |acc, c| acc * x + c)
}

/// The four-site Jordan-Wigner operators: `(c, c_dag, n, a, p)`, each indexed by site.
#[allow(clippy::type_complexity)]
pub fn fock_car_operators() -> (Vec<QMatrix>, Vec<QMatrix>, Vec<QMatrix>, Vec<QMatrix>, Vec<QMatrix>) {
    let d = FOCK_DIM;
    let mut c = vec![mat_zeros(d, d); 4];
    let mut c_dag = vec![mat_zeros(d, d); 4];
    for x in 0..4 {
        for s in 0..d {
            let parity = (0..x).filter(|&y| (s >> y) & 1 == 1).count();
            let sign = if parity % 2 == 0 { Q::one() } else { -Q::one() };
            if (s >> x) & 1 == 1 {
                c[x][s & !(1 << x)][s] = sign;
            } else {
                c_dag[x][s | (1 << x)][s] = sign;
            }
        }
    }
    let n: Vec<QMatrix> = (0..4).map(|x| mat_mul(&c_dag[x], &c[x])).collect();
    let half = Q::new(1.into(), 2.into());
    let a: Vec<QMatrix> = (0..4)
        .map(|x| {
            let sign = if x % 2 == 0 { Q::one() } else { -Q::one() };
            let mut m = n[x].clone();
            for (i, row) in m.iter_mut().enumerate() {
                row[i] -= &half;
                for v in row.iter_mut() {
                    *v *= &sign;
                }
            }
            m
        })
        .collect();
    let p: Vec<QMatrix> = (0..4)
        .map(|x| {
            let y = (x + 1) % 4;
            let hop = mat_add_scaled(&mat_mul(&c_dag[x], &c[y]), &Q::one(), &mat_mul(&c_dag[y], &c[x]));
            let dens = mat_add_scaled(&n[x], &Q::one(), &n[y]);
            let dens = mat_add_scaled(&dens, &qi(-2), &mat_mul(&n[x], &n[y]));
            let sum = mat_add_scaled(&dens, &Q::one(), &hop);
            sum.iter().map(|r| r.iter().map(|v| v * &half).collect()).collect()
        })
        .collect();
    (c, c_dag, n, a, p)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrotterResponse {
    pub m: usize,
    pub r: Q,
    /// The normalised partition trace `X_0`.
    pub x0: Q,
    /// `8M`.
    pub dim_g: usize,
    /// `nullity(G)`.
    pub zero_modes: usize,
    /// `v^T G v` for the staggered `v_{j,x} = (-1)^j`.
    pub quad_form_stag: Q,
    /// `v^T G v / (8M)`.
    pub rayleigh_stag: Q,
    /// `G`, indexed by `4 j + x`.
    pub matrix: QMatrix,
}

impl TrotterResponse {
    /// `(positive, negative, zero)` eigenvalue counts of `G`.
    pub fn inertia(&self) -> (usize, usize, usize) {
        // G is symmetric by construction (checked in the tests).
        symmetric_inertia(&self.matrix).unwrap_or((0, 0, self.dim_g))
    }
}

pub fn compute_exact_response_matrix(m: usize, r: &Q) -> Outcome<TrotterResponse> {
    if m < 1 {
        return refuse(RefusalCode::InvalidInput, "M must be a positive integer");
    }
    if m > MAX_TROTTER_M {
        return refuse(
            RefusalCode::BudgetExhausted,
            format!("M = {m} exceeds {MAX_TROTTER_M}"),
        );
    }
    let mq = qi(m as i64);
    if *r == -&mq {
        return refuse(RefusalCode::InvalidInput, "singular Trotter normalization (r = -M)");
    }
    let (_, _, _, a, p) = fock_car_operators();
    let d = FOCK_DIM;
    let step = r / &mq;
    let eye = mat_eye(d);
    let layer = |x: usize| mat_add_scaled(&eye, &step, &p[x]);
    let t0 = mat_mul(&layer(0), &layer(2));
    let t1 = mat_mul(&layer(1), &layer(3));
    let k = 2 * m;
    let t = |j: usize| if j % 2 == 0 { &t0 } else { &t1 };

    // s[lo][hi] = T[hi-1] ... T[lo], s[lo][lo] = I.
    let mut s: Vec<Vec<QMatrix>> = vec![Vec::with_capacity(k + 1); k + 1];
    for lo in 0..=k {
        s[lo] = vec![QMatrix::new(); k + 1];
        s[lo][lo] = eye.clone();
        for hi in lo..k {
            s[lo][hi + 1] = mat_mul(t(hi), &s[lo][hi]);
        }
    }

    let q_pow = num_traits::pow(Q::one() + &step, m);
    let nf = Q::one() / q_pow;
    let x0 = &nf * mat_trace(&s[0][k]);
    if x0.is_zero() {
        return refuse(RefusalCode::InvalidInput, "zero partition trace");
    }

    let diag = |mat: &QMatrix| -> Vec<Q> { (0..d).map(|i| mat[i][i].clone()).collect() };
    let src: Vec<Vec<Q>> = a.iter().map(diag).collect();
    let total = 4 * k;
    let c1 = &nf / qi(2 * m as i64);
    let c2 = &nf / qi(4 * (m * m) as i64);

    let mut dx = vec![Q::zero(); total];
    let mut d2x = mat_zeros(total, total);
    for j in 0..k {
        // C_j = R_j L_j = s[0][j] s[j][K]; only its diagonal is needed.
        let cj = mat_mul(&s[0][j], &s[j][k]);
        let cdiag = diag(&cj);
        for x1 in 0..4 {
            let t1v: Q = (0..d).map(|i| &src[x1][i] * &cdiag[i]).sum();
            dx[4 * j + x1] = &c1 * t1v;
            for x2 in 0..4 {
                let t2v: Q = (0..d).map(|i| &src[x1][i] * &src[x2][i] * &cdiag[i]).sum();
                d2x[4 * j + x1][4 * j + x2] = &c2 * t2v;
            }
        }
    }
    for j1 in 0..k {
        for j2 in 0..j1 {
            // Tr(A1 Mid A2 Wr), Mid = s[j2][j1], Wr = s[0][j2] s[j1][K].
            let mid = &s[j2][j1];
            let wr = mat_mul(&s[0][j2], &s[j1][k]);
            let e: QMatrix = (0..d)
                .map(|i| (0..d).map(|kk| &mid[i][kk] * &wr[kk][i]).collect())
                .collect();
            for x1 in 0..4 {
                for x2 in 0..4 {
                    let mut acc = Q::zero();
                    for i in 0..d {
                        if src[x1][i].is_zero() {
                            continue;
                        }
                        let inner: Q = (0..d).map(|kk| &e[i][kk] * &src[x2][kk]).sum();
                        acc += &src[x1][i] * inner;
                    }
                    let v = &c2 * acc;
                    d2x[4 * j1 + x1][4 * j2 + x2] = v.clone();
                    d2x[4 * j2 + x2][4 * j1 + x1] = v;
                }
            }
        }
    }

    let scale = qi(4 * (m * m) as i64);
    let x0_sq = &x0 * &x0;
    let g: QMatrix = (0..total)
        .map(|i| {
            (0..total)
                .map(|j| &scale * (&d2x[i][j] / &x0 - &dx[i] * &dx[j] / &x0_sq))
                .collect()
        })
        .collect();

    let v: Vec<Q> = (0..total)
        .map(|idx| if (idx / 4) % 2 == 0 { Q::one() } else { -Q::one() })
        .collect();
    let mut quad = Q::zero();
    for i in 0..total {
        for j in 0..total {
            quad += &v[i] * &g[i][j] * &v[j];
        }
    }
    let rayleigh = &quad / qi(total as i64);
    Ok(TrotterResponse {
        m,
        r: r.clone(),
        x0,
        dim_g: total,
        zero_modes: matrix_nullity(&g),
        quad_form_stag: quad,
        rayleigh_stag: rayleigh,
        matrix: g,
    })
}

/// Characteristic polynomial of `G^{(2)}_{4,M}` at coupling `r`.
pub fn trotter_characteristic_polynomial(m: usize, r: &Q) -> Outcome<Vec<Q>> {
    Ok(characteristic_polynomial(&compute_exact_response_matrix(m, r)?.matrix))
}

/// `trotter_poly.py`: `8 m` for `m >= 0` (`InvalidInput` for negative `m`). This is the
/// size `4 x 2m` of `G` by construction, not a computation.
pub fn evaluate_trotter_m1_dimension(m: &BigInt) -> Outcome<BigInt> {
    if m.is_negative() {
        return refuse(RefusalCode::InvalidInput, "m must be non-negative");
    }
    Ok(m * 8)
}

/// The script's closed form `-r^4 / (4 (r + 2)(r^2 + 4r + 8))` for the `M = 1` staggered
/// Rayleigh quotient. The tests compare it with [`compute_exact_response_matrix`].
pub fn closed_form_lambda_stag_m1(r: &Q) -> Outcome<Q> {
    let den = qi(4) * (r + qi(2)) * (r * r + qi(4) * r + qi(8));
    if den.is_zero() {
        return refuse(RefusalCode::InvalidInput, "singular rational expression");
    }
    Ok(-num_traits::pow(r.clone(), 4) / den)
}

/// The script's closed form for `M = 2`:
/// `-r^4 (r^3 + 8r^2 + 32r + 32) / (4 (r^6 + 16r^5 + 128r^4 + 512r^3 + 1280r^2 + 2048r + 2048))`.
pub fn closed_form_lambda_stag_m2(r: &Q) -> Outcome<Q> {
    let horner = |cs: &[i64]| cs.iter().fold(Q::zero(), |acc, &c| acc * r + qi(c));
    let num = num_traits::pow(r.clone(), 4) * horner(&[1, 8, 32, 32]);
    let den = qi(4) * horner(&[1, 16, 128, 512, 1280, 2048, 2048]);
    if den.is_zero() {
        return refuse(RefusalCode::InvalidInput, "singular rational expression");
    }
    Ok(-num / den)
}
