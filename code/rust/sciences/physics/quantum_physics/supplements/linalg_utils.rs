//! Matrix arithmetic over `Q(i)`: sums, products, adjoints, traces, and exact
//! Hermitian / positive-semidefinite / density-matrix tests.
//!
//! Port of `code/python/src/wdp/quantum_supplements/linalg_utils.py`. Shape errors that
//! Python raised as `ValueError` are returned as `InvalidInput` refusals. Positive
//! semidefiniteness is decided exactly by recursive Schur complements on a positive
//! diagonal pivot, as in the Python.

use num_traits::{One, Signed, Zero};

use super::core::{refuse, shape, GMatrix, Gq, Outcome, RefusalCode, Q};

pub fn gmat_zeros(rows: usize, cols: usize) -> GMatrix {
    vec![vec![Gq::zero(); cols]; rows]
}

pub fn gmat_eye(n: usize) -> GMatrix {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { Gq::one() } else { Gq::zero() })
                .collect()
        })
        .collect()
}

/// Conjugate transpose.
pub fn gmat_dagger(a: &[Vec<Gq>]) -> Outcome<GMatrix> {
    let (rows, cols) = shape(a, "gmat_dagger")?;
    Ok((0..cols)
        .map(|c| (0..rows).map(|r| a[r][c].conj()).collect())
        .collect())
}

fn same_shape(a: &[Vec<Gq>], b: &[Vec<Gq>], op: &str) -> Outcome<(usize, usize)> {
    let sa = shape(a, "A")?;
    let sb = shape(b, "B")?;
    if sa != sb {
        return refuse(
            RefusalCode::InvalidInput,
            format!(
                "Matrix dimension mismatch in {op}: {}x{} vs {}x{}",
                sa.0, sa.1, sb.0, sb.1
            ),
        );
    }
    Ok(sa)
}

pub fn gmat_add(a: &[Vec<Gq>], b: &[Vec<Gq>]) -> Outcome<GMatrix> {
    same_shape(a, b, "addition")?;
    Ok(a.iter()
        .zip(b)
        .map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x + y).collect())
        .collect())
}

pub fn gmat_sub(a: &[Vec<Gq>], b: &[Vec<Gq>]) -> Outcome<GMatrix> {
    same_shape(a, b, "subtraction")?;
    Ok(a.iter()
        .zip(b)
        .map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x - y).collect())
        .collect())
}

/// Matrix product. An empty factor gives the empty matrix, as in the Python.
pub fn gmat_mul(a: &[Vec<Gq>], b: &[Vec<Gq>]) -> Outcome<GMatrix> {
    let (ra, ca) = shape(a, "A")?;
    let (rb, cb) = shape(b, "B")?;
    if ra == 0 || rb == 0 {
        return Ok(Vec::new());
    }
    if ca != rb {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Incompatible dimensions for multiplication: ({ra}x{ca}) * ({rb}x{cb})"),
        );
    }
    let mut out = gmat_zeros(ra, cb);
    for i in 0..ra {
        for k in 0..ca {
            let aik = &a[i][k];
            if aik.is_zero() {
                continue;
            }
            for j in 0..cb {
                if !b[k][j].is_zero() {
                    out[i][j] = &out[i][j] + &(aik * &b[k][j]);
                }
            }
        }
    }
    Ok(out)
}

pub fn gmat_scale(s: &Gq, a: &[Vec<Gq>]) -> Outcome<GMatrix> {
    shape(a, "A")?;
    Ok(a.iter().map(|row| row.iter().map(|x| s * x).collect()).collect())
}

/// Sum of `a[i][i]` for `i < min(rows, cols)`; zero for the empty matrix.
pub fn gmat_trace(a: &[Vec<Gq>]) -> Outcome<Gq> {
    let (r, c) = shape(a, "A")?;
    let mut tr = Gq::zero();
    for i in 0..r.min(c) {
        tr = &tr + &a[i][i];
    }
    Ok(tr)
}

/// `Re Tr(A B)` without forming the product.
pub fn trace_product_re(a: &[Vec<Gq>], b: &[Vec<Gq>]) -> Outcome<Q> {
    let (ra, ca) = shape(a, "A")?;
    let (rb, cb) = shape(b, "B")?;
    if ca != rb || ra != cb {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Tr(AB) needs A: n x m and B: m x n, got {ra}x{ca} and {rb}x{cb}"),
        );
    }
    let mut acc = Q::zero();
    for i in 0..ra {
        for k in 0..ca {
            let (x, y) = (&a[i][k], &b[k][i]);
            acc += &x.re * &y.re - &x.im * &y.im;
        }
    }
    Ok(acc)
}

/// Square, with real diagonal and `A[i][j] = conj(A[j][i])`. Empty, ragged or
/// non-square matrices are not Hermitian.
pub fn gmat_is_hermitian(a: &[Vec<Gq>]) -> bool {
    let Ok((r, c)) = shape(a, "A") else {
        return false;
    };
    if r == 0 || r != c {
        return false;
    }
    for i in 0..r {
        if !a[i][i].is_real() {
            return false;
        }
        for j in (i + 1)..r {
            if a[i][j] != a[j][i].conj() {
                return false;
            }
        }
    }
    true
}

pub fn gmat_is_diagonal(a: &[Vec<Gq>]) -> bool {
    a.iter()
        .enumerate()
        .all(|(i, row)| row.iter().enumerate().all(|(j, x)| i == j || x.is_zero()))
}

fn hermitian_schur_is_psd(m: GMatrix) -> bool {
    let n = m.len();
    if n == 0 {
        return false;
    }
    let mut pivot = None;
    for i in 0..n {
        let d = &m[i][i].re;
        if d.is_negative() {
            return false;
        }
        if pivot.is_none() && d.is_positive() {
            pivot = Some(i);
        }
    }
    let Some(p) = pivot else {
        return m.iter().all(|row| row.iter().all(Gq::is_zero));
    };
    if n == 1 {
        return true;
    }
    let inv = Q::one() / &m[p][p].re;
    let rem: Vec<usize> = (0..n).filter(|&i| i != p).collect();
    let schur: GMatrix = rem
        .iter()
        .map(|&a| {
            rem.iter()
                .map(|&b| &m[a][b] - &(&m[a][p] * &m[p][b]).scale(&inv))
                .collect()
        })
        .collect();
    hermitian_schur_is_psd(schur)
}

/// Hermitian and positive semidefinite, decided exactly over `Q(i)`.
pub fn gmat_is_psd(a: &[Vec<Gq>]) -> bool {
    gmat_is_hermitian(a) && hermitian_schur_is_psd(a.to_vec())
}

/// Hermitian, positive semidefinite and trace exactly one.
pub fn gmat_is_density_matrix(a: &[Vec<Gq>]) -> bool {
    gmat_is_psd(a) && gmat_trace(a).map(|t| t == Gq::one()).unwrap_or(false)
}

/// `sum |a_ij|^2`; a ragged matrix is refused.
pub fn gmat_frobenius_sq(a: &[Vec<Gq>]) -> Outcome<Q> {
    shape(a, "A")?;
    Ok(a.iter().flatten().map(Gq::norm_sq).sum())
}
