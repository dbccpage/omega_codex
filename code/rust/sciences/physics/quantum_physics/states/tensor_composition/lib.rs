//! Exact witnesses for the operational tensor-composition derivation (TFQ-0410 to TFQ-0413).
//! AuthorityEffect: None.
//!
//! Gaussian-rational examples check formulas and distinguish countermodels; the all-dimension
//! result is the proof in TFQ-0410 to TFQ-0413, not this crate. No floating point, no numerical
//! SVD and no numerical cone classification. Replaces the Python module `tensor_composition.py`
//! (removed); `tests/witnesses.rs` ports its test suite one for one.
//!
//! Every public function validates its input and returns `Result<_, TensorError>`; nothing on
//! the public API panics.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::fmt;

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

/// Exact Gaussian rational re + i * im.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct G {
    pub re: Q,
    pub im: Q,
}

impl G {
    pub fn new(re: Q, im: Q) -> Self {
        G { re, im }
    }
    pub fn int(n: i64) -> Self {
        G::new(q(n, 1), Q::zero())
    }
    pub fn real(re: Q) -> Self {
        G::new(re, Q::zero())
    }
    pub fn zero() -> Self {
        G::int(0)
    }
    pub fn one() -> Self {
        G::int(1)
    }
    pub fn i() -> Self {
        G::new(Q::zero(), Q::one())
    }
    pub fn conj(&self) -> Self {
        G::new(self.re.clone(), -self.im.clone())
    }
    pub fn norm_sq(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
    pub fn add(&self, o: &G) -> G {
        G::new(&self.re + &o.re, &self.im + &o.im)
    }
    pub fn mul(&self, o: &G) -> G {
        G::new(&self.re * &o.re - &self.im * &o.im, &self.re * &o.im + &self.im * &o.re)
    }
}

impl From<i64> for G {
    fn from(n: i64) -> Self {
        G::int(n)
    }
}

/// Typed refusal; the Python module raised ValueError or TypeError in the same places.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TensorError {
    /// Dimension below 1.
    Dimension,
    /// Empty or ragged matrix, or empty vector.
    Shape,
    /// Matrix product with mismatched inner dimensions.
    ProductShape,
    /// Square matrix required.
    NotSquare,
    /// Hermitian matrix required.
    NotHermitian,
    /// Bipartite matrix of the wrong size.
    BipartiteShape,
}

impl fmt::Display for TensorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            TensorError::Dimension => "positive integer dimension required",
            TensorError::Shape => "nonempty rectangular matrix required",
            TensorError::ProductShape => "matrix product shape mismatch",
            TensorError::NotSquare => "square matrix required",
            TensorError::NotHermitian => "Hermitian matrix required",
            TensorError::BipartiteShape => "bipartite matrix shape mismatch",
        };
        f.write_str(s)
    }
}

impl std::error::Error for TensorError {}

pub type R<T> = Result<T, TensorError>;

/// A nonempty rectangular matrix over Q(i), stored by rows.
pub type Matrix = Vec<Vec<G>>;

pub fn dimension(n: usize) -> R<usize> {
    if n < 1 {
        return Err(TensorError::Dimension);
    }
    Ok(n)
}

pub fn check(a: &[Vec<G>]) -> R<()> {
    if a.is_empty() || a[0].is_empty() || a.iter().any(|r| r.len() != a[0].len()) {
        return Err(TensorError::Shape);
    }
    Ok(())
}

/// Integer matrix helper.
pub fn matrix(rows: &[Vec<i64>]) -> R<Matrix> {
    let a: Matrix = rows.iter().map(|r| r.iter().map(|&x| G::int(x)).collect()).collect();
    check(&a)?;
    Ok(a)
}

pub fn adjoint(a: &[Vec<G>]) -> R<Matrix> {
    check(a)?;
    Ok((0..a[0].len()).map(|j| (0..a.len()).map(|i| a[i][j].conj()).collect()).collect())
}

pub fn multiply(a: &[Vec<G>], b: &[Vec<G>]) -> R<Matrix> {
    check(a)?;
    check(b)?;
    if a[0].len() != b.len() {
        return Err(TensorError::ProductShape);
    }
    Ok((0..a.len())
        .map(|i| (0..b[0].len()).map(|j| (0..b.len()).fold(G::zero(), |s, k| s.add(&a[i][k].mul(&b[k][j])))).collect())
        .collect())
}

/// Kronecker product a (x) b.
pub fn tensor(a: &[Vec<G>], b: &[Vec<G>]) -> R<Matrix> {
    check(a)?;
    check(b)?;
    let mut out = Vec::new();
    for r in a {
        for s in b {
            out.push(r.iter().flat_map(|x| s.iter().map(move |y| x.mul(y))).collect());
        }
    }
    Ok(out)
}

/// |v><v|.
pub fn outer(v: &[G]) -> R<Matrix> {
    if v.is_empty() {
        return Err(TensorError::Shape);
    }
    Ok(v.iter().map(|x| v.iter().map(|y| x.mul(&y.conj())).collect()).collect())
}

pub fn scale(c: &G, a: &[Vec<G>]) -> R<Matrix> {
    check(a)?;
    Ok(a.iter().map(|r| r.iter().map(|x| c.mul(x)).collect()).collect())
}

/// u a u^dagger.
pub fn conjugate(u: &[Vec<G>], a: &[Vec<G>]) -> R<Matrix> {
    multiply(&multiply(u, a)?, &adjoint(u)?)
}

pub fn identity(n: usize) -> R<Matrix> {
    let n = dimension(n)?;
    Ok((0..n).map(|i| (0..n).map(|j| G::int((i == j) as i64)).collect()).collect())
}

pub fn trace(a: &[Vec<G>]) -> R<G> {
    check(a)?;
    if a.len() != a[0].len() {
        return Err(TensorError::NotSquare);
    }
    Ok((0..a.len()).fold(G::zero(), |s, i| s.add(&a[i][i])))
}

/// tr(a b).
pub fn pairing(a: &[Vec<G>], b: &[Vec<G>]) -> R<G> {
    trace(&multiply(a, b)?)
}

/// <v| a |v> as tr(a |v><v|).
pub fn quadratic(a: &[Vec<G>], v: &[G]) -> R<G> {
    pairing(a, &outer(v)?)
}

/// Real coordinates of a Hermitian matrix: the diagonal, then (Re, Im) of each upper entry.
pub fn hermitian_coordinates(a: &[Vec<G>]) -> R<Vec<Q>> {
    check(a)?;
    if a != adjoint(a)?.as_slice() {
        return Err(TensorError::NotHermitian);
    }
    let d = a.len();
    let mut out: Vec<Q> = (0..d).map(|i| a[i][i].re.clone()).collect();
    for i in 0..d {
        for j in i + 1..d {
            out.push(a[i][j].re.clone());
            out.push(a[i][j].im.clone());
        }
    }
    Ok(out)
}

/// d^2 normalized rank-one projectors spanning Herm(d), over Q(i).
pub fn fiducial_projectors(d: usize) -> R<Vec<Matrix>> {
    let d = dimension(d)?;
    let basis = |i: usize| -> Vec<G> { (0..d).map(|j| G::int((i == j) as i64)).collect() };
    let mut out = Vec::new();
    for i in 0..d {
        out.push(outer(&basis(i))?);
    }
    for i in 0..d {
        for j in i + 1..d {
            for phase in [G::one(), G::i()] {
                let mut v = vec![G::zero(); d];
                v[i] = G::one();
                v[j] = phase;
                out.push(scale(&G::real(q(1, 2)), &outer(&v)?)?);
            }
        }
    }
    Ok(out)
}

/// C|a,b> = |a, b + a mod m>. The theorem chooses n <= m.
pub fn controlled_shift(n: usize, m: usize) -> R<Matrix> {
    let (n, m) = (dimension(n)?, dimension(m)?);
    Ok((0..n * m)
        .map(|i| (0..n * m).map(|j| G::int((i == (j / m) * m + (j % m + j / m) % m) as i64)).collect())
        .collect())
}

/// Partial transpose on the first factor of an (n m) x (n m) matrix.
pub fn partial_transpose_first(a: &[Vec<G>], n: usize, m: usize) -> R<Matrix> {
    check(a)?;
    let (n, m) = (dimension(n)?, dimension(m)?);
    if a.len() != n * m || a[0].len() != n * m {
        return Err(TensorError::BipartiteShape);
    }
    Ok((0..n * m)
        .map(|i| (0..n * m).map(|j| a[(j / m) * m + i % m][(i / m) * m + j % m].clone()).collect())
        .collect())
}

/// Partial-transpose conjugation of a unitary channel, a rival convention.
pub fn twisted_gate(u: &[Vec<G>], a: &[Vec<G>], n: usize, m: usize) -> R<Matrix> {
    partial_transpose_first(&conjugate(u, &partial_transpose_first(a, n, m)?)?, n, m)
}

/// Exact probabilities on a complete product-preparation and product-effect frame.
pub fn calibration_table<F>(transform: F, n: usize, m: usize) -> R<Vec<Vec<G>>>
where
    F: Fn(&Matrix) -> R<Matrix>,
{
    let (fa, fb) = (fiducial_projectors(n)?, fiducial_projectors(m)?);
    let mut products = Vec::new();
    for a in &fa {
        for b in &fb {
            products.push(tensor(a, b)?);
        }
    }
    let mut table = Vec::new();
    for s in &products {
        let ts = transform(s)?;
        table.push(products.iter().map(|e| pairing(e, &ts)).collect::<R<Vec<G>>>()?);
    }
    Ok(table)
}

/// Exact rank over Q, used to check finite tomographic fixtures.
pub fn real_rank(rows: &[Vec<Q>]) -> R<usize> {
    if rows.is_empty() || rows[0].is_empty() || rows.iter().any(|r| r.len() != rows[0].len()) {
        return Err(TensorError::Shape);
    }
    let mut a: Vec<Vec<Q>> = rows.to_vec();
    let mut rank = 0;
    for j in 0..a[0].len() {
        let Some(pivot) = (rank..a.len()).find(|&i| !a[i][j].is_zero()) else { continue };
        a.swap(rank, pivot);
        let v = a[rank][j].clone();
        a[rank] = a[rank].iter().map(|x| x / &v).collect();
        for i in rank + 1..a.len() {
            let v = a[i][j].clone();
            let pr = a[rank].clone();
            a[i] = a[i].iter().zip(&pr).map(|(x, y)| x - &v * y).collect();
        }
        rank += 1;
        if rank == a.len() {
            break;
        }
    }
    Ok(rank)
}
