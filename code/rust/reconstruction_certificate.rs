//! DER-9163: independent soundness checks for finite reconstruction certificates.
//!
//! Input: a receipt table and (dimension, companion coefficients). The checker
//! computes a candidate inverse and then verifies its entries independently.
//! It never trusts a producer's symmetry, rank, PSD, or prediction labels.
//! Acceptance supports a nondegenerate symmetric form, including indefinite
//! forms. It does not assert positivity or authorize physical continuation.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn coprime_abs(a: &BigInt, b: &BigInt) -> bool {
    let mut x = a.magnitude().clone();
    let mut y = b.magnitude().clone();
    while !y.is_zero() {
        let r = x % &y;
        x = y;
        y = r;
    }
    x.is_one()
}

pub type Scalar = BigRational;
pub type Matrix = Vec<Vec<Scalar>>;
pub type Vector = Vec<Scalar>;

#[derive(Clone, Debug)]
pub struct Certificate {
    pub dimension: usize,
    pub coefficients: Vector,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejection {
    TooFewReceipts,
    ReceiptShape,
    Dimension,
    CoefficientLength,
    InvalidRational,
    NotSymmetric { row: usize, column: usize },
    SingularMetric,
    InverseWitness,
    NotIsometric,
    InitialBasis,
    ReceiptMismatch { row: usize, column: usize },
}

#[derive(Clone, Debug)]
pub struct CheckedModel {
    pub metric: Matrix,
    pub inverse_metric: Matrix,
    pub transport: Matrix,
    /// Includes the model's next vector, not an additional observed receipt.
    pub orbit: Vec<Vector>,
    pub predicted_next: Scalar,
}

fn identity(n: usize) -> Matrix {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    if i == j {
                        Scalar::one()
                    } else {
                        Scalar::zero()
                    }
                })
                .collect()
        })
        .collect()
}

fn transpose(a: &Matrix) -> Matrix {
    (0..a[0].len())
        .map(|j| (0..a.len()).map(|i| a[i][j].clone()).collect())
        .collect()
}

fn multiply(a: &Matrix, b: &Matrix) -> Matrix {
    (0..a.len())
        .map(|i| {
            (0..b[0].len())
                .map(|j| (0..b.len()).map(|k| &a[i][k] * &b[k][j]).sum())
                .collect()
        })
        .collect()
}

fn apply(a: &Matrix, x: &Vector) -> Vector {
    a.iter()
        .map(|row| row.iter().zip(x).map(|(a, x)| a * x).sum())
        .collect()
}

fn pairing(h: &Matrix, x: &Vector, y: &Vector) -> Scalar {
    x.iter().zip(apply(h, y)).map(|(x, hy)| x * hy).sum()
}

// This is a witness producer, not part of the logical trusted boundary: the
// returned matrix must pass K H = I below before any model is accepted.
fn inverse_candidate(h: &Matrix) -> Option<Matrix> {
    let n = h.len();
    let mut a = h.clone();
    let mut k = identity(n);
    for column in 0..n {
        let pivot = (column..n).find(|&row| !a[row][column].is_zero())?;
        a.swap(column, pivot);
        k.swap(column, pivot);
        let divisor = a[column][column].clone();
        for j in 0..n {
            a[column][j] /= &divisor;
            k[column][j] /= &divisor;
        }
        for i in 0..n {
            if i == column {
                continue;
            }
            let factor = a[i][column].clone();
            for j in 0..n {
                let da = &factor * &a[column][j];
                let dk = &factor * &k[column][j];
                a[i][j] -= da;
                k[i][j] -= dk;
            }
        }
    }
    Some(k)
}

/// Check a certificate against every input cell, using arbitrary-precision
/// rationals. Matrix shapes and symmetry are checked before arithmetic/indexing.
pub fn check(g: &Matrix, certificate: &Certificate) -> Result<CheckedModel, Rejection> {
    let n = g.len();
    if n < 2 {
        return Err(Rejection::TooFewReceipts);
    }
    if g.iter().any(|row| row.len() != n) {
        return Err(Rejection::ReceiptShape);
    }
    let r = certificate.dimension;
    if r == 0 || r >= n {
        return Err(Rejection::Dimension);
    }
    if certificate.coefficients.len() != r {
        return Err(Rejection::CoefficientLength);
    }
    // BigRational::new_raw permits invalid/noncanonical values. Refuse those at
    // this public boundary so every accepted scalar has the Lean Q meaning.
    if g.iter()
        .flatten()
        .chain(certificate.coefficients.iter())
        .any(|x| x.denom() <= &BigInt::zero() || !coprime_abs(x.numer(), x.denom()))
    {
        return Err(Rejection::InvalidRational);
    }
    for i in 0..n {
        for j in 0..i {
            if g[i][j] != g[j][i] {
                return Err(Rejection::NotSymmetric { row: i, column: j });
            }
        }
    }
    let h: Matrix = g[..r].iter().map(|row| row[..r].to_vec()).collect();
    let k = inverse_candidate(&h).ok_or(Rejection::SingularMetric)?;
    // Matches the explicitly supplied and verified auxiliary witness in Lean.
    if multiply(&k, &h) != identity(r) {
        return Err(Rejection::InverseWitness);
    }
    let mut t = vec![vec![Scalar::zero(); r]; r];
    for i in 1..r {
        t[i][i - 1] = Scalar::one();
    }
    for i in 0..r {
        t[i][r - 1] = certificate.coefficients[i].clone();
    }
    if multiply(&transpose(&t), &multiply(&h, &t)) != h {
        return Err(Rejection::NotIsometric);
    }
    let mut v0 = vec![Scalar::zero(); r];
    v0[0] = Scalar::one();
    let mut orbit = vec![v0];
    for i in 0..n {
        orbit.push(apply(&t, &orbit[i]));
    }
    if orbit[..r] != identity(r) {
        return Err(Rejection::InitialBasis);
    }
    for i in 0..n {
        for j in 0..n {
            if pairing(&h, &orbit[i], &orbit[j]) != g[i][j] {
                return Err(Rejection::ReceiptMismatch { row: i, column: j });
            }
        }
    }
    let predicted_next = pairing(&h, &orbit[0], &orbit[n]);
    Ok(CheckedModel {
        metric: h,
        inverse_metric: k,
        transport: t,
        orbit,
        predicted_next,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn q(n: i64) -> Scalar {
        Scalar::from_integer(n.into())
    }

    #[test]
    fn nonsymmetric_fixture_passes_all_arithmetic_checks_but_is_rejected() {
        let g = vec![
            vec![q(1), q(1), q(-1)],
            vec![q(-1), q(1), q(1)],
            vec![q(-1), q(-1), q(1)],
        ];
        let h = vec![g[0][..2].to_vec(), g[1][..2].to_vec()];
        let t = vec![vec![q(0), q(-1)], vec![q(1), q(0)]];
        let k = inverse_candidate(&h).unwrap();
        assert_eq!(multiply(&k, &h), identity(2));
        assert_eq!(multiply(&transpose(&t), &multiply(&h, &t)), h);
        let mut vs = identity(2);
        vs.push(apply(&t, &vs[1]));
        for i in 0..3 {
            for j in 0..3 {
                assert_eq!(pairing(&h, &vs[i], &vs[j]), g[i][j]);
            }
        }
        let c = Certificate {
            dimension: 2,
            coefficients: vec![q(-1), q(0)],
        };
        assert!(matches!(check(&g, &c), Err(Rejection::NotSymmetric { .. })));
    }
}
