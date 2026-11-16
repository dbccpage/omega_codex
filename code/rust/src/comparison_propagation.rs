//! Exact finite closed-carrier comparison propagation. No physical or unseen-
//! preparation claim follows from a receipt. See dag/derivations/07_computation/comparison_propagation.md.
use crate::po::core_types::RationalMatrix;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fraction {
    pub numerator: BigInt,
    pub denominator: BigInt,
}

impl From<i64> for Fraction {
    fn from(n: i64) -> Self {
        Self {
            numerator: n.into(),
            denominator: 1.into(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    FiniteClosedCarrier,
    ObservationPrefix,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub kernel: Vec<Vec<Fraction>>,
    /// One target per label. None explicitly represents an unobserved successor.
    pub operation: Vec<Option<usize>>,
    pub scope: Scope,
    /// Optional proposed basis, with each vector stored as a row.
    pub nullspace_certificate: Option<Vec<Vec<Fraction>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Validity {
    Valid,
    Invalid(String),
    OutOfScope(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailureWitness {
    pub coefficients: Vec<Q>,
    pub reference: usize,
    pub transformed_pairing: Q,
}

#[derive(Clone, Debug)]
pub struct Receipt {
    pub validity: Validity,
    pub scope: Scope,
    pub carrier_size: usize,
    pub symmetric: Option<bool>,
    /// None for nonsymmetric input: raw quadratic nonnegativity is not PSD.
    pub psd: Option<bool>,
    pub comparison_invariant: Option<bool>,
    /// Only reported for symmetric PSD inputs with a total, closed operation.
    pub propagation: Option<bool>,
    pub induced_injective: Option<bool>,
    pub induced_bijective: Option<bool>,
    pub rank: Option<usize>,
    pub nullspace_basis: Vec<Vec<Q>>,
    /// Certificate K = C^T D C, each row of C accompanied by its positive D entry.
    pub psd_factor: Option<Vec<(Q, Vec<Q>)>>,
    pub witness: Option<FailureWitness>,
}

fn decode(rows: &[Vec<Fraction>]) -> Result<Vec<Vec<Q>>, String> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|v| {
                    if v.denominator.is_zero() {
                        Err("zero rational denominator".into())
                    } else {
                        Ok(Q::new(v.numerator.clone(), v.denominator.clone()))
                    }
                })
                .collect()
        })
        .collect()
}

/// Exact Schur-complement elimination. A zero pivot must have a zero residual
/// row. Positive pivots give K = sum d*c*c^T; no square roots or tolerances.
pub fn psd_factor(k: &RationalMatrix) -> Option<Vec<(Q, Vec<Q>)>> {
    if k.rows != k.cols
        || k.data.len() != k.rows
        || k.data.iter().any(|r| r.len() != k.cols)
        || *k != k.transpose()
    {
        return None;
    }
    let n = k.rows;
    let mut r = k.data.clone();
    let mut factor = Vec::new();
    for i in 0..n {
        let d = r[i][i].clone();
        if d.is_negative() {
            return None;
        }
        if d.is_zero() {
            if r[i].iter().any(|v| !v.is_zero()) {
                return None;
            }
            continue;
        }
        let c: Vec<Q> = r[i].iter().map(|v| v / &d).collect();
        for j in 0..n {
            for l in 0..n {
                r[j][l] -= &d * &c[j] * &c[l];
            }
        }
        factor.push((d, c));
    }
    Some(factor)
}

/// Independently verify a supplied positive factorization (including K=0).
pub fn verify_factor(k: &RationalMatrix, factor: &[(Q, Vec<Q>)]) -> bool {
    if k.rows != k.cols
        || k.data.len() != k.rows
        || k.data.iter().any(|r| r.len() != k.cols)
        || factor
            .iter()
            .any(|(d, c)| !d.is_positive() || c.len() != k.cols)
    {
        return false;
    }
    (0..k.rows).all(|i| {
        (0..k.cols)
            .all(|j| factor.iter().map(|(d, c)| d * &c[i] * &c[j]).sum::<Q>() == k.data[i][j])
    })
}

/// Multiple preimages add, including repeated labels in preparation lists.
pub fn consolidate(n: usize, terms: &[(usize, Q)]) -> Result<Vec<Q>, String> {
    let mut a = vec![Q::zero(); n];
    for (i, c) in terms {
        if *i >= n {
            return Err("preparation label outside carrier".into());
        }
        a[*i] += c;
    }
    Ok(a)
}

pub fn push(s: &[usize], a: &[Q]) -> Result<Vec<Q>, String> {
    if s.len() != a.len() || s.iter().any(|&i| i >= a.len()) {
        return Err("operation is not total on coefficient carrier".into());
    }
    consolidate(
        a.len(),
        &s.iter().copied().zip(a.iter().cloned()).collect::<Vec<_>>(),
    )
}

pub fn quadratic(k: &RationalMatrix, a: &[Q]) -> Result<Q, String> {
    if k.rows != a.len()
        || k.cols != a.len()
        || k.data.len() != k.rows
        || k.data.iter().any(|r| r.len() != k.cols)
    {
        return Err("quadratic shape mismatch".into());
    }
    Ok(a.iter()
        .zip(k.matvec(a).map_err(|_| "matrix shape mismatch")?)
        .map(|(a, b)| a * b)
        .sum())
}

pub fn verify_failure(k: &RationalMatrix, s: &[usize], w: &FailureWitness) -> bool {
    if k.rows != k.cols
        || k.rows != s.len()
        || w.reference >= k.rows
        || w.coefficients.len() != k.cols
        || k.data.len() != k.rows
        || k.data.iter().any(|r| r.len() != k.cols)
        || *k != k.transpose()
    {
        return false;
    }
    let Ok(ka) = k.matvec(&w.coefficients) else {
        return false;
    };
    let Ok(ja) = push(s, &w.coefficients) else {
        return false;
    };
    let Ok(kja) = k.matvec(&ja) else {
        return false;
    };
    ka.iter().all(Zero::is_zero)
        && !w.transformed_pairing.is_zero()
        && kja[w.reference] == w.transformed_pairing
}

pub fn check(input: &Input) -> Receipt {
    let n = input.kernel.len();
    let mut out = Receipt {
        validity: Validity::Valid,
        scope: input.scope,
        carrier_size: n,
        symmetric: None,
        psd: None,
        comparison_invariant: None,
        propagation: None,
        induced_injective: None,
        induced_bijective: None,
        rank: None,
        nullspace_basis: Vec::new(),
        psd_factor: None,
        witness: None,
    };
    if input.kernel.iter().any(|r| r.len() != n) {
        out.validity = Validity::Invalid("kernel must be square".into());
        return out;
    }
    let rows = match decode(&input.kernel) {
        Ok(rows) => rows,
        Err(e) => {
            out.validity = Validity::Invalid(e);
            return out;
        }
    };
    let k = RationalMatrix::from_rows(rows).expect("validated square matrix");
    let symmetric = k == k.transpose();
    out.symmetric = Some(symmetric);
    out.rank = Some(k.rank());
    out.nullspace_basis = k.nullspace();
    if symmetric {
        out.psd_factor = psd_factor(&k);
        out.psd = Some(out.psd_factor.is_some());
    }
    if let Some(raw) = &input.nullspace_certificate {
        let certificate = decode(raw);
        let valid = certificate.as_ref().is_ok_and(|basis| {
            basis.len() == n - out.rank.unwrap()
                && basis.iter().all(|v| v.len() == n)
                && RationalMatrix::from_rows(basis.clone()).is_ok_and(|m| m.rank() == basis.len())
                && basis
                    .iter()
                    .all(|v| k.matvec(v).is_ok_and(|kv| kv.iter().all(Zero::is_zero)))
        });
        if !valid {
            out.validity = Validity::Invalid("nullspace certificate must be a complete independent kernel basis with valid fractions".into());
            return out;
        }
    }
    if input.scope != Scope::FiniteClosedCarrier
        || input.operation.len() != n
        || input.operation.iter().any(|i| i.is_none_or(|i| i >= n))
    {
        out.validity = Validity::OutOfScope(
            "OUT_OF_SCOPE: requires an explicitly closed carrier and total in-bounds operation"
                .into(),
        );
        return out;
    }
    let s: Vec<usize> = input.operation.iter().map(|i| i.unwrap()).collect();
    out.comparison_invariant =
        Some((0..n).all(|i| (0..n).all(|j| k.data[s[i]][s[j]] == k.data[i][j])));
    if !symmetric {
        out.validity =
            Validity::Invalid("nonsymmetric kernel (not PSD in the required sense)".into());
        return out;
    }
    if out.psd != Some(true) {
        out.validity = Validity::Invalid("kernel is not positive semidefinite".into());
        return out;
    }
    for a in &out.nullspace_basis {
        let ja = push(&s, a).expect("validated total operation");
        let kja = k.matvec(&ja).expect("validated shape");
        if let Some(y) = kja.iter().position(|v| !v.is_zero()) {
            out.witness = Some(FailureWitness {
                coefficients: a.clone(),
                reference: y,
                transformed_pairing: kja[y].clone(),
            });
            break;
        }
    }
    out.propagation = Some(out.witness.is_none());
    if out.propagation == Some(true) {
        // KJ is K with column i equal to column S(i). For descent, its rank is
        // the dimension of the image of the induced quotient endomorphism.
        let kj = RationalMatrix::from_rows(
            (0..n)
                .map(|i| (0..n).map(|j| k.data[i][s[j]].clone()).collect())
                .collect(),
        )
        .unwrap();
        let injective = kj.rank() == out.rank.unwrap();
        out.induced_injective = Some(injective);
        out.induced_bijective = Some(injective); // finite-dimensional endomorphism
    }
    out
}

/// A separate, fully supplied finite Gram receipt. It deliberately makes no
/// closed-carrier or global-P/C claim, and cannot accept a missing comparison.
pub fn verify_relation(kernel: &[Vec<Fraction>], terms: &[(usize, Q)]) -> Result<bool, String> {
    let n = kernel.len();
    if kernel.iter().any(|r| r.len() != n) {
        return Err("kernel must be square".into());
    }
    let k = RationalMatrix::from_rows(decode(kernel)?).map_err(|_| "ragged kernel")?;
    if psd_factor(&k).is_none() {
        return Err("requires a symmetric PSD Gram matrix".into());
    }
    let a = consolidate(n, terms)?;
    Ok(k.matvec(&a).unwrap().iter().all(Zero::is_zero))
}
