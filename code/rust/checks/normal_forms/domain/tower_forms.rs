//! Exact MSS-N tower normal forms: TBNF, DBCNF, ZFNF and DHNF.
//!
//! Ports `normal_forms/domain/tower_forms.py`. The Python `verify_zfnf` takes
//! its optional arguments positionally or by keyword; here they are the fields
//! of [`ZfnfOptions`], so the Python `TypeError` paths for bad argument lists
//! have no counterpart.

use std::collections::{BTreeMap, BTreeSet};

use num_rational::BigRational;
use num_traits::{Signed, Zero};

use super::error::{DomainError, DomainResult};
use super::scalar::Scalar;
use super::tower::golden_corpus::in_gamma_38;
use super::tower::parser::parse_packet;
use super::pyfmt;

/// TBNF: every character in Gamma38 and the text prefix-decodes as one packet.
pub fn check_tbnf(wire_string: &str) -> (bool, Option<String>) {
    for (idx, ch) in wire_string.chars().enumerate() {
        if !in_gamma_38(ch) {
            return (
                false,
                Some(format!(
                    "Character {} at position {idx} outside Gamma38",
                    pyfmt::repr_str(&ch.to_string())
                )),
            );
        }
    }
    match parse_packet(wire_string) {
        Ok(_) => (true, None),
        Err(e) => (false, Some(format!("Parsing failure under TBNF: {e}"))),
    }
}

/// DBCNF: the lexicographically least cyclic shift of a sequence.
pub fn canonicalize_dbcnf<T: Ord + Clone>(seq: &[T]) -> Vec<T> {
    if seq.is_empty() {
        return Vec::new();
    }
    let mut best: Vec<T> = seq.to_vec();
    for shift in 1..seq.len() {
        let rotated: Vec<T> = seq[shift..].iter().chain(seq[..shift].iter()).cloned().collect();
        if rotated < best {
            best = rotated;
        }
    }
    best
}

/// True when the sequence already is its least cyclic shift.
pub fn is_dbcnf<T: Ord + Clone>(seq: &[T]) -> bool {
    seq == canonicalize_dbcnf(seq).as_slice()
}

/// Verdict from the zero-float rational normal form checker.
#[derive(Debug, Clone, PartialEq)]
pub struct ZfnfResult {
    /// Terminal route name.
    pub terminal: String,
    /// Recomputed c^T x.
    pub primal_obj: BigRational,
    /// Recomputed b^T y.
    pub dual_obj: BigRational,
    /// `primal_obj - dual_obj` under the minimization-primal convention.
    pub duality_gap: BigRational,
    /// Primal feasibility as decided.
    pub primal_feasible: bool,
    /// Dual feasibility as decided.
    pub dual_feasible: bool,
}

/// Certificate inputs for [`verify_zfnf`]. A, b, c, x and y are required during verification.
#[derive(Debug, Clone, Default)]
pub struct ZfnfOptions {
    /// Primal solution vector.
    pub primal_sol: Option<Vec<Scalar>>,
    /// Dual solution vector.
    pub dual_sol: Option<Vec<Scalar>>,
    /// Exact rational constraint matrix `A`.
    pub matrix: Option<Vec<Vec<Scalar>>>,
    /// Right-hand side `b`.
    pub bounds: Option<Vec<Scalar>>,
    /// Objective `c`.
    pub objective: Option<Vec<Scalar>>,
    /// Optional primal feasibility assertion, checked against the candidate.
    pub primal_feasible: Option<bool>,
    /// Optional dual feasibility assertion, checked against the candidate.
    pub dual_feasible: Option<bool>,
}

fn reject_float_contamination(values: &[&[Scalar]]) -> DomainResult<()> {
    if values.iter().any(|group| group.iter().any(Scalar::is_float)) {
        return Err(DomainError::value(
            "FloatContaminationRefusal: floating-point type in Zero-Float pipeline",
        ));
    }
    Ok(())
}

fn checked_rational(value: &Scalar) -> DomainResult<BigRational> {
    let rational = value.to_rational()?;
    if !rational.denom().is_positive() {
        return Err(DomainError::value(
            "InvalidRationalRefusal: rationals must be reduced with positive denominators",
        ));
    }
    let reduced = BigRational::new(rational.numer().clone(), rational.denom().clone());
    if reduced.numer() != rational.numer() || reduced.denom() != rational.denom() {
        return Err(DomainError::value(
            "InvalidRationalRefusal: rationals must be reduced with positive denominators",
        ));
    }
    Ok(rational)
}

fn rationals(values: &[Scalar]) -> DomainResult<Vec<BigRational>> {
    values.iter().map(checked_rational).collect()
}

fn dot_product(left: &[BigRational], right: &[BigRational]) -> BigRational {
    left.iter().zip(right).map(|(a, b)| a * b).sum()
}

fn is_primal_solution_feasible(
    solution: &[BigRational],
    matrix: &[Vec<BigRational>],
    bounds: &[BigRational],
) -> bool {
    solution.iter().all(|value| !value.is_negative())
        && matrix.iter().zip(bounds).all(|(row, bound)| dot_product(row, solution) >= *bound)
}

fn is_dual_solution_feasible(
    solution: &[BigRational],
    matrix: &[Vec<BigRational>],
    objective: &[BigRational],
) -> bool {
    solution.iter().all(|value| !value.is_negative())
        && objective.iter().enumerate().all(|(column, cost)| {
            let total: BigRational = matrix.iter().zip(solution).map(|(row, value)| &row[column] * value).sum();
            total <= *cost
        })
}

/// Check an exact rational minimization-primal / maximization-dual certificate.
///
/// Requires A, b, c, x and y. Checks Ax >= b, x >= 0, A^T y <= c and y >= 0,
/// then recomputes P = c^T x, D = b^T y and the gap P - D.
/// Optional feasibility declarations are checked against the computed results.
pub fn verify_zfnf(primal_obj: &Scalar, dual_obj: &Scalar, options: &ZfnfOptions) -> DomainResult<ZfnfResult> {
    let empty: Vec<Scalar> = Vec::new();
    reject_float_contamination(&[
        std::slice::from_ref(primal_obj),
        std::slice::from_ref(dual_obj),
        options.primal_sol.as_ref().unwrap_or(&empty),
        options.dual_sol.as_ref().unwrap_or(&empty),
        options.bounds.as_ref().unwrap_or(&empty),
        options.objective.as_ref().unwrap_or(&empty),
    ])?;
    for row in options.matrix.iter().flatten() {
        reject_float_contamination(&[row])?;
    }
    let claimed_primal = checked_rational(primal_obj)?;
    let claimed_dual = checked_rational(dual_obj)?;
    let (matrix, bounds, objective, primal, dual) = match (
        options.matrix.as_ref(),
        options.bounds.as_ref(),
        options.objective.as_ref(),
        options.primal_sol.as_ref(),
        options.dual_sol.as_ref(),
    ) {
        (Some(matrix), Some(bounds), Some(objective), Some(primal), Some(dual)) => {
            (matrix, bounds, objective, primal, dual)
        }
        _ => {
            return Err(DomainError::value(
                "MissingFeasibilityWitnessRefusal: A, b, c, x and y must all be supplied",
            ));
        }
    };
    let rows = bounds.len();
    let columns = objective.len();
    if matrix.len() != rows
        || dual.len() != rows
        || primal.len() != columns
        || matrix.iter().any(|row| row.len() != columns)
    {
        return Err(DomainError::value(
            "DimensionMismatchRefusal: require A of size m by n, b and y of length m, c and x of length n",
        ));
    }

    let matrix: Vec<Vec<BigRational>> = matrix.iter().map(|row| rationals(row)).collect::<DomainResult<_>>()?;
    let bounds = rationals(bounds)?;
    let objective = rationals(objective)?;
    let primal = rationals(primal)?;
    let dual = rationals(dual)?;
    let primal_ok = is_primal_solution_feasible(&primal, &matrix, &bounds);
    let dual_ok = is_dual_solution_feasible(&dual, &matrix, &objective);
    let p = dot_product(&objective, &primal);
    let d = dot_product(&bounds, &dual);
    let gap = &p - &d;
    if options.primal_feasible.is_some_and(|declared| declared != primal_ok)
        || options.dual_feasible.is_some_and(|declared| declared != dual_ok)
    {
        return Err(DomainError::value(
            "FeasibilityDeclarationMismatchRefusal: declarations disagree with checked candidates",
        ));
    }
    if claimed_primal != p || claimed_dual != d {
        return Err(DomainError::value(format!(
            "ObjectiveMismatchRefusal: declared ({claimed_primal}, {claimed_dual}), recomputed ({p}, {d})"
        )));
    }
    let result = |terminal: &str| ZfnfResult {
        terminal: terminal.to_string(),
        primal_obj: p.clone(),
        dual_obj: d.clone(),
        duality_gap: gap.clone(),
        primal_feasible: primal_ok,
        dual_feasible: dual_ok,
    };
    if !primal_ok {
        return Ok(result("InfeasiblePrimalViolationRefusal"));
    }
    if !dual_ok {
        return Ok(result("InfeasibleDualViolationRefusal"));
    }
    if gap.is_negative() {
        return Err(DomainError::value(
            "WeakDualityViolationRefusal: checked feasible candidates have negative P - D",
        ));
    }
    if gap.is_zero() {
        return Ok(result("CertifiedOptimalZeroGap"));
    }
    Ok(result("SuboptimalPositiveGap"))
}


/// Result of coordinate checks on a caller-supplied DHNF split.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DhnfResult {
    /// Supplied-split consistency or the failed check or policy.
    pub terminal: String,
    /// `c` equals the sum of the three supplied component vectors.
    pub exact_reconstructed: bool,
    /// The pairwise coordinate dot-product check passed.
    pub orthogonal: bool,
    /// The supplied `h` vector is zero, including implicit sparse zeros.
    pub harmonic_zero: bool,
}

/// A 1-cochain keyed by oriented arrow `(u, v)`.
pub type ArrowCochain = BTreeMap<(i64, i64), BigRational>;

/// Check a supplied split by exact reconstruction and coordinate dot products.
///
/// Full Hodge certification requires `d0`, `d1`, declared compatible inner
/// products and subspace membership evidence. `allow_harmonic` is the policy
/// for a consistent split containing a nonzero supplied `h`.
pub fn verify_dhnf(
    c: &ArrowCochain,
    d0_p: &ArrowCochain,
    h: &ArrowCochain,
    d1_star_q: &ArrowCochain,
    allow_harmonic: bool,
) -> DhnfResult {
    let keys: BTreeSet<(i64, i64)> =
        c.keys().chain(d0_p.keys()).chain(h.keys()).chain(d1_star_q.keys()).copied().collect();
    let get = |m: &ArrowCochain, k: &(i64, i64)| m.get(k).cloned().unwrap_or_else(BigRational::zero);
    let h_is_zero = h.values().all(Zero::is_zero);
    let out = |terminal: &str, reconstructed: bool, orthogonal: bool| DhnfResult {
        terminal: terminal.to_string(),
        exact_reconstructed: reconstructed,
        orthogonal,
        harmonic_zero: h_is_zero,
    };
    for k in &keys {
        if get(c, k) != get(d0_p, k) + get(h, k) + get(d1_star_q, k) {
            return out("SplitReconstructionRefusal", false, false);
        }
    }
    let dot = |a: &ArrowCochain, b: &ArrowCochain| {
        keys.iter().fold(BigRational::zero(), |acc, k| acc + get(a, k) * get(b, k))
    };
    if !dot(d0_p, h).is_zero() || !dot(h, d1_star_q).is_zero() || !dot(d0_p, d1_star_q).is_zero() {
        return out("SplitOrthogonalityRefusal", true, false);
    }
    if !h_is_zero && !allow_harmonic {
        return out("HarmonicPolicyRefusal", true, true);
    }
    out("SuppliedSplitConsistent", true, true)
}
