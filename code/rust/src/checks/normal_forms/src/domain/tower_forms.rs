//! Exact MSS-N tower normal forms: TBNF, DBCNF, ZFNF and DHNF.
//!
//! Ports `normal_forms/domain/tower_forms.py`. The Python `verify_zfnf` takes
//! its optional arguments positionally or by keyword; here they are the fields
//! of [`ZfnfOptions`], so the Python `TypeError` paths for bad argument lists
//! have no counterpart.

use std::collections::{BTreeMap, BTreeSet};

use num_rational::BigRational;
use num_traits::Zero;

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
    /// Primal objective.
    pub primal_obj: BigRational,
    /// Dual objective.
    pub dual_obj: BigRational,
    /// `dual_obj - primal_obj`.
    pub duality_gap: BigRational,
    /// Primal feasibility as decided.
    pub primal_feasible: bool,
    /// Dual feasibility as decided.
    pub dual_feasible: bool,
}

/// Optional inputs to [`verify_zfnf`] (the Python `A`, `b`, `c` are `matrix`, `bounds`, `objective`).
#[derive(Debug, Clone, Default)]
pub struct ZfnfOptions {
    /// Primal solution vector.
    pub primal_sol: Option<Vec<Scalar>>,
    /// Dual solution vector.
    pub dual_sol: Option<Vec<Scalar>>,
    /// Constraint matrix `A` (not screened for floats, as in the source).
    pub matrix: Option<Vec<Vec<Scalar>>>,
    /// Right-hand side `b`.
    pub bounds: Option<Vec<Scalar>>,
    /// Objective `c`.
    pub objective: Option<Vec<Scalar>>,
    /// Declared primal feasibility.
    pub primal_feasible: Option<bool>,
    /// Declared dual feasibility.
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

fn rationals(values: &[Scalar]) -> DomainResult<Vec<BigRational>> {
    values.iter().map(Scalar::to_rational).collect()
}

fn index_error() -> DomainError {
    DomainError::index("list index out of range")
}

fn is_primal_solution_feasible(
    solution: &[Scalar],
    matrix: Option<&Vec<Vec<Scalar>>>,
    bounds: Option<&Vec<Scalar>>,
) -> DomainResult<bool> {
    let values = rationals(solution)?;
    if values.iter().any(|v| v < &BigRational::zero()) {
        return Ok(false);
    }
    let (matrix, bounds) = match (matrix, bounds) {
        (Some(m), Some(b)) => (m, b),
        _ => return Ok(true),
    };
    let expected = rationals(bounds)?;
    for (row_index, row) in matrix.iter().enumerate() {
        let mut total = BigRational::zero();
        for (index, value) in row.iter().enumerate() {
            total += value.to_rational()? * values.get(index).ok_or_else(index_error)?;
        }
        if &total != expected.get(row_index).ok_or_else(index_error)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_dual_solution_feasible(
    solution: &[Scalar],
    matrix: &[Vec<Scalar>],
    objective: &[Scalar],
) -> DomainResult<bool> {
    let values = rationals(solution)?;
    let expected = rationals(objective)?;
    for (column, want) in expected.iter().enumerate() {
        let mut total = BigRational::zero();
        for (row, line) in matrix.iter().enumerate() {
            let entry = line.get(column).ok_or_else(index_error)?.to_rational()?;
            total += entry * values.get(row).ok_or_else(index_error)?;
        }
        if &total < want {
            return Ok(false);
        }
    }
    Ok(true)
}

/// ZFNF: refuse floats, check primal and dual feasibility, require `dual >= primal`, detect a zero gap.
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
    let p = primal_obj.to_rational()?;
    let d = dual_obj.to_rational()?;
    let gap = &d - &p;

    let mut primal_ok = options.primal_feasible.unwrap_or(true);
    let mut dual_ok = options.dual_feasible.unwrap_or(true);
    if let Some(sol) = &options.primal_sol {
        primal_ok = primal_ok
            && is_primal_solution_feasible(sol, options.matrix.as_ref(), options.bounds.as_ref())?;
    }
    if let (Some(sol), Some(matrix), Some(objective)) = (&options.dual_sol, &options.matrix, &options.objective) {
        dual_ok = dual_ok && is_dual_solution_feasible(sol, matrix, objective)?;
    }
    let result = |terminal: &str, pf: bool, df: bool| ZfnfResult {
        terminal: terminal.to_string(),
        primal_obj: p.clone(),
        dual_obj: d.clone(),
        duality_gap: gap.clone(),
        primal_feasible: pf,
        dual_feasible: df,
    };
    if !primal_ok {
        return Ok(result("InfeasiblePrimalViolationRefusal", false, dual_ok));
    }
    if !dual_ok || gap < BigRational::zero() {
        return Ok(result("InfeasibleDualViolationRefusal", primal_ok, false));
    }
    if gap.is_zero() {
        return Ok(result("CertifiedOptimalZeroGap", true, true));
    }
    Ok(result("SuboptimalPositiveGap", true, true))
}

/// Verdict from the discrete Hodge normal form decomposition checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DhnfResult {
    /// Terminal route name.
    pub terminal: String,
    /// `c == d0(p) + h + d1*(q)` held.
    pub exact_reconstructed: bool,
    /// The three components are pairwise orthogonal.
    pub orthogonal: bool,
    /// The harmonic part is zero.
    pub harmonic_zero: bool,
}

/// A 1-cochain keyed by oriented arrow `(u, v)`.
pub type ArrowCochain = BTreeMap<(i64, i64), BigRational>;

/// DHNF: check reconstruction, pairwise orthogonality, and whether the harmonic part vanishes.
pub fn verify_dhnf(
    c: &ArrowCochain,
    d0_p: &ArrowCochain,
    h: &ArrowCochain,
    d1_star_q: &ArrowCochain,
    allow_harmonic: bool,
) -> DhnfResult {
    let zero = BigRational::zero();
    let keys: BTreeSet<(i64, i64)> =
        c.keys().chain(d0_p.keys()).chain(h.keys()).chain(d1_star_q.keys()).copied().collect();
    let get = |m: &ArrowCochain, k: &(i64, i64)| m.get(k).cloned().unwrap_or_else(BigRational::zero);
    let out = |terminal: &str, a: bool, b: bool, z: bool| DhnfResult {
        terminal: terminal.to_string(),
        exact_reconstructed: a,
        orthogonal: b,
        harmonic_zero: z,
    };
    for k in &keys {
        if get(c, k) != get(d0_p, k) + get(h, k) + get(d1_star_q, k) {
            return out("RoundingDriftRefusal", false, false, false);
        }
    }
    let dot = |a: &ArrowCochain, b: &ArrowCochain| {
        keys.iter().fold(BigRational::zero(), |acc, k| acc + get(a, k) * get(b, k))
    };
    if !dot(d0_p, h).is_zero() || !dot(h, d1_star_q).is_zero() || !dot(d0_p, d1_star_q).is_zero() {
        return out("RoundingDriftRefusal", true, false, false);
    }
    let h_is_zero = h.values().all(|v| v == &zero);
    if h_is_zero && d1_star_q.values().all(|v| v == &zero) {
        return out("HodgeDecomposedExact", true, true, true);
    }
    if !h_is_zero {
        if allow_harmonic {
            return out("HodgeDecomposedWithHarmonic", true, true, false);
        }
        return out("HarmonicObstructionDetected", true, true, false);
    }
    out("HodgeDecomposedExact", true, true, false)
}
