//! Chapter 16: the obstruction to a function descending through a quotient map, and
//! the retraction condition r ∘ i = id.
//!
//! Port of `ch16_spatial_curvature.py` (reconstructed from the Python). The unused
//! `presentations` argument is dropped. `normalized_chain_contraction_check` checks
//! only r i = I for the given matrices; it does not construct or check a homotopy, so
//! it is not a full chain-contraction check.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use num_traits::{One, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rint, Outcome, Rat, Value};
use crate::wdp::linalg::matmul;

/// (descends, obstructions) where obstructions are pairs x before y in `states` with
/// q(x) = q(y) and target(x) != target(y). Refuses a state missing from q or target.
pub fn function_descends_obstruction<P: PartialEq, T: PartialEq>(
    states: &[i64],
    q: &BTreeMap<i64, P>,
    target: &BTreeMap<i64, T>,
) -> Outcome<(bool, BTreeSet<(i64, i64)>)> {
    let look = |s: i64| -> Outcome<(&P, &T)> {
        Ok((
            q.get(&s).ok_or_else(|| invalid(format!("State {s} missing from q")))?,
            target
                .get(&s)
                .ok_or_else(|| invalid(format!("State {s} missing from target")))?,
        ))
    };
    let mut obs = BTreeSet::new();
    for (i, &x) in states.iter().enumerate() {
        for &y in &states[i + 1..] {
            let ((qx, tx), (qy, ty)) = (look(x)?, look(y)?);
            if qx == qy && tx != ty {
                obs.insert((x, y));
            }
        }
    }
    Ok((obs.is_empty(), obs))
}

/// With inclusion i (large x small) and retraction r (small x large), whether r i = I.
/// Returns false on empty or mis-shaped inputs.
pub fn normalized_chain_contraction_check(inclusion: &[Vec<Rat>], retraction: &[Vec<Rat>]) -> bool {
    let (small, large) = (retraction.len(), inclusion.len());
    if small == 0 || large == 0 {
        return false;
    }
    if inclusion.iter().any(|r| r.len() != small) || retraction.iter().any(|r| r.len() != large) {
        return false;
    }
    let ri = matmul(retraction, inclusion);
    (0..small).all(|a| {
        (0..small).all(|b| {
            if a == b {
                ri[a][b].is_one()
            } else {
                ri[a][b].is_zero()
            }
        })
    })
}

/// A fiber-constant target descends; a fiber-varying one yields (0, 1); i = (1, 0)^T,
/// r = (1, 0) satisfy r i = 1.
pub fn evaluate_ch16() -> Outcome<ChapterReport> {
    let q: BTreeMap<i64, &str> = [(0, "p0"), (1, "p0"), (2, "p1"), (3, "p1")].into_iter().collect();
    let good: BTreeMap<i64, i64> = [(0, 10), (1, 10), (2, 20), (3, 20)].into_iter().collect();
    let (d1, o1) = function_descends_obstruction(&[0, 1, 2, 3], &q, &good)?;
    if !d1 || !o1.is_empty() {
        return Err(mismatch("Fiber-constant target falsely failed descent"));
    }
    let bad: BTreeMap<i64, i64> = [(0, 10), (1, 99), (2, 20), (3, 20)].into_iter().collect();
    let (d2, o2) = function_descends_obstruction(&[0, 1, 2, 3], &q, &bad)?;
    if d2 || !o2.contains(&(0, 1)) {
        return Err(mismatch("Fiber-varying target was erroneously claimed to descend"));
    }
    let inc = vec![vec![rint(1)], vec![rint(0)]];
    let ret = vec![vec![rint(1), rint(0)]];
    if !normalized_chain_contraction_check(&inc, &ret) {
        return Err(mismatch("Chain contraction retraction condition failed"));
    }
    Ok(report([
        ("chapter", Value::from(16i64)),
        ("fiber_constant_descends", Value::from(true)),
        ("fiber_varying_obstructed", Value::from(true)),
        ("retraction_condition_verified", Value::from(true)),
    ]))
}
