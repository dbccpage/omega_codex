//! Index-difference operator on an exact vector, and a strict-monotonicity
//! check of an arity cost.
//!
//! Port of `code/python/src/wdp/genesis_bridges/scale_factor_operators.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! What is checked:
//! - [`scale_factor_difference`] returns `f[iota[k]] - f[sigma[k]]` for each `k`.
//! - [`verify_arity_cost_uniqueness`] checks `phi(1) < phi(2) < ... < phi(max_k)`
//!   and reports the arity of least cost. Once the costs are strictly
//!   increasing, the least cost is at arity 1 and is unique, so the report
//!   restates that; it says nothing about arities above `max_k`. The Python
//!   report also carried the label `"UNARY_MARK_(2,1)"`, a fixed string not
//!   derived from the costs; it is dropped and the computed arity is returned.

use num_rational::BigRational;

use super::core::{refuse, Outcome, RefusalCode};

/// Returns `(f[iota[k]] - f[sigma[k]])_k`. Refuses mismatched lengths and any
/// index outside `0..f.len()` (negative indices included).
pub fn scale_factor_difference(
    f: &[BigRational],
    iota: &[i64],
    sigma: &[i64],
) -> Outcome<Vec<BigRational>> {
    if iota.len() != sigma.len() {
        return refuse(
            RefusalCode::InvalidInput,
            "iota and sigma maps must have matching length",
        );
    }
    let n = f.len();
    let in_range = |i: i64| usize::try_from(i).ok().filter(|&u| u < n);
    let mut diff = Vec::with_capacity(iota.len());
    for (&i_k, &s_k) in iota.iter().zip(sigma) {
        match (in_range(i_k), in_range(s_k)) {
            (Some(i), Some(s)) => diff.push(&f[i] - &f[s]),
            _ => {
                return refuse(
                    RefusalCode::InvalidInput,
                    format!("Index out of range for f (len={n}): {i_k}, {s_k}"),
                )
            }
        }
    }
    Ok(diff)
}

/// Costs `phi(1..=max_k)` and the arity of least cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArityUniquenessReport {
    /// Arity (1-based) of the first least cost.
    pub selected_arity: u64,
    /// Whether the least cost occurs once.
    pub is_unique: bool,
    pub costs: Vec<BigRational>,
}

/// Refuses `max_k < 2` (`InvalidInput`) and costs that are not strictly
/// increasing (`CertificateMismatch`).
pub fn verify_arity_cost_uniqueness(
    phi: impl Fn(u64) -> BigRational,
    max_k: i64,
) -> Outcome<ArityUniquenessReport> {
    if max_k < 2 {
        return refuse(RefusalCode::InvalidInput, "max_k must be at least 2");
    }
    let costs: Vec<BigRational> = (1..=max_k as u64).map(phi).collect();
    if !costs.windows(2).all(|w| w[0] < w[1]) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Cost function is not strictly increasing",
        );
    }
    let min = costs.iter().min().expect("max_k >= 2");
    let min_idx = costs.iter().position(|c| c == min).expect("min is present");
    let is_unique = costs.iter().filter(|c| *c == min).count() == 1;
    Ok(ArityUniquenessReport {
        selected_arity: min_idx as u64 + 1,
        is_unique,
        costs,
    })
}
