//! Chapter 8: normalizing finite weights and pushing a finite measure forward.
//!
//! Port of `ch08_multiplicity_weight.py` (reconstructed from the Python).
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, rint, Outcome, Rat, Value};

/// m_i / sum m for a non-empty list of nonnegative masses with positive total.
pub fn normalize_finite_weights(masses: &[Rat]) -> Outcome<Vec<Rat>> {
    if masses.is_empty() {
        return Err(invalid("Mass sequence must be non-empty"));
    }
    if masses.iter().any(|m| m.is_negative()) {
        return Err(invalid("Masses must be non-negative"));
    }
    let total = masses.iter().fold(Rat::zero(), |a, m| a + m);
    if total.is_zero() {
        return Err(invalid(
            "Total mass must be strictly positive for normalization",
        ));
    }
    Ok(masses.iter().map(|m| m / &total).collect())
}

/// nu(B) = mu(f^{-1}(B)); refuses an atom with no image.
pub fn pushforward_measure(
    atom_masses: &BTreeMap<String, Rat>,
    map_fn: &BTreeMap<String, String>,
) -> Outcome<BTreeMap<String, Rat>> {
    let mut out: BTreeMap<String, Rat> = BTreeMap::new();
    for (atom, mass) in atom_masses {
        let target = map_fn
            .get(atom)
            .ok_or_else(|| invalid(format!("Atom '{atom}' has no image")))?;
        *out.entry(target.clone()).or_insert_with(Rat::zero) += mass;
    }
    Ok(out)
}

/// Normalizes (1, 2, 3, 4) and pushes it forward by index parity: odd 2/5, even 3/5.
pub fn evaluate_ch08() -> Outcome<ChapterReport> {
    let probs = normalize_finite_weights(&[rint(1), rint(2), rint(3), rint(4)])?;
    let total = probs.iter().fold(Rat::zero(), |a, p| a + p);
    if total != Rat::one() {
        return Err(mismatch(format!(
            "Normalized probabilities sum to {total} != 1"
        )));
    }
    let atoms: BTreeMap<String, Rat> = ["x1", "x2", "x3", "x4"]
        .iter()
        .zip(&probs)
        .map(|(k, p)| ((*k).to_owned(), p.clone()))
        .collect();
    let map: BTreeMap<String, String> = [("x1", "odd"), ("x2", "even"), ("x3", "odd"), ("x4", "even")]
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect();
    let nu = pushforward_measure(&atoms, &map)?;
    if nu.get("odd") != Some(&rat(2, 5)) || nu.get("even") != Some(&rat(3, 5)) {
        return Err(mismatch(format!(
            "Pushforward measure mismatch: expected odd=2/5, even=3/5, got {nu:?}"
        )));
    }
    Ok(report([
        ("chapter", Value::from(8i64)),
        ("probabilities_sum_to_one", Value::from(true)),
        ("pushforward_measure_conserved", Value::from(true)),
        ("nu_odd", Value::from(nu["odd"].clone())),
        ("nu_even", Value::from(nu["even"].clone())),
    ]))
}
