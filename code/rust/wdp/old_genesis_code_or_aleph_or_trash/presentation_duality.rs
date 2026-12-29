//! One Lipschitz inequality on exact values.
//!
//! Port of `code/python/src/wdp/genesis_bridges/presentation_duality.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! Checks a single instance `|c1 - c2| <= L * d`. Like the Python it does not
//! require `L >= 0` or `d >= 0`, and it checks no extension statement.

use num_rational::BigRational;
use num_traits::Signed;

use super::core::{refuse, Outcome, RefusalCode};

/// Accepts iff `|c1 - c2| <= l_const * dist`.
pub fn character_lipschitz_bound(
    c1: &BigRational,
    c2: &BigRational,
    l_const: &BigRational,
    dist: &BigRational,
) -> Outcome<bool> {
    let diff = (c1 - c2).abs();
    let bound = l_const * dist;
    if diff > bound {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("Lipschitz bound violated: {diff} > {bound}"),
        );
    }
    Ok(true)
}
