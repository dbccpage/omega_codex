//! Whether `f` is constant on each fiber of `r` over a finite domain.
//!
//! Port of `code/python/src/wdp/genesis_bridges/proposal_admission.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! On a finite domain this is the condition for `f` to factor through `r`
//! there; the factoring map itself is not built.

use std::collections::BTreeMap;
use std::fmt::Debug;

use super::core::{refuse, Outcome, RefusalCode};

/// Refuses at the first `x` whose `f(x)` differs from an earlier value on the
/// same `r`-fiber.
pub fn factorization_iff_fiber_constancy<X, R: Ord + Debug, F: PartialEq>(
    f: impl Fn(&X) -> F,
    r: impl Fn(&X) -> R,
    domain: &[X],
) -> Outcome<bool> {
    let mut fiber: BTreeMap<R, F> = BTreeMap::new();
    for x in domain {
        let (rx, fx) = (r(x), f(x));
        match fiber.get(&rx) {
            Some(prev) if *prev != fx => {
                return refuse(
                    RefusalCode::CertificateMismatch,
                    format!("Function f not constant on fiber r={rx:?}"),
                )
            }
            Some(_) => {}
            None => {
                fiber.insert(rx, fx);
            }
        }
    }
    Ok(true)
}
