//! Kernel inclusion `ker f ⊆ ker g` on a finite domain.
//!
//! Port of `code/python/src/wdp/genesis_bridges/refinement_factorization.py`
//! (omega_codex 7871113). No legacy code reused.

use std::fmt::Debug;

use super::core::{refuse, Outcome, RefusalCode};

/// Refuses the first pair with `f(x) == f(y)` and `g(x) != g(y)`.
pub fn factorization_requires_kernel<X: Debug, A: PartialEq, B: PartialEq>(
    f: impl Fn(&X) -> A,
    g: impl Fn(&X) -> B,
    domain: &[X],
) -> Outcome<bool> {
    for x in domain {
        for y in domain {
            if f(x) == f(y) && g(x) != g(y) {
                return refuse(
                    RefusalCode::CertificateMismatch,
                    format!("ker(f) does not preserve ker(g) at {x:?}, {y:?}"),
                );
            }
        }
    }
    Ok(true)
}
