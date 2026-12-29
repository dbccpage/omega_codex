//! Exact sum of rational terms.
//!
//! Port of `code/python/src/wdp/genesis_bridges/source25_transport.py`
//! (omega_codex 7871113). No legacy code reused. The Python name is kept; no
//! Source-25 transport is modelled.

use num_rational::BigRational;
use num_traits::Zero;

/// `sum(terms)`, zero for no terms.
pub fn verify_source25_transport(terms: &[BigRational]) -> BigRational {
    terms.iter().fold(BigRational::zero(), |acc, t| acc + t)
}
