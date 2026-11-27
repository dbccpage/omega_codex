//! Non-decreasing check on a sequence of integer counts.
//!
//! Port of `code/python/src/wdp/genesis_bridges/admission_count.py`
//! (omega_codex 7871113). No legacy code reused.

use num_bigint::BigInt;

use super::core::{refuse, Outcome, RefusalCode};

/// Accepts iff `counts[i] <= counts[i + 1]` for every `i`; refuses a decrease
/// with `CertificateMismatch`.
pub fn every_step_mass_monotone(counts: &[BigInt]) -> Outcome<bool> {
    if counts.windows(2).any(|w| w[1] < w[0]) {
        return refuse(RefusalCode::CertificateMismatch, "Mass failed monotonicity");
    }
    Ok(true)
}
