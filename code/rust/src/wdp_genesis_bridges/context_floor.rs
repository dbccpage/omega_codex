//! Selection of the entries of a tuple marked by a boolean mask.
//!
//! Port of `code/python/src/wdp/genesis_bridges/context_floor.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! The Python compared mask entries with `1` and silently skipped any other
//! value; a `bool` mask removes that case.

use super::core::{refuse, Outcome, RefusalCode};

/// `[values[i] for i where mask[i]]`; refuses a length mismatch.
pub fn mask_plugs_to_tuple<T: Clone>(mask: &[bool], values: &[T]) -> Outcome<Vec<T>> {
    if mask.len() != values.len() {
        return refuse(
            RefusalCode::InvalidInput,
            "Mask and values dimension mismatch",
        );
    }
    Ok(values
        .iter()
        .zip(mask)
        .filter(|(_, &m)| m)
        .map(|(v, _)| v.clone())
        .collect())
}
