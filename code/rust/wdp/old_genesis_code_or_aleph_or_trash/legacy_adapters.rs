//! Whether a list of integers sums to zero.
//!
//! Port of `code/python/src/wdp/genesis_bridges/legacy_adapters.py`
//! (omega_codex 7871113). No legacy code reused: anomalon cdbd787a9f
//! `omega_wdp/src/legacy_observer_adapters.rs` has the CH10 adapters this name
//! refers to; nothing of them is modelled here.

use num_bigint::BigInt;
use num_traits::Zero;

/// `sum(packets) == 0`. The Python name is kept.
pub fn repair_invariance_annihilation(packets: &[BigInt]) -> bool {
    packets.iter().sum::<BigInt>().is_zero()
}
