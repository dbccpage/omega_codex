//! Membership of every schedule step in a declared set.
//!
//! Port of `code/python/src/wdp/genesis_bridges/schedule_topology.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! Despite the name, no prefix structure is checked: each step is looked up on
//! its own.

use super::core::{refuse, Outcome, RefusalCode};

/// Refuses (`NotRetained`) the first step not in `safe_prefixes`.
pub fn prefix_safe_schedule(schedule: &[&str], safe_prefixes: &[&str]) -> Outcome<bool> {
    if let Some(s) = schedule.iter().find(|s| !safe_prefixes.contains(s)) {
        return refuse(
            RefusalCode::NotRetained,
            format!("Schedule step {s} not in safe prefixes"),
        );
    }
    Ok(true)
}
