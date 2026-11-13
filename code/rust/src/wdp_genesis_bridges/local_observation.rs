//! Whether an observation map identifies two distinct states.
//!
//! Port of `code/python/src/wdp/genesis_bridges/local_observation.py`
//! (omega_codex 7871113). No legacy code reused.

use super::core::{refuse, Outcome, RefusalCode};

/// Refuses equal states (`InvalidInput`) and distinct observations
/// (`NotRetained`); accepts iff `s1 != s2` and `obs(s1) == obs(s2)`.
pub fn blind_observer_collision<S: PartialEq, O: PartialEq>(
    obs: impl Fn(&S) -> O,
    distinct_states: (&S, &S),
) -> Outcome<bool> {
    let (s1, s2) = distinct_states;
    if s1 == s2 {
        return refuse(RefusalCode::InvalidInput, "States must be distinct");
    }
    if obs(s1) != obs(s2) {
        return refuse(
            RefusalCode::NotRetained,
            "States did not collide under blind observation",
        );
    }
    Ok(true)
}
