//! Tree-cochain repair and PFP retraction evidence through the runtime seam.
//! AuthorityEffect: None.
//!
//! Each action hands its payload to `homology::tree_cochain_wire::answer`
//! unchanged. A refusal is a failed outcome whose error reads `CODE: message`;
//! no answer creates execution authority.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    match homology::tree_cochain_wire::answer(action, &req.payload) {
        Ok(value) => outcome_ok(action, value),
        Err(refusal) => outcome_err(action, refusal.to_string()),
    }
}
