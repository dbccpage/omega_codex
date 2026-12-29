//! Legacy PFP immune turn loop through the runtime seam. AuthorityEffect: None.
//!
//! `pfp_immune_turn_loop` takes one request with an `operation` (`danger_gate`,
//! `allostery`, `complement`, `mhc`, `proofread`, `proofread_status`, `turn`) and
//! answers what `epistemic_immune_system::pfp_turn_loop` decides. An input the
//! rule refuses is a decided result (`{"refusal": {"code"}}` inside `result`), not a
//! transport failure.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if action != "pfp_immune_turn_loop" {
        return outcome_err(action, format!("unsupported runtime action: {action}"));
    }
    if !req.payload.is_object() {
        return outcome_err(action, "payload must be a JSON object");
    }
    outcome_ok(
        action,
        epistemic_immune_system::pfp_turn_loop::evaluate(&req.payload),
    )
}
