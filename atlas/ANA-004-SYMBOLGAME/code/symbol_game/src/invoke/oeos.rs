//! OEOS harness-event chain verification. AuthorityEffect: None.
//!
//! `oeos_verify_event_chain` replays a task's harness-event chain against the
//! eleven-state lifecycle in `task_harness::harness_event_v1`, the one
//! owner of `omega.oeos.harness-event.v1`. A refusal of the chain is a decided
//! result (`{"error": {"code", "message", "index"}}` inside `result`), not a
//! transport failure.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if !req.payload.is_object() {
        return outcome_err(action, "payload must be a JSON object");
    }
    match action {
        "oeos_verify_event_chain" => outcome_ok(
            action,
            task_harness::harness_event_v1::verify_wire(&req.payload),
        ),
        other => outcome_err(action, format!("unsupported runtime action: {other}")),
    }
}
