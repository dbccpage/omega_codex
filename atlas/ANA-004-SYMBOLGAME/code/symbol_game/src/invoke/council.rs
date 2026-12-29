//! OEGOV003 council decision actions. AuthorityEffect: None.
//!
//! `council_standard_decision` decides `standard-proposal-v1` and lists the pivotal
//! seats; `council_decision_defend` applies the decision defenses and, given a current
//! evidence basis, the staleness re-check. Both are thin: decoding, deciding and
//! encoding live in `contracts::council_decision_wire`, which the frozen Python
//! capture holds to the retired Python rule. A refusal of the rule is a decided result
//! (`{"error": {"code"}}` inside `result`), not a transport failure.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if !req.payload.is_object() {
        return outcome_err(action, "payload must be a JSON object");
    }
    match action {
        "council_standard_decision" => outcome_ok(
            action,
            contracts::council_decision_wire::evaluate_decision(&req.payload),
        ),
        "council_decision_defend" => outcome_ok(
            action,
            contracts::council_decision_wire::evaluate_defense(&req.payload),
        ),
        other => outcome_err(action, format!("unsupported runtime action: {other}")),
    }
}
