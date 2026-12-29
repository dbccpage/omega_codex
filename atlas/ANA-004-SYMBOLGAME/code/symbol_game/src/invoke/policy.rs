//! Local-CI gate evaluation through the runtime seam. AuthorityEffect: None.
//!
//! `local_ci_gate_evaluate` takes `{"request": "<canonical JSON text>"}`, an
//! `omega.policy.local_ci_gate_request.v1` request exactly as the Python local
//! CI serializes it, and answers the `omega.policy.local_ci_gate_receipt.v1`
//! receipt that `policy::local_ci_gates` writes. The request travels as
//! text so its bytes reach the bounded JSON admission screen unchanged. A refused or failed gate
//! set is a decided result (`status` REFUSAL or FAIL inside `result`), not a
//! transport failure; the receipt never creates execution authority.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if action != "local_ci_gate_evaluate" {
        return outcome_err(action, format!("unsupported runtime action: {action}"));
    }
    let Some(text) = req.payload.get("request").and_then(Value::as_str) else {
        return outcome_err(action, "payload.request must be the request text");
    };
    let receipt = policy::local_ci_gates::evaluate_bytes(text.as_bytes());
    let bytes = match policy::local_ci_gates::receipt_bytes(&receipt) {
        Ok(b) => b,
        Err(e) => return outcome_err(action, format!("LOCAL_CI_RECEIPT_ENCODING: {e}")),
    };
    match serde_json::from_slice::<Value>(&bytes) {
        Ok(v) => outcome_ok(action, v),
        Err(e) => outcome_err(action, format!("LOCAL_CI_RECEIPT_ENCODING: {e}")),
    }
}
