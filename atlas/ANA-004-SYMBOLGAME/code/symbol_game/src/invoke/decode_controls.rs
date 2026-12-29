//! C005 decode-control checks through the runtime seam. AuthorityEffect: None.
//!
//! `c005_verify_consistency`, `c005_verify_cycle_repair` and `c005_validate_schema`
//! decode a tagged value tree and answer the check outcome that
//! `certifiers::c005_decode_checks` decides. A refused certificate or answer
//! is a decided result inside `result`; only an undecodable payload is an error.

use super::*;
use certifiers::c005_decode_checks as c005;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if !req.payload.is_object() {
        return outcome_err(action, "C005_INPUT_INVALID: payload must be a JSON object");
    }
    let decided = match action {
        "c005_verify_consistency" => c005::evaluate_consistency(&req.payload),
        "c005_verify_cycle_repair" => c005::evaluate_cycle_repair(&req.payload),
        "c005_validate_schema" => c005::evaluate_schema(&req.payload),
        other => return outcome_err(action, format!("unsupported runtime action: {other}")),
    };
    match decided {
        Ok(result) => outcome_ok(action, result),
        Err(error) => outcome_err(action, error),
    }
}
