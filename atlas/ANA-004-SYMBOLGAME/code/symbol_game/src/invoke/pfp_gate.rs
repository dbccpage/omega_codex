//! PFP fail-closed gate through the runtime seam. AuthorityEffect: None.
//!
//! `pfp_fail_closed_gate` takes `{"operation": ..., ...}` with tagged Python
//! values (see `symbol_game_runtime::pfp_gate::pyval`) and answers the
//! gate verdict. A refused candidate is a decided verdict inside `result`; only
//! a malformed request is a transport failure. `pfp_host_stage` takes the
//! host facts of stage 1, 8 or 9 and answers that stage's rule.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let answer = match action {
        "pfp_fail_closed_gate" => symbol_game_runtime::pfp_gate::execute(&req.payload),
        "pfp_host_stage" => symbol_game_runtime::pfp_gate::host_stages::execute(&req.payload),
        _ => return outcome_err(action, format!("unsupported runtime action: {action}")),
    };
    match answer {
        Ok(value) => outcome_ok(action, value),
        Err(error) => outcome_err(action, error),
    }
}
