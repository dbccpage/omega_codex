//! Woland domain laws through the runtime seam. AuthorityEffect: None.
//!
//! `woland_domain` takes `{"operation": <name>, ...}` and answers
//! `{"refusal": null, "outcome": ...}` or `{"refusal": {code, message}, "outcome": null}`,
//! the reply shape of `woland_support`. The operations are the residual laws and
//! licensing boundary of `woland::residual_licensing` and the research
//! policy of `woland::research_policy`, and the OEARS job steps of
//! `woland::oears_job`. A licensing proposal and an
//! authorization check never create execution authority.

use super::*;
use woland::{oears_job, research_policy, residual_licensing};

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if action != "woland_domain" {
        return outcome_err(action, format!("unsupported runtime action: {action}"));
    }
    let Some(operation) = req.payload.get("operation").and_then(Value::as_str) else {
        return outcome_err(action, "payload.operation must be a string");
    };
    let answer = residual_licensing::dispatch(operation, &req.payload)
        .or_else(|| research_policy::dispatch(operation, &req.payload))
        .or_else(|| oears_job::dispatch(operation, &req.payload).map(Ok));
    let reply = match answer {
        None => serde_json::json!({
            "refusal": {
                "code": "WOLAND_DOMAIN_OPERATION_UNKNOWN",
                "message": format!("unknown woland_domain operation: {operation}"),
            },
            "outcome": null,
        }),
        Some(Ok(outcome)) => serde_json::json!({"refusal": null, "outcome": outcome}),
        Some(Err(refusal)) => serde_json::json!({
            "refusal": {"code": refusal.code, "message": refusal.message},
            "outcome": null,
        }),
    };
    outcome_ok(action, reply)
}
