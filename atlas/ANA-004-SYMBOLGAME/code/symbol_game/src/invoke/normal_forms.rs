//! Relational, topological, cancellation and boundary normal-form checks, and
//! finite DPO rewriting. AuthorityEffect: None.
//!
//! Thin: decoding, checking and encoding live in
//! `solver::cert_normal_forms::wire`. A refusal of the check is a decided
//! result (`{"error": {"code"}}` inside `result`), not a transport failure.

use super::*;
use solver::cert_normal_forms::wire;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    if !req.payload.is_object() {
        return outcome_err(action, "payload must be a JSON object");
    }
    let p = &req.payload;
    match action {
        "relational_normal_form_evaluate" => outcome_ok(action, wire::evaluate_relational(p)),
        "tsnf_verify" => outcome_ok(action, wire::evaluate_tsnf(p)),
        "micnf_verify" => outcome_ok(action, wire::evaluate_micnf(p)),
        "bqnf_evaluate" => outcome_ok(action, wire::evaluate_bqnf(p)),
        "finite_dpo_evaluate" => outcome_ok(action, wire::evaluate_finite_dpo(p)),
        other => outcome_err(action, format!("unsupported runtime action: {other}")),
    }
}
