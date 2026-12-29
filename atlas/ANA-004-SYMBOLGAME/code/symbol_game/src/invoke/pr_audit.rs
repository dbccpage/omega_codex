//! PR-audit REFUTE/VERIFY decisions through the runtime seam. AuthorityEffect: None.
//!
//! Each action takes the wire payload `policy::pr_audit` documents and
//! answers its decided value. A refusal is a decided answer (`status`
//! REFUSED with a stable code), not a transport failure; no answer creates
//! execution authority.
//!
//! - `pr_audit_refute_assess`: control bank replay -> SURVIVED / REFUTED.
//! - `pr_audit_verify_preflight`: recompute the preflight digest, check a bound one.
//! - `pr_audit_verify_assess`: derive the VERIFY disposition and result digest.
//! - `pr_audit_verify_gate`: the checks that must pass before the runtime runs.

use super::*;
use policy::pr_audit::{refute, verify};

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let payload = &req.payload;
    match action {
        "pr_audit_refute_assess" => outcome_ok(action, refute::assess_wire(payload)),
        "pr_audit_verify_preflight" => outcome_ok(action, verify::preflight_wire_outcome(payload)),
        "pr_audit_verify_assess" => outcome_ok(action, verify::assess_wire_outcome(payload)),
        "pr_audit_verify_gate" => outcome_ok(action, verify::gate_wire_outcome(payload)),
        _ => outcome_err(action, format!("unsupported runtime action: {action}")),
    }
}
