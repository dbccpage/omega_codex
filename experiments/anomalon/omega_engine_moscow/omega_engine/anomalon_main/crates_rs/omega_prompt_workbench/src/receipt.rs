//! The receipt: written only by the host, from the run record. It says what
//! was done and what was not, and grants nothing. AuthorityEffect: None.

use crate::prepare::{Mode, Run};
use crate::RUN_SCHEMA;
use serde_json::{json, Value};

/// `omega.pfp.workbench-run.v1` receipt for a run. Pure: the same run gives
/// the same value.
pub fn receipt(run: &Run) -> Value {
    let (origin, requested_model, served_by) = match &run.checks {
        Some(c) => (
            c.origin.clone(),
            c.requested_model.clone(),
            c.served_by.clone(),
        ),
        None => ("none".to_owned(), None, None),
    };
    // `live` follows the run, not the reply: a run that reserved a provider
    // call is live even when the reply now being checked was pasted, or when
    // the call's outcome is unknown and nothing has been checked yet.
    let mode =
        if origin == "model" || (run.mode_granted == Mode::Live && run.usage.reserved_calls > 0) {
            "live"
        } else if origin == "recorded_fixture" {
            "recorded_fixture"
        } else {
            "offline"
        };
    let checks = match &run.checks {
        Some(c) => json!({
            "ran": true,
            "total": c.counts.total,
            "accepted": c.counts.accepted,
            "rejected": c.counts.rejected,
            "not_measured": c.counts.not_measured,
            "all_host_checks_passed": c.all_host_checks_passed,
            "summary": c.summary_text,
            "raw_reply_sha256": c.raw_reply_sha256,
        }),
        None => json!({
            "ran": false,
            "total": 0, "accepted": 0, "rejected": 0, "not_measured": 0,
            "all_host_checks_passed": false,
            "summary": "No reply has been checked. Nothing about any answer was measured.",
        }),
    };
    let mut out = json!({
        "schema": RUN_SCHEMA,
        "schema_version": RUN_SCHEMA,
        "authority_effect": "None",
        "mode": mode,
        "run_id": run.run_id,
        "parent_run": run.parent_run,
        "prepared_at": run.prepared_at,
        "proposal": {
            "origin": origin,
            "requested_model": requested_model,
            "served_by": served_by,
        },
        "family": run.family.id,
        "seed_sha256": run.seed_sha256,
        "revision_sha256": run.revision.as_ref().map(|r| &r.sha256),
        "edited_seed_sha256": run.edited.as_ref().map(|e| e.sha256.clone()),
        "input_digest": run.input_digest,
        "task_id": run.task_id,
        "attempt_id": run.attempt_id,
        "checks": checks,
        "trajectory": crate::trajectory::compact(&crate::trajectory::of_run(run)),
        "unresolved": run.unresolved.iter().map(|u| u.id.clone()).collect::<Vec<_>>(),
        "authorization": {
            "decision": "not_granted",
            "action": "any action based on this output",
            "reason": "The workbench grants no authority. A proposal and its host checks are not an approval to buy, send or act.",
        },
        "funding": run.funding,
        "usage": {
            "provider_calls": run.usage.provider_calls,
            "reserved_calls": run.usage.reserved_calls,
            "outcome_unknown_calls": run.usage.outcome_unknown_calls,
        },
        "terminal": run.terminal,
        "detail_code": run.detail_code,
        "cancelled": run.cancelled,
        "engine_version": run.engine_version,
        "catalog_versions": run.catalog_versions,
    });
    // A check never replaces the engine's own outcome-unknown terminal. When
    // the run's terminal differs from the check's, the check's is shown beside.
    if let Some(c) = &run.checks {
        if run.terminal != Some(c.terminal)
            || run.detail_code.as_deref() != Some(c.detail_code.as_str())
        {
            out["check_terminal"] = json!(c.terminal);
            out["check_detail_code"] = json!(c.detail_code);
        }
    }
    out
}
