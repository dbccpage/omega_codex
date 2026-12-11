//! The OEARS job state machine of the Woland research host.
//!
//! AuthorityEffect: None. Ported from the Python
//! `omega_engine_woland.domain.research.job` transition table and step
//! preconditions. A step answers the next state, or the refusal text the
//! Python `JobError` carried. Binding an authorization receipt only moves a
//! job that is already awaiting a human; nothing here creates that receipt.

use serde::Serialize;
use serde_json::{json, Value};

const STATES: [&str; 11] = [
    "DRAFT",
    "QUALIFIED",
    "FROZEN",
    "RUNNING",
    "PROPOSED",
    "AWAITING_HUMAN",
    "AUTHORIZED_APPLY",
    "SNAPSHOTTED",
    "COMPLETE",
    "FAILED",
    "UNDONE",
];

/// The admissible successors of each state.
pub fn successors(state: &str) -> &'static [&'static str] {
    match state {
        "DRAFT" => &["QUALIFIED", "FAILED"],
        "QUALIFIED" => &["FROZEN", "FAILED"],
        "FROZEN" => &["RUNNING", "FAILED"],
        "RUNNING" => &["PROPOSED", "RUNNING", "FAILED", "COMPLETE"],
        "PROPOSED" => &["AWAITING_HUMAN", "FAILED"],
        "AWAITING_HUMAN" => &["AUTHORIZED_APPLY", "FAILED", "UNDONE"],
        "AUTHORIZED_APPLY" => &["SNAPSHOTTED", "FAILED"],
        "SNAPSHOTTED" => &["RUNNING", "COMPLETE", "FAILED", "UNDONE"],
        "COMPLETE" => &["UNDONE"],
        "UNDONE" => &["QUALIFIED", "FROZEN", "RUNNING"],
        _ => &[],
    }
}

/// The answer to one step: the next state and how the history records it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct JobStep {
    pub to: &'static str,
    /// `start`, `resume` or `receipt` for `start_stage`; `transition` otherwise.
    pub note_kind: &'static str,
}

fn known(state: &str) -> Result<&'static str, String> {
    STATES
        .into_iter()
        .find(|s| *s == state)
        .ok_or_else(|| format!("unknown job state {state:?}"))
}

fn checked(from: &'static str, to: &'static str) -> Result<JobStep, String> {
    if successors(from).contains(&to) {
        Ok(JobStep {
            to,
            note_kind: "transition",
        })
    } else {
        Err(format!("illegal transition {from} → {to}"))
    }
}

/// The next state for `step` taken from `state`, with the Python refusal text.
pub fn job_step(state: &str, step: &str) -> Result<JobStep, String> {
    let from = known(state)?;
    match step {
        "qualify" => checked(from, "QUALIFIED"),
        "freeze" => checked(from, "FROZEN"),
        "propose" => checked(from, "PROPOSED"),
        "await_human" => checked(from, "AWAITING_HUMAN"),
        "mark_snapshotted" => checked(from, "SNAPSHOTTED"),
        "bind_authorization" if from == "AWAITING_HUMAN" => checked(from, "AUTHORIZED_APPLY"),
        "bind_authorization" => Err("bind_authorization only from AWAITING_HUMAN".into()),
        "start_stage" => match from {
            "FROZEN" => Ok(JobStep {
                to: "RUNNING",
                note_kind: "start",
            }),
            "SNAPSHOTTED" => Ok(JobStep {
                to: "RUNNING",
                note_kind: "resume",
            }),
            "RUNNING" | "PROPOSED" | "AWAITING_HUMAN" | "AUTHORIZED_APPLY" | "COMPLETE" => {
                Ok(JobStep {
                    to: from,
                    note_kind: "receipt",
                })
            }
            _ => Err(format!("cannot start stage from {from}")),
        },
        "complete" => match from {
            "RUNNING" | "SNAPSHOTTED" => checked(from, "COMPLETE"),
            _ => Err(format!("cannot complete from {from}")),
        },
        "fail" => match from {
            "FAILED" | "UNDONE" => Err(format!("already terminal: {from}")),
            _ => Ok(JobStep {
                to: "FAILED",
                note_kind: "transition",
            }),
        },
        "mark_undone" => match from {
            "AWAITING_HUMAN" | "SNAPSHOTTED" | "COMPLETE" => checked(from, "UNDONE"),
            _ => Err(format!("cannot undo from {from}")),
        },
        _ => Err(format!("unknown job step {step:?}")),
    }
}

/// Operations of this module, keyed by name; `None` for an unknown name.
pub fn dispatch(operation: &str, payload: &Value) -> Option<Value> {
    if operation != "job_step" {
        return None;
    }
    let text = |key: &str| payload.get(key).and_then(Value::as_str).unwrap_or("");
    Some(match job_step(text("state"), text("step")) {
        Ok(step) => json!({"to": step.to, "note_kind": step.note_kind, "refusal": null}),
        Err(message) => json!({"to": null, "note_kind": null, "refusal": message}),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_happy_path_reaches_complete() {
        let mut state = "DRAFT";
        for step in [
            "qualify",
            "freeze",
            "start_stage",
            "propose",
            "await_human",
            "bind_authorization",
            "mark_snapshotted",
            "complete",
        ] {
            state = job_step(state, step).unwrap().to;
        }
        assert_eq!(state, "COMPLETE");
        assert_eq!(job_step(state, "mark_undone").unwrap().to, "UNDONE");
    }

    #[test]
    fn refusals_keep_the_python_text() {
        assert_eq!(
            job_step("DRAFT", "freeze").unwrap_err(),
            "illegal transition DRAFT → FROZEN"
        );
        assert_eq!(
            job_step("RUNNING", "bind_authorization").unwrap_err(),
            "bind_authorization only from AWAITING_HUMAN"
        );
        assert_eq!(
            job_step("DRAFT", "start_stage").unwrap_err(),
            "cannot start stage from DRAFT"
        );
        assert_eq!(
            job_step("FAILED", "fail").unwrap_err(),
            "already terminal: FAILED"
        );
        assert_eq!(
            job_step("DRAFT", "mark_undone").unwrap_err(),
            "cannot undo from DRAFT"
        );
        assert_eq!(
            job_step("FROZEN", "complete").unwrap_err(),
            "cannot complete from FROZEN"
        );
    }

    #[test]
    fn stage_receipts_stay_in_place_and_failure_skips_the_table() {
        assert_eq!(
            job_step("PROPOSED", "start_stage").unwrap(),
            JobStep {
                to: "PROPOSED",
                note_kind: "receipt"
            }
        );
        assert_eq!(job_step("COMPLETE", "fail").unwrap().to, "FAILED");
    }
}
