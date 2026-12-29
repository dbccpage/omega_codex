//! Offline replay entry for the separate verifier (ticket RPL-01).
//!
//! `symbol_game context-replay <operation>` reads recorded bytes on
//! stdin and writes what the context seam decides about them: the instance
//! digest, the accepted limits and the outcome, computed by the same
//! admission, envelope and registry path as a live request. It opens no
//! socket, reads no header and stamps no operator: those are host
//! observations the record already holds. The verifier
//! (`context_verify`) runs this binary as a child process and compares
//! the answer with the record; this module never compares anything.
//! AuthorityEffect: None.

use super::admission::{admit_body, Envelope};
use super::refusal::{ContextRefusal, RefusalCode};
use super::registry::{OperationId, Registry};
use r#type::context_outcome::ContextOutcome;
use r#type::execution_record::VIEW_LABEL;
use serde_json::{json, Value};

/// Schema of one replay answer.
pub const REPLAY_SCHEMA: &str = "omega.context.replay.v1";
/// Most bytes the replay entry reads from stdin.
pub const MAX_REPLAY_INPUT: usize = 16 << 20;

fn refused(code: &str, scope: &str) -> Value {
    serde_json::to_value(ContextOutcome::<Value>::Refused {
        code: code.to_owned(),
        scope: scope.to_owned(),
    })
    .unwrap_or(Value::Null)
}

fn answer(
    operation: Option<OperationId>,
    instance_sha256: Option<String>,
    accepted_limits: Value,
    outcome: Value,
) -> Value {
    json!({
        "schema": REPLAY_SCHEMA,
        "operation": operation.map(OperationId::as_str),
        "instance_sha256": instance_sha256,
        "accepted_limits": accepted_limits,
        "outcome": outcome,
        "authority_effect": "None",
    })
}

fn from_refusal(operation: OperationId, r: &ContextRefusal) -> Value {
    answer(
        Some(operation),
        None,
        Value::Null,
        refused(r.code.as_str(), &r.scope),
    )
}

/// Decide `body` for the operation named by `operation_path` (for example
/// `observation-cost/solve`). A redacted view is refused by its label before
/// anything is admitted.
pub fn replay_bytes(operation_path: &str, body: &[u8]) -> Value {
    let Some(operation) = OperationId::from_path(operation_path) else {
        return answer(
            None,
            None,
            Value::Null,
            refused(RefusalCode::UnknownOperation.as_str(), operation_path),
        );
    };
    let labelled = serde_json::from_slice::<Value>(body)
        .ok()
        .and_then(|v| v.get("label").and_then(Value::as_str).map(str::to_owned));
    if labelled.as_deref() == Some(VIEW_LABEL) {
        return answer(
            Some(operation),
            None,
            Value::Null,
            refused(VIEW_LABEL, "a redacted view is never a replay input"),
        );
    }
    let tree = match admit_body(body, operation) {
        Ok(tree) => tree,
        Err(r) => return from_refusal(operation, &r),
    };
    let envelope = match Envelope::read(&tree, operation) {
        Ok(envelope) => envelope,
        Err(r) => return from_refusal(operation, &r),
    };
    let run = Registry::run(operation, &envelope);
    answer(
        Some(operation),
        run.instance_sha256,
        run.accepted_limits,
        serde_json::to_value(&run.outcome).unwrap_or(Value::Null),
    )
}
