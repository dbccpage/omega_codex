//! PFP run-root decision rules through the runtime seam. AuthorityEffect: None.
//!
//! Each action takes the flat request that
//! `omega_engine_pfp/infrastructure/native_aggregate_rules.py` shapes and
//! answers the decision of `symbol_game_runtime::aggregate_rules`.
//! A rule refusal the Python lifecycle raised is a decided answer
//! `{"error": message}`; a malformed request is a transport error.

use super::*;
use symbol_game_runtime::aggregate_rules::{
    code_change::path_fence_refusals, derive_code_change_terminal, derive_llm_turn_terminal,
    evaluate_code_change_rules, evaluate_llm_turn_rules, llm_turn::parse_machine_reply_block,
    CodeChangeRulesRequestV1, CodeChangeTerminalRequestV1, LlmTurnRulesRequestV1,
    LlmTurnTerminalRequestV1,
};

/// One assistant reply whose leading machine block is parsed.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ReplyBlockRequestV1 {
    reply_text: String,
}

/// Owned, protected and touched paths for the `attach_candidate` fence record.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PathFenceRequestV1 {
    owned_paths: Vec<String>,
    protected_paths: Vec<String>,
    touched_paths: Vec<String>,
}

fn decode<T: serde::de::DeserializeOwned>(
    action: &str,
    payload: &Value,
) -> Result<T, RuntimeOutcomeV1> {
    serde_json::from_value(payload.clone())
        .map_err(|error| outcome_err(action, format!("PFP_AGGREGATE_REQUEST_INVALID: {error}")))
}

fn terminal(action: &str, status: &str) -> RuntimeOutcomeV1 {
    outcome_ok(action, serde_json::json!({ "terminal_status": status }))
}

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let payload = &req.payload;
    let answer = match action {
        "code_change_rules_evaluate" => decode::<CodeChangeRulesRequestV1>(action, payload)
            .map(|request| outcome_ok(action, evaluate_code_change_rules(&request).to_json())),
        "code_change_terminal_derive" => decode::<CodeChangeTerminalRequestV1>(action, payload)
            .map(|request| terminal(action, derive_code_change_terminal(&request))),
        "code_change_path_fences" => decode::<PathFenceRequestV1>(action, payload).map(|request| {
            let refusals = path_fence_refusals(
                &request.owned_paths,
                &request.protected_paths,
                &request.touched_paths,
            );
            outcome_ok(action, serde_json::json!({ "refusals": refusals }))
        }),
        "llm_turn_rules_evaluate" => {
            decode::<LlmTurnRulesRequestV1>(action, payload).map(|request| {
                match evaluate_llm_turn_rules(&request) {
                    Ok(answer) => outcome_ok(action, answer.to_json()),
                    Err(error) => {
                        outcome_err(action, format!("PFP_AGGREGATE_REQUEST_INVALID: {error}"))
                    }
                }
            })
        }
        "llm_turn_reply_block_parse" => {
            decode::<ReplyBlockRequestV1>(action, payload).map(|request| {
                match parse_machine_reply_block(&request.reply_text) {
                    Ok(fields) => outcome_ok(action, serde_json::json!({ "fields": fields })),
                    Err(message) => outcome_ok(action, serde_json::json!({ "error": message })),
                }
            })
        }
        "llm_turn_terminal_derive" => decode::<LlmTurnTerminalRequestV1>(action, payload)
            .map(|request| terminal(action, derive_llm_turn_terminal(&request))),
        _ => Ok(outcome_err(
            action,
            format!("unsupported runtime action: {action}"),
        )),
    };
    answer.unwrap_or_else(|refused| refused)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(action: &str, payload: Value) -> RuntimeOutcomeV1 {
        dispatch_runtime_request(&RuntimeRequestV1 {
            schema_version: RUNTIME_REQUEST_SCHEMA.to_owned(),
            action: action.to_owned(),
            payload,
        })
    }

    #[test]
    fn terminal_and_fence_actions_dispatch_end_to_end() {
        let outcome = run(
            "code_change_terminal_derive",
            serde_json::json!({"refusals": [], "open_obstruction_ids": ["VERIFIER_RECEIPT_REQUIRED"],
                "has_candidate": true, "has_patch": true, "has_attempt": true}),
        );
        assert_eq!(
            outcome.result.unwrap()["terminal_status"],
            "DeclaredUnverified"
        );
        let outcome = run(
            "code_change_path_fences",
            serde_json::json!({"owned_paths": ["src"], "protected_paths": ["src/lock"],
                "touched_paths": ["src/lock/a", "docs/b"]}),
        );
        assert_eq!(
            outcome.result.unwrap()["refusals"],
            serde_json::json!(["TOUCHED_PATH_OUTSIDE_OWNED", "TOUCHED_PATH_PROTECTED"])
        );
    }

    #[test]
    fn an_unknown_request_field_is_a_transport_error() {
        let outcome = run(
            "llm_turn_terminal_derive",
            serde_json::json!({"refusals": [], "open_obstruction_ids": [], "has_candidate": true,
                "has_content": true, "has_attempt": true, "turn_kind": "prose", "extra": 1}),
        );
        assert!(!outcome.success);
        assert!(outcome
            .error
            .unwrap()
            .starts_with("PFP_AGGREGATE_REQUEST_INVALID"));
    }
}
