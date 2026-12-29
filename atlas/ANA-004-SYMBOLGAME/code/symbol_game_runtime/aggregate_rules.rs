//! Decision rules of the PFP code-change and LLM-turn run roots.
//!
//! The Python packet types (`omega_engine_pfp/domain/aggregates/`) keep their
//! wire shape and field validation. What they decide, the refusal set, the
//! open obstructions, the attempt disposition and the terminal status, is
//! decided here from a flat request the Python side shapes.
//!
//! A request that the Python lifecycle refused with a `CanonicalizationError`
//! answers `{"error": message}` with the same message, so the caller can raise
//! the same error. A malformed request is a host error, not an answer.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;

pub mod code_change;
pub mod llm_turn;

#[cfg(test)]
mod tests;

pub use code_change::{
    derive_code_change_terminal, evaluate_code_change_rules, CodeChangeGateReceiptInputV1,
    CodeChangeRulesRequestV1, CodeChangeTerminalRequestV1,
};
pub use llm_turn::{
    derive_llm_turn_terminal, evaluate_llm_turn_rules, LlmTurnRulesRequestV1,
    LlmTurnTerminalRequestV1,
};

pub const REFUSAL_CANDIDATE_BUDGET_EXCEEDED: &str = "CANDIDATE_BUDGET_EXCEEDED";
pub const REFUSAL_OPERATION_BUDGET_EXCEEDED: &str = "OPERATION_BUDGET_EXCEEDED";
pub const REFUSAL_MODEL_VERDICT_UNTRUSTED: &str = "MODEL_VERDICT_UNTRUSTED";

/// The decided part of one evaluated attempt.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct RulesDecisionV1 {
    pub refusals: Vec<String>,
    pub open_obstruction_ids: Vec<String>,
    pub attempt_disposition: String,
    pub attempt_refusal_codes: Vec<String>,
    pub terminal_status: String,
}

/// Either a decision or the refusal message the Python lifecycle raised.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RulesAnswerV1 {
    Decided(RulesDecisionV1),
    Refused(String),
}

impl RulesAnswerV1 {
    pub fn to_json(&self) -> serde_json::Value {
        match self {
            Self::Decided(decision) => serde_json::json!({
                "refusals": decision.refusals,
                "open_obstruction_ids": decision.open_obstruction_ids,
                "attempt_disposition": decision.attempt_disposition,
                "attempt_refusal_codes": decision.attempt_refusal_codes,
                "terminal_status": decision.terminal_status,
            }),
            Self::Refused(message) => serde_json::json!({ "error": message }),
        }
    }
}

fn budget_exhausted(refusals: &BTreeSet<String>) -> bool {
    refusals.contains(REFUSAL_CANDIDATE_BUDGET_EXCEEDED)
        || refusals.contains(REFUSAL_OPERATION_BUDGET_EXCEEDED)
}

/// Attempt disposition and its refusal codes, shared by both families.
fn attempt_outcome(refusals: &BTreeSet<String>, accepted: &str) -> (String, Vec<String>) {
    if budget_exhausted(refusals) {
        (
            "BudgetExhausted".to_owned(),
            refusals.iter().cloned().collect(),
        )
    } else if !refusals.is_empty() {
        ("Refused".to_owned(), refusals.iter().cloned().collect())
    } else {
        (accepted.to_owned(), Vec::new())
    }
}

fn decision(
    refusals: BTreeSet<String>,
    open_obstructions: BTreeSet<String>,
    accepted: &str,
    terminal_status: &str,
) -> RulesDecisionV1 {
    let (attempt_disposition, attempt_refusal_codes) = attempt_outcome(&refusals, accepted);
    RulesDecisionV1 {
        refusals: refusals.into_iter().collect(),
        open_obstruction_ids: open_obstructions.into_iter().collect(),
        attempt_disposition,
        attempt_refusal_codes,
        terminal_status: terminal_status.to_owned(),
    }
}

/// Python's `str.isspace` set: Rust's White_Space plus U+001C..U+001F.
fn is_python_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// Python's `str.strip()` with no argument.
pub(crate) fn python_strip(text: &str) -> &str {
    text.trim_matches(is_python_space)
}

/// Python's `str.partition("=")[0]` and `[2]`, when `=` is present.
pub(crate) fn split_once_eq(text: &str) -> (&str, &str) {
    text.split_once('=').unwrap_or((text, ""))
}
