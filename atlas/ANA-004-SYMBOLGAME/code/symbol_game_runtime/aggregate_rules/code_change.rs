//! Code-change candidate rules: path fences, budgets, gate receipts, terminal.
//!
//! Ported from `evaluate_code_change_candidate` and
//! `_derive_code_change_terminal` in
//! `omega_engine_pfp/domain/aggregates/code_change_bind.py`.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use serde::Deserialize;

use super::{
    decision, RulesAnswerV1, REFUSAL_CANDIDATE_BUDGET_EXCEEDED, REFUSAL_MODEL_VERDICT_UNTRUSTED,
    REFUSAL_OPERATION_BUDGET_EXCEEDED,
};
use crate::diff_parser::is_path_contained_in_root;

pub const MAX_GATE_RECEIPTS: usize = 64;
pub const REFUSAL_TOUCHED_PATH_OUTSIDE_OWNED: &str = "TOUCHED_PATH_OUTSIDE_OWNED";
pub const REFUSAL_TOUCHED_PATH_PROTECTED: &str = "TOUCHED_PATH_PROTECTED";
pub const REFUSAL_REQUIRED_GATE_MISSING: &str = "REQUIRED_GATE_MISSING";
pub const REFUSAL_GATE_FAILED: &str = "GATE_FAILED";
pub const REFUSAL_GATE_REFUSED: &str = "GATE_REFUSED";
pub const REFUSAL_PATCH_BYTES_ABSENT: &str = "PATCH_BYTES_ABSENT";
pub const OBSTRUCTION_VERIFIER_RECEIPT_REQUIRED: &str = "VERIFIER_RECEIPT_REQUIRED";
pub const OBSTRUCTION_BUDGET_HOST_STATE_ABSENT: &str = "BUDGET_HOST_STATE_ABSENT";
pub const OBSTRUCTION_SOURCE_REVISION_UNBOUND: &str = "SOURCE_REVISION_UNBOUND";

/// One declared gate receipt, as the Python `GateReceiptV1` carries it.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodeChangeGateReceiptInputV1 {
    pub packet_id: String,
    pub candidate_id: String,
    pub gate_id: String,
    pub disposition: String,
    pub model_claimed_passed: Option<bool>,
    pub refusal_codes: Vec<String>,
}

/// The facts of one candidate evaluation, already bound and validated.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodeChangeRulesRequestV1 {
    pub packet_id: String,
    pub candidate_id: String,
    pub owned_paths: Vec<String>,
    pub protected_paths: Vec<String>,
    pub candidate_budget: i64,
    pub operation_budget: i64,
    pub required_gates: Vec<String>,
    pub touched_paths: Vec<String>,
    pub patch_bytes_present: bool,
    pub prior_candidate_count: i64,
    pub operation_count: i64,
    pub gate_receipts: Vec<CodeChangeGateReceiptInputV1>,
}

/// The evidence a stored run root carries, for terminal re-derivation.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodeChangeTerminalRequestV1 {
    pub refusals: Vec<String>,
    pub open_obstruction_ids: Vec<String>,
    pub has_candidate: bool,
    pub has_patch: bool,
    pub has_attempt: bool,
}

/// Recompute the terminal from evidence only. Never `VerifiedProposal`.
pub fn derive_code_change_terminal(request: &CodeChangeTerminalRequestV1) -> &'static str {
    let refusals: BTreeSet<&str> = request.refusals.iter().map(String::as_str).collect();
    if refusals.contains(REFUSAL_CANDIDATE_BUDGET_EXCEEDED)
        || refusals.contains(REFUSAL_OPERATION_BUDGET_EXCEEDED)
    {
        return "BudgetExhausted";
    }
    if !refusals.is_empty() {
        return "TypedRefusal";
    }
    if !request.has_candidate || !request.has_patch || !request.has_attempt {
        return "InvalidPacket";
    }
    if !request.open_obstruction_ids.is_empty() {
        if request
            .open_obstruction_ids
            .iter()
            .any(|id| id == OBSTRUCTION_VERIFIER_RECEIPT_REQUIRED)
        {
            return "DeclaredUnverified";
        }
        return "OpenEvaluation";
    }
    "TransportValidated"
}

/// Path-fence refusals for a touched path set, as `attach_candidate` records them.
pub fn path_fence_refusals(
    owned: &[String],
    protected: &[String],
    touched: &[String],
) -> BTreeSet<String> {
    let mut refusals = BTreeSet::new();
    for path in touched {
        if !owned
            .iter()
            .any(|root| is_path_contained_in_root(path, root))
        {
            refusals.insert(REFUSAL_TOUCHED_PATH_OUTSIDE_OWNED.to_owned());
        }
        if protected
            .iter()
            .any(|root| is_path_contained_in_root(path, root))
        {
            refusals.insert(REFUSAL_TOUCHED_PATH_PROTECTED.to_owned());
        }
    }
    refusals
}

/// Evaluate one candidate against budgets, path fences and declared receipts.
pub fn evaluate_code_change_rules(request: &CodeChangeRulesRequestV1) -> RulesAnswerV1 {
    if request.gate_receipts.len() > MAX_GATE_RECEIPTS {
        return RulesAnswerV1::Refused("gate_receipts exceed the resource limit".to_owned());
    }
    let mut refusals = BTreeSet::new();
    let mut open = BTreeSet::new();
    if !request.patch_bytes_present {
        refusals.insert(REFUSAL_PATCH_BYTES_ABSENT.to_owned());
    }
    if request.prior_candidate_count >= request.candidate_budget {
        refusals.insert(REFUSAL_CANDIDATE_BUDGET_EXCEEDED.to_owned());
    }
    if request.operation_count > request.operation_budget {
        refusals.insert(REFUSAL_OPERATION_BUDGET_EXCEEDED.to_owned());
    }
    open.insert(OBSTRUCTION_BUDGET_HOST_STATE_ABSENT.to_owned());
    open.insert(OBSTRUCTION_SOURCE_REVISION_UNBOUND.to_owned());
    refusals.extend(path_fence_refusals(
        &request.owned_paths,
        &request.protected_paths,
        &request.touched_paths,
    ));

    let mut any_declared_pass = false;
    for receipt in &request.gate_receipts {
        if receipt.packet_id != request.packet_id {
            return RulesAnswerV1::Refused("gate receipt packet_id mismatch".to_owned());
        }
        if receipt.candidate_id != request.candidate_id {
            return RulesAnswerV1::Refused("gate receipt candidate_id mismatch".to_owned());
        }
        if receipt.model_claimed_passed == Some(true) && receipt.disposition != "PASS" {
            refusals.insert(REFUSAL_MODEL_VERDICT_UNTRUSTED.to_owned());
        }
        match receipt.disposition.as_str() {
            "FAIL" => {
                refusals.insert(REFUSAL_GATE_FAILED.to_owned());
                refusals.extend(receipt.refusal_codes.iter().cloned());
            }
            "REFUSED" => {
                refusals.insert(REFUSAL_GATE_REFUSED.to_owned());
                refusals.extend(receipt.refusal_codes.iter().cloned());
            }
            "SKIPPED" => {
                open.insert(format!("GATE_SKIPPED:{}", receipt.gate_id));
            }
            "PASS" => any_declared_pass = true,
            _ => {}
        }
    }
    let present: BTreeSet<&str> = request
        .gate_receipts
        .iter()
        .map(|receipt| receipt.gate_id.as_str())
        .collect();
    for gate_id in &request.required_gates {
        if !present.contains(gate_id.as_str()) {
            refusals.insert(REFUSAL_REQUIRED_GATE_MISSING.to_owned());
            open.insert(format!("GATE_ABSENT:{gate_id}"));
        }
    }
    if any_declared_pass
        || (!present.is_empty() && refusals.is_empty() && !request.required_gates.is_empty())
    {
        open.insert(OBSTRUCTION_VERIFIER_RECEIPT_REQUIRED.to_owned());
    }
    let terminal = derive_code_change_terminal(&CodeChangeTerminalRequestV1 {
        refusals: refusals.iter().cloned().collect(),
        open_obstruction_ids: open.iter().cloned().collect(),
        has_candidate: true,
        has_patch: true,
        has_attempt: true,
    });
    RulesAnswerV1::Decided(decision(refusals, open, "AcceptedForGates", terminal))
}
