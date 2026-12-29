//! LLM-turn candidate rules: reply machine block, binding, budgets, terminal.
//!
//! Ported from `evaluate_llm_turn_candidate`, `parse_machine_reply_block`,
//! `validate_machine_reply_fields` and `_derive_llm_turn_terminal` in
//! `omega_engine_pfp/domain/aggregates/llm_turn_run_root.py`. Text handling
//! follows Python's `str.strip`, `split("\n")` and `partition("=")`.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::{
    decision, python_strip, split_once_eq, RulesAnswerV1, REFUSAL_CANDIDATE_BUDGET_EXCEEDED,
    REFUSAL_MODEL_VERDICT_UNTRUSTED, REFUSAL_OPERATION_BUDGET_EXCEEDED,
};

pub const CONSEQUENTIAL_TURN_KINDS: [&str; 2] = ["claimed_result", "code_change"];
/// The machine block keys, in the order a reply must carry them.
pub const MACHINE_FIELD_ORDER: [&str; 7] = [
    "PACKET_ID",
    "PARENT",
    "CANDIDATE",
    "RUN_ROOT",
    "OPEN_OBSTRUCTIONS",
    "RESIDUAL_COLOUR",
    "AUTHORITY_EFFECT",
];
const ORDER_KEY: &str = "__order__";

pub const REFUSAL_PROSE_PROMPT_REFUSED: &str = "PROSE_PROMPT_REFUSED";
pub const REFUSAL_MISSING_REPLY_FIELD: &str = "MISSING_REPLY_FIELD";
pub const REFUSAL_CONTENT_DIGEST_MISMATCH: &str = "CONTENT_DIGEST_MISMATCH";
pub const REFUSAL_AUTHORITY_NON_NONE: &str = "AUTHORITY_EFFECT_NON_NONE";
pub const REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET: &str = "CONSEQUENTIAL_WITHOUT_PACKET";
pub const REFUSAL_INVALID_MACHINE_BLOCK: &str = "INVALID_MACHINE_BLOCK";
pub const REFUSAL_PACKET_ID_ABSENT: &str = "PACKET_ID_ABSENT_WITH_KNOWN_PACKET";
pub const REFUSAL_PARENT_ABSENT: &str = "PARENT_ABSENT_WITH_KNOWN_PARENT";
pub const REFUSAL_MACHINE_FIELD_ORDER: &str = "MACHINE_FIELD_ORDER_INVALID";
pub const REFUSAL_REPLY_NOT_BOUND: &str = "REPLY_TEXT_NOT_BOUND_TO_CANDIDATE";
pub const REFUSAL_CONTENT_BYTES_REQUIRED: &str = "CONTENT_BYTES_REQUIRED_FOR_CONSEQUENTIAL";
pub const REFUSAL_REPLY_REQUIRED: &str = "REPLY_TEXT_REQUIRED_FOR_CONSEQUENTIAL";
pub const OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED: &str = "CLAIM_EVALUATOR_RECEIPT_REQUIRED";

/// The facts of one turn evaluation; the candidate metadata arrives pre-shaped.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlmTurnRulesRequestV1 {
    pub turn_kind: String,
    pub metadata_is_mapping: bool,
    pub reply_sha256_truthy: bool,
    pub attached_reply_sha256: Option<String>,
    pub machine_fields: Option<BTreeMap<String, String>>,
    pub content_bytes_hex: Option<String>,
    pub reply_text: Option<String>,
    pub content_sha256: String,
    pub payload_content_sha256: String,
    pub candidate_budget: i64,
    pub operation_budget: i64,
    pub prior_candidate_count: i64,
    pub operation_count: i64,
    pub required_reply_fields: Vec<String>,
    pub packet_id: Option<String>,
    pub parent_packet_id: Option<String>,
    pub candidate_id: Option<String>,
    pub machine_phase: String,
    pub claimed_valid: Option<bool>,
}

/// The evidence a stored turn run root carries, for terminal re-derivation.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlmTurnTerminalRequestV1 {
    pub refusals: Vec<String>,
    pub open_obstruction_ids: Vec<String>,
    pub has_candidate: bool,
    pub has_content: bool,
    pub has_attempt: bool,
    pub turn_kind: String,
}

pub fn derive_llm_turn_terminal(request: &LlmTurnTerminalRequestV1) -> &'static str {
    let has = |codes: &[String], code: &str| codes.iter().any(|item| item == code);
    let refusals = &request.refusals;
    if has(refusals, REFUSAL_CANDIDATE_BUDGET_EXCEEDED)
        || has(refusals, REFUSAL_OPERATION_BUDGET_EXCEEDED)
    {
        return "BudgetExhausted";
    }
    if has(refusals, REFUSAL_PROSE_PROMPT_REFUSED) {
        return "ProsePromptRefused";
    }
    if !refusals.is_empty() {
        return "TypedRefusal";
    }
    if !request.has_candidate || !request.has_content || !request.has_attempt {
        return "InvalidPacket";
    }
    let claimed = request.turn_kind == "claimed_result";
    if !request.open_obstruction_ids.is_empty() {
        if claimed
            && has(
                &request.open_obstruction_ids,
                OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
            )
        {
            return "PacketizedTurn";
        }
        return "OpenEvaluation";
    }
    if claimed {
        return "PacketizedTurn";
    }
    "TransportValidated"
}

fn is_sha256(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_stable_id(value: &str) -> bool {
    let mut bytes = value.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphanumeric())
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b':' | b'-'))
}

fn is_reply_field(key: &str) -> bool {
    MACHINE_FIELD_ORDER.contains(&key)
}

fn normalize_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn normalize_newline_bytes(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'\r' {
            out.push(b'\n');
            if bytes.get(index + 1) == Some(&b'\n') {
                index += 1;
            }
        } else {
            out.push(bytes[index]);
        }
        index += 1;
    }
    out
}

/// The leading machine field block of a reply, plus its key order.
pub fn parse_machine_reply_block(text: &str) -> Result<BTreeMap<String, String>, String> {
    let normalized = normalize_newlines(text);
    let lines: Vec<&str> = normalized.split('\n').collect();
    let mut index = 0;
    while index < lines.len() && python_strip(lines[index]).is_empty() {
        index += 1;
    }
    let mut fields = BTreeMap::new();
    let mut order = Vec::new();
    while index < lines.len() {
        let line = python_strip(lines[index]);
        if line.is_empty() || !line.contains('=') {
            break;
        }
        let (key, value) = split_once_eq(line);
        let (key, value) = (python_strip(key), python_strip(value));
        if !is_reply_field(key) {
            break;
        }
        if fields.contains_key(key) {
            return Err(format!("duplicate machine reply field: {key}"));
        }
        fields.insert(key.to_owned(), value.to_owned());
        order.push(key.to_owned());
        index += 1;
    }
    fields.insert(ORDER_KEY.to_owned(), order.join(","));
    Ok(fields)
}

/// What a machine block is checked against.
pub struct ReplyExpectation<'a> {
    pub required: &'a [String],
    pub packet_id: Option<&'a str>,
    pub parent: Option<&'a str>,
    pub phase: &'a str,
    pub candidate_id: Option<&'a str>,
}

fn check_known_digest(
    value: &str,
    absent: &[&str],
    expected: Option<&str>,
    absent_refusal: &str,
    refusals: &mut BTreeSet<String>,
) {
    if absent.contains(&value) {
        if expected.is_some() {
            refusals.insert(absent_refusal.to_owned());
            refusals.insert(REFUSAL_INVALID_MACHINE_BLOCK.to_owned());
        }
    } else if !is_sha256(value) || expected.is_some_and(|want| want != value) {
        refusals.insert(REFUSAL_INVALID_MACHINE_BLOCK.to_owned());
    }
}

fn check_phase_fields(
    clean: &BTreeMap<&str, &str>,
    expect: &ReplyExpectation<'_>,
    refusals: &mut BTreeSet<String>,
) {
    let absent = |value: &str| value == "ABSENT" || value == "none";
    let fields = [("CANDIDATE", expect.candidate_id), ("RUN_ROOT", None)];
    for (key, expected) in fields {
        let Some(value) = clean.get(key).copied() else {
            continue;
        };
        if absent(value) {
            continue;
        }
        if expect.phase == "proposal" {
            refusals.insert(REFUSAL_INVALID_MACHINE_BLOCK.to_owned());
            refusals.insert(format!("{key}_MUST_BE_ABSENT_IN_PROPOSAL_PHASE"));
        } else if !is_sha256(value) || expected.is_some_and(|want| want != value) {
            refusals.insert(REFUSAL_INVALID_MACHINE_BLOCK.to_owned());
        }
    }
}

/// Sorted refusal codes for a parsed machine block.
pub fn validate_machine_reply_fields(
    fields: &BTreeMap<String, String>,
    expect: &ReplyExpectation<'_>,
) -> BTreeSet<String> {
    let mut refusals = BTreeSet::new();
    let clean: BTreeMap<&str, &str> = fields
        .iter()
        .filter(|(key, _)| key.as_str() != ORDER_KEY)
        .map(|(key, value)| (key.as_str(), value.as_str()))
        .collect();
    for key in expect.required {
        if !clean.contains_key(key.as_str()) {
            refusals.insert(REFUSAL_MISSING_REPLY_FIELD.to_owned());
            refusals.insert(format!("MISSING:{key}"));
        }
    }
    if let Some(order_raw) = fields.get(ORDER_KEY) {
        let order: Vec<&str> = order_raw
            .split(',')
            .filter(|part| !part.is_empty())
            .collect();
        let expected: Vec<&str> = MACHINE_FIELD_ORDER
            .iter()
            .copied()
            .filter(|key| clean.contains_key(key))
            .collect();
        if order != expected {
            refusals.insert(REFUSAL_MACHINE_FIELD_ORDER.to_owned());
        }
    }
    if clean
        .get("AUTHORITY_EFFECT")
        .is_some_and(|value| *value != "None")
    {
        refusals.insert(REFUSAL_AUTHORITY_NON_NONE.to_owned());
    }
    if let Some(value) = clean.get("PACKET_ID") {
        check_known_digest(
            value,
            &["ABSENT"],
            expect.packet_id,
            REFUSAL_PACKET_ID_ABSENT,
            &mut refusals,
        );
    }
    if let Some(value) = clean.get("PARENT") {
        check_known_digest(
            value,
            &["ABSENT", "none"],
            expect.parent,
            REFUSAL_PARENT_ABSENT,
            &mut refusals,
        );
    }
    check_phase_fields(&clean, expect, &mut refusals);
    if let Some(value) = clean.get("OPEN_OBSTRUCTIONS") {
        if !matches!(*value, "none" | "ABSENT" | "") {
            let bad = value
                .split(',')
                .map(python_strip)
                .any(|token| !is_stable_id(token));
            if bad {
                refusals.insert(REFUSAL_INVALID_MACHINE_BLOCK.to_owned());
                refusals.insert("OPEN_OBSTRUCTIONS_TOKEN_INVALID".to_owned());
            }
        }
    }
    refusals
}

/// Body of a normalized reply after its machine block and one blank line.
fn reply_body(normalized_reply: &str) -> Vec<u8> {
    let lines: Vec<&str> = normalized_reply.split('\n').collect();
    let mut index = 0;
    while index < lines.len() && python_strip(lines[index]).is_empty() {
        index += 1;
    }
    while index < lines.len() {
        let line = python_strip(lines[index]);
        if line.is_empty() || !line.contains('=') {
            break;
        }
        if !is_reply_field(python_strip(split_once_eq(line).0)) {
            break;
        }
        index += 1;
    }
    if index < lines.len() && python_strip(lines[index]).is_empty() {
        index += 1;
    }
    lines[index..].join("\n").into_bytes()
}

fn without_order(fields: &BTreeMap<String, String>) -> BTreeMap<&str, &str> {
    fields
        .iter()
        .filter(|(key, _)| key.as_str() != ORDER_KEY)
        .map(|(key, value)| (key.as_str(), value.as_str()))
        .collect()
}

/// Bind the reply text to the candidate metadata and the content bytes.
fn bind_reply(
    request: &LlmTurnRulesRequestV1,
    reply: &str,
    content: Option<&[u8]>,
    machine_fields: &mut BTreeMap<String, String>,
    refusals: &mut BTreeSet<String>,
) -> Result<(), String> {
    let parsed = parse_machine_reply_block(reply)?;
    let normalized = normalize_newlines(reply);
    let digest = hex::encode(Sha256::digest(normalized.as_bytes()));
    if request
        .attached_reply_sha256
        .as_deref()
        .is_some_and(|attached| attached != digest)
    {
        refusals.insert(REFUSAL_REPLY_NOT_BOUND.to_owned());
    }
    let attached = without_order(machine_fields);
    if !attached.is_empty() && attached != without_order(&parsed) {
        refusals.insert(REFUSAL_REPLY_NOT_BOUND.to_owned());
    }
    *machine_fields = parsed;
    if let Some(bytes) = content {
        let bound = normalize_newline_bytes(bytes);
        let reply_bytes = normalized.as_bytes();
        if bound != reply_bytes
            && reply_body(&normalized) != bound
            && !reply_bytes.ends_with(&bound)
        {
            refusals.insert(REFUSAL_REPLY_NOT_BOUND.to_owned());
        }
    }
    Ok(())
}

fn check_machine_fields(
    request: &LlmTurnRulesRequestV1,
    consequential: bool,
    machine_fields: &BTreeMap<String, String>,
    refusals: &mut BTreeSet<String>,
) {
    let host_status = request.machine_phase == "host_status";
    let mut expect = ReplyExpectation {
        required: &request.required_reply_fields,
        packet_id: request.packet_id.as_deref(),
        parent: request.parent_packet_id.as_deref(),
        phase: &request.machine_phase,
        candidate_id: None,
    };
    if consequential {
        if machine_fields.is_empty() {
            refusals.insert(REFUSAL_PROSE_PROMPT_REFUSED.to_owned());
            refusals.insert(REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET.to_owned());
            return;
        }
        if host_status {
            expect.candidate_id = request.candidate_id.as_deref();
        }
        let found = validate_machine_reply_fields(machine_fields, &expect);
        if !found.is_empty() {
            refusals.extend(found);
            refusals.insert(REFUSAL_PROSE_PROMPT_REFUSED.to_owned());
        }
    } else if !machine_fields.is_empty() {
        refusals.extend(validate_machine_reply_fields(machine_fields, &expect));
    }
}

/// Evaluate one turn candidate against budgets, content and reply bindings.
pub fn evaluate_llm_turn_rules(request: &LlmTurnRulesRequestV1) -> Result<RulesAnswerV1, String> {
    let content = match &request.content_bytes_hex {
        Some(text) => Some(hex::decode(text).map_err(|e| format!("content_bytes_hex: {e}"))?),
        None => None,
    };
    let consequential = CONSEQUENTIAL_TURN_KINDS.contains(&request.turn_kind.as_str());
    let mut refusals = BTreeSet::new();
    let mut open = BTreeSet::new();
    if consequential {
        if content.is_none() {
            refusals.insert(REFUSAL_CONTENT_BYTES_REQUIRED.to_owned());
        }
        if request.reply_text.is_none() {
            refusals.insert(REFUSAL_REPLY_REQUIRED.to_owned());
            refusals.insert(REFUSAL_PROSE_PROMPT_REFUSED.to_owned());
        }
        if !request.metadata_is_mapping || !request.reply_sha256_truthy {
            refusals.insert(REFUSAL_REPLY_NOT_BOUND.to_owned());
            refusals.insert(REFUSAL_REPLY_REQUIRED.to_owned());
        }
    }
    if request.prior_candidate_count >= request.candidate_budget {
        refusals.insert(REFUSAL_CANDIDATE_BUDGET_EXCEEDED.to_owned());
    }
    if request.operation_count > request.operation_budget {
        refusals.insert(REFUSAL_OPERATION_BUDGET_EXCEEDED.to_owned());
    }
    if request.content_sha256 != request.payload_content_sha256 {
        refusals.insert(REFUSAL_CONTENT_DIGEST_MISMATCH.to_owned());
    }
    let mut machine_fields = request.machine_fields.clone().unwrap_or_default();
    if let Some(reply) = &request.reply_text {
        if let Err(message) = bind_reply(
            request,
            reply,
            content.as_deref(),
            &mut machine_fields,
            &mut refusals,
        ) {
            return Ok(RulesAnswerV1::Refused(message));
        }
    }
    check_machine_fields(request, consequential, &machine_fields, &mut refusals);
    if request.turn_kind == "claimed_result" {
        open.insert(OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED.to_owned());
    }
    if request.claimed_valid == Some(true) && !refusals.is_empty() {
        refusals.insert(REFUSAL_MODEL_VERDICT_UNTRUSTED.to_owned());
    }
    let terminal = derive_llm_turn_terminal(&LlmTurnTerminalRequestV1 {
        refusals: refusals.iter().cloned().collect(),
        open_obstruction_ids: open.iter().cloned().collect(),
        has_candidate: true,
        has_content: true,
        has_attempt: true,
        turn_kind: request.turn_kind.clone(),
    });
    Ok(RulesAnswerV1::Decided(decision(
        refusals,
        open,
        "AcceptedForEvaluation",
        terminal,
    )))
}
