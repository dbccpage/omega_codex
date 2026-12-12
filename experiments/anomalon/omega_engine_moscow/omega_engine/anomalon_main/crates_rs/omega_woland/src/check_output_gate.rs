//! Typed check output: a declared contract over the verifier's stdout receipt.
//!
//! Woland's host acceptance check used to read only the verifier's exit code
//! (Woland review 2026-11-12, B10; VQCC E3 and E10). A verifier that exits 0
//! while its receipt says `FAIL`, or reports figures for a file other than the
//! candidate, passed. This module decides, from a contract the operator bound
//! before the run, whether the receipt the verifier printed holds the declared
//! fields. The `woland_check_gate` binary wraps the verifier with it, so every
//! existing consumer of the check's exit status sees the typed result.
//!
//! Contract `omega.woland.check-output-contract.v1` (closed object):
//!
//! - `contract_id`: non-empty text.
//! - `timeout_ms`: the verifier's wall-clock allowance, 1 ..= 3_600_000. It is
//!   the declared checker allowance that Woland's recheck must cover.
//! - `max_stdout_bytes`: 1 ..= 16_777_216.
//! - `stdout_format`: `json-object`, decoded under [`model_json::GATE_PAYLOAD`]
//!   (duplicate keys refused, numerals kept as text and never converted).
//! - `require`: one or more rules, each a JSON Pointer and exactly one of
//!   - `equals`: a string, boolean, null or integer literal, compared exactly
//!     (an integer is compared by its literal text, so `3` does not equal `3.0`);
//!   - `kind`: one of string, integer, number, boolean, object, array, null;
//!   - `equals_sha256_of_file`: a relative path; the field must be the
//!     lowercase hex SHA-256 of that file's bytes, read after the verifier
//!     exits, so a receipt cannot speak for a different file.
//!
//! A confirmation says the declared receipt fields held. It is not
//! mathematical acceptance and not authorization. AuthorityEffect: None.

use crate::model_json;
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

pub const CONTRACT_SCHEMA: &str = "omega.woland.check-output-contract.v1";
pub const RECEIPT_SCHEMA: &str = "omega.woland.check-output-gate-receipt.v1";
/// The largest declared verifier allowance: one hour.
pub const MAX_TIMEOUT_MS: u64 = 3_600_000;
pub const MAX_STDOUT_BYTES: u64 = 16_777_216;
const CONTRACT_KEYS: [&str; 7] = [
    "contract_id",
    "descent_gate_request",
    "max_stdout_bytes",
    "require",
    "schema_version",
    "stdout_format",
    "timeout_ms",
];

/// A typed refusal: a stable code and a detail naming the object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GateRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl GateRefusal {
    fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }

    pub fn text(&self) -> String {
        format!("{}: {}", self.code, self.detail)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueKind {
    String,
    Integer,
    Number,
    Boolean,
    Object,
    Array,
    Null,
}

impl ValueKind {
    fn parse(text: &str) -> Option<Self> {
        Some(match text {
            "string" => Self::String,
            "integer" => Self::Integer,
            "number" => Self::Number,
            "boolean" => Self::Boolean,
            "object" => Self::Object,
            "array" => Self::Array,
            "null" => Self::Null,
            _ => return None,
        })
    }

    fn name(self) -> &'static str {
        match self {
            Self::String => "string",
            Self::Integer => "integer",
            Self::Number => "number",
            Self::Boolean => "boolean",
            Self::Object => "object",
            Self::Array => "array",
            Self::Null => "null",
        }
    }

    fn holds(self, value: &Value) -> bool {
        match (self, value) {
            (Self::String, Value::String(_))
            | (Self::Number, Value::Number(_))
            | (Self::Boolean, Value::Bool(_))
            | (Self::Object, Value::Object(_))
            | (Self::Array, Value::Array(_))
            | (Self::Null, Value::Null) => true,
            (Self::Integer, Value::Number(n)) => is_integer_literal(&n.to_string()),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Rule {
    Equals(Value),
    Kind(ValueKind),
    EqualsSha256OfFile(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Requirement {
    pub pointer: String,
    pub rule: Rule,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Contract {
    pub contract_id: String,
    pub timeout_ms: u64,
    pub max_stdout_bytes: u64,
    pub require: Vec<Requirement>,
    /// Optional embedded Stage A / Stage B descent request in the number-free receipt format.
    pub descent_gate_request: Option<Value>,
    /// SHA-256 of the exact contract bytes that were parsed.
    pub sha256: String,
}

/// One rule's result, as written into the receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RequirementResult {
    pub pointer: String,
    pub rule: String,
    pub expected: String,
    /// The observed value as compact JSON text, or `null` when the field is absent.
    pub observed: Option<String>,
    pub held: bool,
}

/// What the contract decided about one stdout receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evaluation {
    pub results: Vec<RequirementResult>,
    /// `None` when every rule held; otherwise the first failure.
    pub refusal: Option<GateRefusal>,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn is_integer_literal(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

fn bounded_u64(
    object: &serde_json::Map<String, Value>,
    key: &str,
    max: u64,
) -> Result<u64, GateRefusal> {
    let invalid = || {
        GateRefusal::new(
            "CONTRACT_INVALID",
            format!("{key} must be an integer in 1..={max}"),
        )
    };
    let Some(Value::Number(number)) = object.get(key) else {
        return Err(invalid());
    };
    let text = number.to_string();
    if !is_integer_literal(&text) || text.starts_with('-') {
        return Err(invalid());
    }
    let value: u64 = text.parse().map_err(|_| invalid())?;
    if value == 0 || value > max {
        return Err(invalid());
    }
    Ok(value)
}

fn safe_relative_path(text: &str) -> bool {
    !text.is_empty()
        && !text.starts_with('/')
        && !text.starts_with('\\')
        && !text.contains(':')
        && text
            .split(['/', '\\'])
            .all(|part| !part.is_empty() && part != "." && part != "..")
}

fn parse_requirement(index: usize, value: &Value) -> Result<Requirement, GateRefusal> {
    let invalid =
        |detail: &str| GateRefusal::new("CONTRACT_INVALID", format!("require[{index}]: {detail}"));
    let Value::Object(rule) = value else {
        return Err(invalid("must be an object"));
    };
    let pointer = match rule.get("pointer") {
        Some(Value::String(text)) if text.starts_with('/') => text.clone(),
        _ => return Err(invalid("pointer must be a JSON Pointer starting with /")),
    };
    let mut chosen = Vec::new();
    for key in rule.keys() {
        match key.as_str() {
            "pointer" => {}
            "equals" | "kind" | "equals_sha256_of_file" => chosen.push(key.as_str()),
            other => return Err(invalid(&format!("unknown key {other}"))),
        }
    }
    if chosen.len() != 1 {
        return Err(invalid(
            "needs exactly one of equals, kind, equals_sha256_of_file",
        ));
    }
    let parsed = match (chosen[0], &rule[chosen[0]]) {
        ("equals", Value::Number(n)) if is_integer_literal(&n.to_string()) => {
            Rule::Equals(Value::Number(n.clone()))
        }
        ("equals", Value::Number(_)) => {
            return Err(invalid(
                "equals admits integer literals only, never a decimal",
            ))
        }
        ("equals", scalar @ (Value::String(_) | Value::Bool(_) | Value::Null)) => {
            Rule::Equals(scalar.clone())
        }
        ("equals", _) => return Err(invalid("equals must be a string, boolean, null or integer")),
        ("kind", Value::String(text)) => Rule::Kind(
            ValueKind::parse(text).ok_or_else(|| invalid("kind is not in the closed set"))?,
        ),
        ("equals_sha256_of_file", Value::String(path)) if safe_relative_path(path) => {
            Rule::EqualsSha256OfFile(path.clone())
        }
        ("equals_sha256_of_file", _) => {
            return Err(invalid(
                "equals_sha256_of_file must be a relative path without . or ..",
            ))
        }
        _ => return Err(invalid("kind must be text")),
    };
    Ok(Requirement {
        pointer,
        rule: parsed,
    })
}

/// Parse a contract from its exact bytes. Fails closed on any departure.
pub fn parse_contract(bytes: &[u8]) -> Result<Contract, GateRefusal> {
    let value = model_json::decode(bytes, model_json::GATE_PAYLOAD)
        .map_err(|refusal| GateRefusal::new("CONTRACT_INVALID", refusal.detail))?;
    let Value::Object(object) = value else {
        return Err(GateRefusal::new(
            "CONTRACT_INVALID",
            "the contract must be a JSON object",
        ));
    };
    if let Some(key) = object
        .keys()
        .find(|key| !CONTRACT_KEYS.contains(&key.as_str()))
    {
        return Err(GateRefusal::new(
            "CONTRACT_INVALID",
            format!("unknown key {key}"),
        ));
    }
    if object.get("schema_version") != Some(&Value::String(CONTRACT_SCHEMA.into())) {
        return Err(GateRefusal::new(
            "CONTRACT_INVALID",
            format!("schema_version must be {CONTRACT_SCHEMA}"),
        ));
    }
    if object.get("stdout_format") != Some(&Value::String("json-object".into())) {
        return Err(GateRefusal::new(
            "CONTRACT_INVALID",
            "stdout_format must be json-object",
        ));
    }
    let contract_id = match object.get("contract_id") {
        Some(Value::String(text)) if !text.trim().is_empty() => text.clone(),
        _ => {
            return Err(GateRefusal::new(
                "CONTRACT_INVALID",
                "contract_id must be non-empty text",
            ))
        }
    };
    let timeout_ms = bounded_u64(&object, "timeout_ms", MAX_TIMEOUT_MS)?;
    let max_stdout_bytes = bounded_u64(&object, "max_stdout_bytes", MAX_STDOUT_BYTES)?;
    let rules = match object.get("require") {
        Some(Value::Array(items)) if !items.is_empty() => items,
        _ => {
            return Err(GateRefusal::new(
                "CONTRACT_INVALID",
                "require must be a non-empty array",
            ))
        }
    };
    let require = rules
        .iter()
        .enumerate()
        .map(|(index, rule)| parse_requirement(index, rule))
        .collect::<Result<Vec<_>, _>>()?;
    let descent_gate_request = match object.get("descent_gate_request") {
        None | Some(Value::Null) => None,
        Some(val @ Value::Object(_)) => {
            // Validate the embedded request up front: a malformed object (for example `{}`)
            // is a contract error, never a silently skipped gate.
            let embedded_bytes = serde_json::to_vec(val).map_err(|err| {
                GateRefusal::new(
                    "CONTRACT_INVALID",
                    format!("descent_gate_request is not serializable: {err}"),
                )
            })?;
            crate::descent_gate::parse_descent_gate_request_json(&embedded_bytes).map_err(
                |err| {
                    GateRefusal::new(
                        "CONTRACT_INVALID",
                        format!("descent_gate_request is invalid: {err}"),
                    )
                },
            )?;
            Some(val.clone())
        }
        Some(_) => {
            return Err(GateRefusal::new(
                "CONTRACT_INVALID",
                "descent_gate_request must be a JSON object",
            ))
        }
    };
    Ok(Contract {
        contract_id,
        timeout_ms,
        max_stdout_bytes,
        require,
        descent_gate_request,
        sha256: sha256_hex(bytes),
    })
}

fn compact(value: &Value) -> String {
    // Numerals stay as their source text under `arbitrary_precision`.
    serde_json::to_string(value).unwrap_or_else(|_| "\"<unencodable>\"".into())
}

fn describe(rule: &Rule) -> (String, String) {
    match rule {
        Rule::Equals(value) => ("equals".into(), compact(value)),
        Rule::Kind(kind) => ("kind".into(), kind.name().into()),
        Rule::EqualsSha256OfFile(path) => ("equals_sha256_of_file".into(), path.clone()),
    }
}

/// Evaluate a stdout receipt against the contract.
///
/// `file_sha256` returns the hex digest of a named relative file, or a refusal
/// when it cannot be read; the binary reads the real file, tests inject bytes.
pub fn evaluate(
    contract: &Contract,
    stdout: &[u8],
    file_sha256: &dyn Fn(&str) -> Result<String, GateRefusal>,
) -> Evaluation {
    let mut results = Vec::new();
    let mut refusal = None;
    if stdout.len() as u64 > contract.max_stdout_bytes {
        let detail = format!(
            "{} bytes exceed the declared {}",
            stdout.len(),
            contract.max_stdout_bytes
        );
        return Evaluation {
            results,
            refusal: Some(GateRefusal::new("RECEIPT_TOO_LARGE", detail)),
        };
    }
    let receipt = match model_json::decode(stdout, model_json::GATE_PAYLOAD) {
        Ok(Value::Object(object)) => Value::Object(object),
        Ok(_) => {
            return Evaluation {
                results,
                refusal: Some(GateRefusal::new(
                    "RECEIPT_NOT_OBJECT",
                    "stdout is JSON but not an object",
                )),
            }
        }
        Err(error) => {
            return Evaluation {
                results,
                refusal: Some(GateRefusal::new(
                    "RECEIPT_NOT_JSON",
                    format!("{}: {}", error.code, error.detail),
                )),
            }
        }
    };
    for requirement in &contract.require {
        let (rule, expected) = describe(&requirement.rule);
        let observed = receipt.pointer(&requirement.pointer);
        let (held, failure) = match (&requirement.rule, observed) {
            (_, None) => (
                false,
                GateRefusal::new("RECEIPT_FIELD_MISSING", requirement.pointer.clone()),
            ),
            (Rule::Equals(want), Some(got)) => (
                values_equal(want, got),
                GateRefusal::new(
                    "RECEIPT_FIELD_MISMATCH",
                    format!(
                        "{} is {}, contract requires {}",
                        requirement.pointer,
                        compact(got),
                        expected
                    ),
                ),
            ),
            (Rule::Kind(kind), Some(got)) => (
                kind.holds(got),
                GateRefusal::new(
                    "RECEIPT_FIELD_KIND",
                    format!(
                        "{} is {}, contract requires a {}",
                        requirement.pointer,
                        compact(got),
                        kind.name()
                    ),
                ),
            ),
            (Rule::EqualsSha256OfFile(path), Some(got)) => match file_sha256(path) {
                Ok(digest) => (
                    got == &Value::String(digest.clone()),
                    GateRefusal::new(
                        "RECEIPT_NOT_FOR_FILE",
                        format!(
                            "{} is {}, but {} has SHA-256 {}",
                            requirement.pointer,
                            compact(got),
                            path,
                            digest
                        ),
                    ),
                ),
                Err(error) => (false, error),
            },
        };
        results.push(RequirementResult {
            pointer: requirement.pointer.clone(),
            rule,
            expected,
            observed: observed.map(compact),
            held,
        });
        if !held && refusal.is_none() {
            refusal = Some(failure);
        }
    }
    Evaluation { results, refusal }
}

fn values_equal(want: &Value, got: &Value) -> bool {
    match (want, got) {
        // Compare integer literals by text: no numeral is ever converted.
        (Value::Number(a), Value::Number(b)) => a.to_string() == b.to_string(),
        _ => want == got,
    }
}

/// What happened to the verifier process.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
///
/// The gate retains at most the contract's `max_stdout_bytes` of stdout (and a
/// fixed bound of stderr) while it drains the pipes. `stdout_sha256` and
/// `stdout_hex` cover the retained bytes; they are the whole stream exactly
/// when `stdout_bytes_seen` equals the retained length. `capture_complete` is
/// false when a pipe was still open after the gate had killed the group and
/// every process re-parented to it: something the verifier started is outside
/// the gate's reach. `timed_out` is only the clock: the run passed
/// `deadline_ms` before the verifier exited and its output closed.
/// `detached_processes_killed` counts live processes that had left the group
/// and were killed through the subreaper (Linux).
pub struct VerifierRecord {
    pub argv: Vec<String>,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub elapsed_ms: u64,
    pub stdout_bytes_seen: u64,
    pub stderr_bytes_seen: u64,
    pub capture_complete: bool,
    pub detached_processes_killed: u32,
    pub deadline_ms: u64,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    pub stdout_hex: String,
}

/// The gate's own stdout. Field order is fixed by the struct.
///
/// `outcome` and `accepted` use the typed checker dialect Woland's native
/// gates already read (`ACCEPTED`/`REJECTED`). `mathematical_acceptance` is
/// deliberately absent: a contract match is not mathematical acceptance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GateReceipt {
    pub schema_version: &'static str,
    pub outcome: &'static str,
    pub accepted: bool,
    pub gate_outcome: &'static str,
    pub reason: Option<String>,
    pub contract_id: String,
    pub contract_sha256: String,
    pub verifier: VerifierRecord,
    pub requirements: Vec<RequirementResult>,
    pub authority_effect: &'static str,
    pub scope: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub descent_gate: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub summary_collapse_blocked: Option<bool>,
}

pub const SCOPE: &str =
    "Declared receipt fields of one verifier run; not mathematical acceptance, not authorization.";

fn decide_base(
    contract: &Contract,
    verifier: VerifierRecord,
    stdout: &[u8],
    evaluation: Option<Evaluation>,
) -> GateReceipt {
    let (gate_outcome, reason, requirements) = if !verifier.capture_complete {
        let clock = if verifier.timed_out {
            "after"
        } else {
            "before"
        };
        (
            "CONTAINMENT_ESCAPED",
            Some(format!(
                "CONTAINMENT_ESCAPED: a process outside the gate's reach still held the verifier's output {clock} the {} ms deadline",
                contract.timeout_ms
            )),
            Vec::new(),
        )
    } else if verifier.timed_out {
        (
            "VERIFIER_TIMEOUT",
            Some(format!(
                "VERIFIER_TIMEOUT: exceeded {} ms",
                contract.timeout_ms
            )),
            Vec::new(),
        )
    } else if verifier.exit_code != Some(0) {
        let code = verifier
            .exit_code
            .map_or("signal".to_owned(), |c| c.to_string());
        (
            "VERIFIER_FAILED",
            Some(format!("VERIFIER_FAILED: exit {code}")),
            Vec::new(),
        )
    } else if verifier.stdout_bytes_seen > contract.max_stdout_bytes {
        let detail = format!(
            "RECEIPT_TOO_LARGE: {} bytes exceed the declared {}",
            verifier.stdout_bytes_seen, contract.max_stdout_bytes
        );
        ("CHECK_OUTPUT_REFUSED", Some(detail), Vec::new())
    } else {
        let evaluation = evaluation.unwrap_or_else(|| {
            evaluate(contract, stdout, &|path| {
                Err(GateRefusal::new("RECEIPT_FILE_UNREADABLE", path.to_owned()))
            })
        });
        match evaluation.refusal {
            None => ("CHECK_OUTPUT_CONFIRMED", None, evaluation.results),
            Some(refusal) => (
                "CHECK_OUTPUT_REFUSED",
                Some(refusal.text()),
                evaluation.results,
            ),
        }
    };
    let accepted = gate_outcome == "CHECK_OUTPUT_CONFIRMED";
    GateReceipt {
        schema_version: RECEIPT_SCHEMA,
        outcome: if accepted { "ACCEPTED" } else { "REJECTED" },
        accepted,
        gate_outcome,
        reason,
        contract_id: contract.contract_id.clone(),
        contract_sha256: contract.sha256.clone(),
        verifier,
        requirements,
        authority_effect: "None",
        scope: SCOPE,
        descent_gate: None,
        summary_collapse_blocked: None,
    }
}

/// Rejects a receipt with a typed descent-gate refusal when a required or embedded
/// descent request is missing or invalid.
pub fn refuse_receipt_for_descent_error(
    mut receipt: GateReceipt,
    code: &str,
    detail: &str,
) -> GateReceipt {
    receipt.accepted = false;
    receipt.outcome = "REJECTED";
    receipt.gate_outcome = "DESCENT_GATE_REFUSED";
    receipt.reason = Some(format!("DESCENT_GATE_REFUSED ({code}): {detail}"));
    receipt.summary_collapse_blocked = Some(true);
    receipt
}

/// The gate's decision once the verifier has run (or failed to).
///
/// If the contract carries an embedded `descent_gate_request`, this entry point routes
/// automatically through [`decide_with_descent_gate`] over the pinned `17dab78b` snapshot
/// so any report collision or parity/terms failure rejects the receipt.
pub fn decide(
    contract: &Contract,
    verifier: VerifierRecord,
    stdout: &[u8],
    evaluation: Option<Evaluation>,
) -> GateReceipt {
    let base = decide_base(contract, verifier, stdout, evaluation);
    let Some(ref raw_req) = contract.descent_gate_request else {
        return base;
    };
    let bytes = match serde_json::to_vec(raw_req) {
        Ok(b) => b,
        Err(err) => {
            return refuse_receipt_for_descent_error(
                base,
                "DESCENT_GATE_REQUEST_INVALID",
                &err.to_string(),
            );
        }
    };
    let (request, snapshot, mem_reader, _) =
        match crate::descent_gate::parse_descent_gate_request_json(&bytes) {
            Ok(parsed) => parsed,
            Err(err) => {
                return refuse_receipt_for_descent_error(
                    base,
                    "DESCENT_GATE_REQUEST_INVALID",
                    &err,
                );
            }
        };
    apply_descent_gate_to_receipt(base, &request, &snapshot, &mem_reader).check_output
}

/// Exit status for a receipt: 0 confirmed, 1 any refusal. Usage errors use 2.
pub fn exit_status(receipt: &GateReceipt) -> u8 {
    u8::from(!receipt.accepted)
}

/// Check-output receipt coupled to the authoritative Stage A / Stage B descent gate.
/// Absence of a valid positive certificate blocks summary collapse on the output path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DescentBoundGateReceipt {
    pub check_output: GateReceipt,
    pub descent_gate: Value,
    pub summary_collapse_blocked: bool,
    pub authority_effect: &'static str,
}

fn apply_descent_gate_to_receipt(
    mut receipt: GateReceipt,
    descent_request: &crate::descent_gate::DescentGateRequest,
    snapshot: &crate::descent_gate::PinnedTermsSnapshot,
    reader: &dyn crate::descent_gate::ReceiptByteReader,
) -> DescentBoundGateReceipt {
    let decision = crate::descent_gate::evaluate_descent_gate(descent_request, snapshot, reader);
    let descent_json = decision.to_strict_jcs().to_serde_value();
    let summary_collapse_blocked = match &decision {
        crate::abstention_receipt::GateDecision::Admitted { .. } => !receipt.accepted,
        crate::abstention_receipt::GateDecision::Refused {
            receipt: abstention,
        } => {
            if receipt.accepted {
                receipt.accepted = false;
                receipt.outcome = "REJECTED";
                receipt.gate_outcome = "DESCENT_GATE_REFUSED";
                receipt.reason = Some(format!(
                    "DESCENT_GATE_REFUSED ({}): {}",
                    abstention.reason_variant,
                    abstention.reason.code()
                ));
            }
            true
        }
    };
    receipt.descent_gate = Some(descent_json.clone());
    receipt.summary_collapse_blocked = Some(summary_collapse_blocked);
    DescentBoundGateReceipt {
        check_output: receipt,
        descent_gate: descent_json,
        summary_collapse_blocked,
        authority_effect: "None",
    }
}

/// Decides a verifier run AND runs the authoritative Rust descent/parity gate before
/// permitting summary collapse.
///
/// When the contract embeds its own `descent_gate_request`, the externally supplied
/// `descent_request` must commit to the same normalized request (`request_sha256`);
/// otherwise the receipt is rejected with `DESCENT_CONTRACT_REQUEST_CONFLICT`, so an external
/// request can never bypass the contract's embedded descent gate.
pub fn decide_with_descent_gate(
    contract: &Contract,
    verifier: VerifierRecord,
    stdout: &[u8],
    evaluation: Option<Evaluation>,
    descent_request: &crate::descent_gate::DescentGateRequest,
    snapshot: &crate::descent_gate::PinnedTermsSnapshot,
    reader: &dyn crate::descent_gate::ReceiptByteReader,
) -> DescentBoundGateReceipt {
    let base = decide_base(contract, verifier, stdout, evaluation);
    if let Some(conflict) = embedded_request_conflict(contract, descent_request) {
        return conflict_receipt(base, conflict);
    }
    apply_descent_gate_to_receipt(base, descent_request, snapshot, reader)
}

/// Returns a conflict description when the contract's embedded request is invalid or does not
/// commit to the same normalized request as `descent_request`.
fn embedded_request_conflict(
    contract: &Contract,
    descent_request: &crate::descent_gate::DescentGateRequest,
) -> Option<Value> {
    let embedded_raw = contract.descent_gate_request.as_ref()?;
    let external_sha = crate::descent_gate::compute_request_sha256(descent_request).ok();
    let embedded_sha = serde_json::to_vec(embedded_raw)
        .ok()
        .and_then(|bytes| crate::descent_gate::parse_descent_gate_request_json(&bytes).ok())
        .and_then(|(embedded, _, _, _)| {
            crate::descent_gate::compute_request_sha256(&embedded).ok()
        });
    match (&embedded_sha, &external_sha) {
        (Some(e), Some(x)) if e == x => None,
        _ => Some(serde_json::json!({
            "conflict": "DESCENT_CONTRACT_REQUEST_CONFLICT",
            "embedded_request_sha256": embedded_sha,
            "external_request_sha256": external_sha,
            "authority_effect": "None",
        })),
    }
}

fn conflict_receipt(mut receipt: GateReceipt, conflict: Value) -> DescentBoundGateReceipt {
    receipt.accepted = false;
    receipt.outcome = "REJECTED";
    receipt.gate_outcome = "DESCENT_CONTRACT_REQUEST_CONFLICT";
    receipt.reason = Some(
        "DESCENT_CONTRACT_REQUEST_CONFLICT: external descent request does not match the contract's embedded descent_gate_request".into(),
    );
    receipt.descent_gate = Some(conflict.clone());
    receipt.summary_collapse_blocked = Some(true);
    DescentBoundGateReceipt {
        check_output: receipt,
        descent_gate: conflict,
        summary_collapse_blocked: true,
        authority_effect: "None",
    }
}
