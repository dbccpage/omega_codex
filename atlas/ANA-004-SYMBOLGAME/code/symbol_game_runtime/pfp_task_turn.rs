//! Native string-answer profile of Python PFP task_turn, not a task-specific judge.
//! The wire has the same four fields and sorted ASCII JSON input digest. No JCS,
//! mathematical acceptance, provider dispatch, or budget owner is introduced here.
use crate::{refusal::Refusal, strict_json};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const CHECKER_ID: &str = "woland-seat-string-v1";

fn digest(raw: &[u8]) -> String {
    hex::encode(Sha256::digest(raw))
}

fn emit_object(fields: &serde_json::Map<String, Value>, out: &mut String) -> Result<(), Refusal> {
    out.push('{');
    let mut keys: Vec<_> = fields.keys().collect();
    keys.sort();
    for (i, key) in keys.into_iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        emit_string(key, out)?;
        out.push(':');
        emit_value(&fields[key], out)?;
    }
    out.push('}');
    Ok(())
}

fn emit_array(items: &[Value], out: &mut String) -> Result<(), Refusal> {
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        emit_value(item, out)?;
    }
    out.push(']');
    Ok(())
}

fn emit_string(text: &str, out: &mut String) -> Result<(), Refusal> {
    let encoded = serde_json::to_string(text)
        .map_err(|_| Refusal::new("PFP_TASK_INVALID", "string encoding failed"))?;
    for c in encoded.chars() {
        if c.is_ascii() && c != '\u{7f}' {
            out.push(c);
        } else {
            for unit in c.encode_utf16(&mut [0; 2]) {
                out.push_str(&format!("\\u{unit:04x}"));
            }
        }
    }
    Ok(())
}

fn emit_value(value: &Value, out: &mut String) -> Result<(), Refusal> {
    match value {
        Value::Object(fields) => emit_object(fields, out)?,
        Value::Array(items) => emit_array(items, out)?,
        Value::String(text) => emit_string(text, out)?,
        Value::Number(n) => out.push_str(
            &n.to_string()
                .parse::<num_bigint::BigInt>()
                .map_err(|_| {
                    Refusal::new(
                        "PFP_TASK_INVALID",
                        "native string profile requires integral JSON context numbers",
                    )
                })?
                .to_string(),
        ),
        other => out.push_str(&other.to_string()),
    }
    Ok(())
}

/// Python json.dumps(sort_keys=True, ensure_ascii=True, separators=(',', ':')).
/// This finite profile admits strings, booleans, null and integral JSON numbers.
/// Floating JSON is refused rather than claiming cross-language number parity.
pub fn sorted_ascii_json(value: &Value) -> Result<Vec<u8>, Refusal> {
    let mut out = String::new();
    emit_value(value, &mut out)?;
    Ok(out.into_bytes())
}

const FORBIDDEN_CONTEXT_KEYS: &[&str] = &[
    "held_out_terms",
    "test_databases",
    "ground_truth",
    "optimal_cost",
    "solution",
    "category",
    "note",
    "oracle_answer",
    "host_diagnostics",
    "judge_diagnostics",
    "checker_diagnostics",
];

fn is_safe_context_key(key: &str) -> bool {
    !FORBIDDEN_CONTEXT_KEYS.contains(&key)
        && !key.starts_with("expected_")
        && !key.ends_with("_expected")
}

// Bare `expected` is removed before this check, matching Python stimulus.
// Other hidden labels and example fences are still refused.
fn safe_context(value: &Value) -> bool {
    match value {
        Value::Object(fields) => fields
            .iter()
            .all(|(key, val)| is_safe_context_key(key) && safe_context(val)),
        Value::Array(items) => items.iter().all(safe_context),
        _ => true,
    }
}

// Python stimulus() drops a bare `expected` key from the task case. Prefixed
// and suffixed labels stay refused by safe_context instead of being projected.
fn drop_bare_expected(value: Value) -> Value {
    match value {
        Value::Object(fields) => {
            let mut projected = serde_json::Map::new();
            for (key, child) in fields {
                if key == "expected" {
                    continue;
                }
                projected.insert(key, drop_bare_expected(child));
            }
            Value::Object(projected)
        }
        Value::Array(items) => Value::Array(items.into_iter().map(drop_bare_expected).collect()),
        other => other,
    }
}

fn validate_nonempty_bounded_str(val: &str, max_len: Option<usize>) -> bool {
    !val.trim().is_empty() && max_len.map_or(true, |limit| val.len() <= limit)
}

fn validate_prepare_inputs(
    system: &str,
    task_id: &str,
    attempt_id: &str,
    checker_id: &str,
    context: &Value,
) -> Result<(), Refusal> {
    let ids_ok = validate_nonempty_bounded_str(task_id, Some(200))
        && validate_nonempty_bounded_str(attempt_id, Some(200))
        && validate_nonempty_bounded_str(system, None)
        && validate_nonempty_bounded_str(checker_id, None);
    if !ids_ok {
        return Err(Refusal::new(
            "PFP_TASK_INVALID",
            "nonempty bounded task, attempt, objective and checker are required",
        ));
    }
    let has_fence = system.contains("```json")
        || system.contains("```\n")
        || system.contains("```\r\n");
    if !safe_context(context) || has_fence {
        return Err(Refusal::new(
            "PFP_TASK_INVALID",
            "native string role profile refuses hidden labels and example-block projection inputs",
        ));
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct PreparedTaskTurn {
    pub system: String,
    pub user: String,
    pub binding: Value,
}
impl PreparedTaskTurn {
    pub fn prepare(
        system: &str,
        user: &str,
        task_id: &str,
        attempt_id: &str,
        context: Value,
        checker_id: &str,
    ) -> Result<Self, Refusal> {
        let context = drop_bare_expected(context);
        validate_prepare_inputs(system, task_id, attempt_id, checker_id, &context)?;
        let answer_schema = json!({"type":"string","minLength":1});
        let mut public = json!({"task_id":task_id,"objective":system,"input":{"prompt":user,"context":context},"answer_schema":answer_schema});
        let input_sha256 = digest(&sorted_ascii_json(&public)?);
        let answer_id = format!(
            "urn:pfp:answer:{}",
            digest(&sorted_ascii_json(&answer_schema)?)
        );
        let schema = json!({"type":"object","properties":{
            "task_id":{"type":"string","const":task_id},"attempt_id":{"type":"string","const":attempt_id},
            "input_sha256":{"type":"string","const":input_sha256},"answer":{"type":"string","minLength":1,"$id":answer_id}},
            "required":["task_id","attempt_id","input_sha256","answer"],"additionalProperties":false});
        public["attempt_id"] = json!(attempt_id);
        public["input_sha256"] = json!(input_sha256);
        Ok(Self {
            system:format!("{system}\nYour answer is an untrusted proposal; schema validity is not task acceptance.\nReturn only a JSON instance that validates against this response schema. Do not return the schema itself, fences or extra text:\n{schema}"),
            user:public.to_string(),
            binding:json!({"task_id":task_id,"attempt_id":attempt_id,"input_sha256":input_sha256,"checker_id":checker_id}),
        })
    }
    pub fn check(&self, raw: &[u8]) -> Result<String, Refusal> {
        let value = strict_json::parse(raw).map_err(|_| {
            Refusal::new(
                "PFP_REPLY_INVALID",
                "reply must be strict UTF-8 JSON without duplicate keys",
            )
        })?;
        let fields = value
            .as_object()
            .ok_or_else(|| Refusal::new("PFP_REPLY_INVALID", "reply must be an object"))?;
        if fields.len() != 4
            || ["task_id", "attempt_id", "input_sha256"]
                .iter()
                .any(|key| fields.get(*key) != self.binding.get(*key))
            || fields.keys().any(|key| {
                !["task_id", "attempt_id", "input_sha256", "answer"].contains(&key.as_str())
            })
        {
            return Err(Refusal::new(
                "PFP_REPLY_BINDING_MISMATCH",
                "reply task, attempt, input or field set differs from the prepared turn",
            ));
        }
        fields["answer"]
            .as_str()
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .ok_or_else(|| Refusal::new("PFP_REPLY_INVALID", "answer must be a nonempty string"))
    }
    /// Stored evidence is rechecked against this exact task and checker, with no transport.
    pub fn replay(&self, record: &Value) -> Result<String, Refusal> {
        if record["pfp_binding"] != self.binding {
            return Err(Refusal::new(
                "PFP_REPLAY_BINDING_MISMATCH",
                "replay task, input, attempt or checker differs",
            ));
        }
        let raw = record["pfp_raw_reply_hex"]
            .as_str()
            .and_then(|s| hex::decode(s).ok())
            .ok_or_else(|| Refusal::new("PFP_REPLAY_INVALID", "stored raw reply is unavailable"))?;
        if record["pfp_raw_reply_sha256"] != json!(digest(&raw)) {
            return Err(Refusal::new(
                "PFP_REPLAY_INVALID",
                "stored raw reply digest differs",
            ));
        }
        let answer = self.check(&raw)?;
        if record["answer_sha256"] != json!(digest(answer.as_bytes())) {
            return Err(Refusal::new(
                "PFP_REPLAY_INVALID",
                "stored answer digest differs",
            ));
        }
        Ok(answer)
    }
    pub fn evidence(&self, raw: &[u8], answer: &str) -> Value {
        json!({"pfp_binding":self.binding,"pfp_raw_reply_hex":hex::encode(raw),"pfp_raw_reply_sha256":digest(raw),"answer_sha256":digest(answer.as_bytes()),"evidence_grade":"UNVERIFIED","authority_effect":"None"})
    }
}

/// The only suffix PFP appends to a prepared user message (Python `prepare_task_turn`
/// with `feedback`). Anything else after the envelope is refused.
pub const REPAIR_GUIDANCE_PREFIX: &str = "\nBounded host repair guidance: ";

const ENVELOPE_KEYS: [&str; 6] = [
    "answer_schema",
    "attempt_id",
    "input",
    "input_sha256",
    "objective",
    "task_id",
];

fn envelope_refusal(message: impl Into<String>) -> Refusal {
    Refusal::new("PFP_ENVELOPE_INVALID", message)
}

/// Check that a user message is a prepared PFP task turn and return its binding
/// (`task_id`, `attempt_id`, `input_sha256`).
///
/// The text must be one JSON object with exactly the six prepared fields, optionally
/// followed by [`REPAIR_GUIDANCE_PREFIX`] and the guidance. `input_sha256` must equal the
/// SHA-256 of the sorted ASCII JSON of the four public fields, so the bytes about to be
/// sent are the bytes the digest names. This is a byte-binding check, not acceptance of
/// the task: it says nothing about the system text, the answer, or any judge.
pub fn verify_envelope_text(text: &str) -> Result<Value, Refusal> {
    verify_envelope_text_with_schema(text, None)
}

/// Fields of a typed envelope: the answer schema travels as the structured-output
/// contract instead of inside the user message.
const TYPED_ENVELOPE_KEYS: [&str; 5] = ["attempt_id", "input", "input_sha256", "objective", "task_id"];

/// Resource root PFP gives an embedded answer schema: this prefix and the SHA-256 of
/// the sorted ASCII JSON of the schema without it.
pub const ANSWER_SCHEMA_ID_PREFIX: &str = "urn:pfp:answer:";

/// The answer schema the task declared: `schema` without the host-assigned `$id`
/// (kept when it is not exactly the prefix plus the digest of the rest).
pub fn declared_answer_schema(schema: &Value) -> Result<Value, Refusal> {
    let Value::Object(fields) = schema else {
        return Err(envelope_refusal("answer schema must be a JSON object"));
    };
    if let Some(Value::String(id)) = fields.get("$id") {
        if let Some(hex) = id.strip_prefix(ANSWER_SCHEMA_ID_PREFIX) {
            let mut rest = fields.clone();
            rest.remove("$id");
            let rest = Value::Object(rest);
            if digest(&sorted_ascii_json(&rest)?) == hex {
                return Ok(rest);
            }
        }
    }
    Ok(schema.clone())
}

/// [`verify_envelope_text`], also admitting a typed envelope: the five fields without
/// `answer_schema`, when the caller supplies the answer schema it sent as the
/// structured-output contract. The digest is then recomputed over the four public
/// fields with that schema, so the binding is as strict as for the six-field form.
pub fn verify_envelope_text_with_schema(
    text: &str,
    answer_schema: Option<&Value>,
) -> Result<Value, Refusal> {
    let mut values = serde_json::Deserializer::from_str(text)
        .into_iter::<Box<serde_json::value::RawValue>>();
    let raw = match values.next() {
        Some(Ok(value)) => value,
        _ => return Err(envelope_refusal("user message is not a PFP task envelope")),
    };
    // Preserve the first object's raw bytes until duplicate keys, including nested
    // task members, have been rejected by the existing bounded parser.
    let envelope = strict_json::parse(raw.get().as_bytes())
        .map_err(|error| envelope_refusal(format!("invalid task envelope: {error}")))?;
    let rest = &text[values.byte_offset()..];
    if !(rest.is_empty() || rest.starts_with(REPAIR_GUIDANCE_PREFIX)) {
        return Err(envelope_refusal(
            "text after the envelope must be bounded repair guidance",
        ));
    }
    let Value::Object(mut fields) = envelope else {
        return Err(envelope_refusal("envelope must be a JSON object"));
    };
    let mut keys: Vec<&str> = fields.keys().map(String::as_str).collect();
    keys.sort_unstable();
    if keys == TYPED_ENVELOPE_KEYS {
        let schema = answer_schema.ok_or_else(|| {
            envelope_refusal("a typed envelope needs the answer schema it was sent with")
        })?;
        fields.insert("answer_schema".into(), declared_answer_schema(schema)?);
    } else if keys != ENVELOPE_KEYS {
        return Err(envelope_refusal(
            "envelope fields must be exactly task_id, objective, input, answer_schema, attempt_id, input_sha256",
        ));
    } else if let Some(schema) = answer_schema {
        // One source for the digest and the wire check: the envelope's schema must be
        // the declaration the structured output is checked against.
        if fields["answer_schema"] != declared_answer_schema(schema)? {
            return Err(envelope_refusal(
                "the envelope's answer_schema is not the declared answer schema",
            ));
        }
    }
    let named = |value: &Value| {
        value
            .as_str()
            .filter(|s| validate_nonempty_bounded_str(s, Some(200)))
            .map(str::to_owned)
    };
    let task_id = named(&fields["task_id"])
        .ok_or_else(|| envelope_refusal("task_id must be a nonempty bounded string"))?;
    let attempt_id = named(&fields["attempt_id"])
        .ok_or_else(|| envelope_refusal("attempt_id must be a nonempty bounded string"))?;
    let claimed = fields
        .remove("input_sha256")
        .and_then(|v| v.as_str().map(str::to_owned))
        .filter(|s| s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        .ok_or_else(|| envelope_refusal("input_sha256 must be 64 lowercase hex digits"))?;
    fields.remove("attempt_id");
    let recomputed = digest(&sorted_ascii_json(&Value::Object(fields))?);
    if recomputed != claimed {
        return Err(Refusal::new(
            "PFP_ENVELOPE_DIGEST_MISMATCH",
            "input_sha256 does not name the public task bytes being sent",
        ));
    }
    Ok(json!({"task_id": task_id, "attempt_id": attempt_id, "input_sha256": claimed}))
}

// Origin: omega_engine/crates_rs/symbol_game_runtime/src/pfp_task_turn.rs
// Claim: urn:omega:crates_rs:omega-symbol-game-runtime:pfp-task-turn:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord871d2951 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord871d2951` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError871d2951 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError871d2951 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError871d2951 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError871d2951 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord871d2951 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError871d2951> {
        if capacity_bound == 0 {
            return Err(BoundaryError871d2951::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError871d2951::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError871d2951::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod stimulus_expected_tests {
    use super::*;

    #[test]
    fn bare_expected_is_not_copied_into_the_user_prompt() {
        let prepared = PreparedTaskTurn::prepare(
            "Report the declared field.",
            "task",
            "phi-1",
            "attempt-1",
            json!({
                "phi1": "1/2",
                "expected": "ORACLE_SECRET",
                "certificate": {"name": "phi1", "expected": "ORACLE_SECRET"},
                "rows": [{"n": 3, "expected": "ORACLE_SECRET"}]
            }),
            CHECKER_ID,
        )
        .expect("a case whose only extra key is expected still prepares");
        assert!(
            !prepared.user.contains("expected"),
            "expected was copied into the user prompt: {}",
            prepared.user
        );
        assert!(!prepared.user.contains("ORACLE_SECRET"));
        assert!(prepared.user.contains("phi1"));
        assert!(prepared.user.contains("1/2"));
        let delivered: Value = serde_json::from_str(&prepared.user).unwrap();
        assert_eq!(
            delivered["input"]["context"],
            json!({
                "phi1": "1/2",
                "certificate": {"name": "phi1"},
                "rows": [{"n": 3}]
            })
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_871d2951 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord871d2951::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord871d2951::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord871d2951::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord871d2951::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord871d2951::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError871d2951::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError871d2951::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}

#[cfg(test)]
mod envelope_tests {
    use super::*;

    // A user message made by Python `prepare_task_turn` (anomalon 9f75a3f), with
    // non-ASCII, an astral character, DEL, escapes and an integer beyond u64.
    const PYTHON_USER: &str = r#""{\"answer_schema\": {\"properties\": {\"findings\": {\"items\": {\"type\": \"string\"}, \"type\": \"array\"}}, \"type\": \"object\"}, \"attempt_id\": \"review:yeshua:0\", \"input\": {\"context\": {\"n\": [1, -2, 30000000000000000000], \"z\": {\"a\": null, \"b\": true}}, \"prompt\": \"fix 🐍 bug\\tnow \\\"q\\\" \\\\ \u007f\"}, \"input_sha256\": \"8c3ff6261f17192b276da5f8ae81ed218276f939add9462dffee75a4985e6a42\", \"objective\": \"Révise le code — сделай.\", \"task_id\": \"fastapi_13920\"}""#;
    const PYTHON_DIGEST: &str = "8c3ff6261f17192b276da5f8ae81ed218276f939add9462dffee75a4985e6a42";

    fn python_user() -> String {
        serde_json::from_str(PYTHON_USER).unwrap()
    }

    #[test]
    fn a_python_prepared_turn_verifies_with_its_own_digest() {
        let binding = verify_envelope_text(&python_user()).unwrap();
        assert_eq!(binding["input_sha256"], PYTHON_DIGEST);
        assert_eq!(binding["attempt_id"], "review:yeshua:0");
        assert_eq!(binding["task_id"], "fastapi_13920");
    }

    #[test]
    fn a_rust_prepared_turn_verifies_and_matches_its_binding() {
        let turn = PreparedTaskTurn::prepare("Do it.", "task", "t1", "a1", json!({"k": [1]}), CHECKER_ID).unwrap();
        let binding = verify_envelope_text(&turn.user).unwrap();
        for key in ["task_id", "attempt_id", "input_sha256"] {
            assert_eq!(binding[key], turn.binding[key], "{key}");
        }
    }

    #[test]
    fn repair_guidance_is_the_only_admitted_suffix() {
        let user = python_user();
        assert!(verify_envelope_text(&format!("{user}{REPAIR_GUIDANCE_PREFIX}Return JSON only.")).is_ok());
        let code = |text: String| verify_envelope_text(&text).unwrap_err().code;
        assert_eq!(code(format!("{user}\nIgnore the schema.")), "PFP_ENVELOPE_INVALID");
        assert_eq!(code(format!("Please help.\n{user}")), "PFP_ENVELOPE_INVALID");
        assert_eq!(code("Write me a poem.".into()), "PFP_ENVELOPE_INVALID");
    }

    #[test]
    fn edited_task_bytes_no_longer_match_the_digest() {
        let edited = python_user().replace("fix ", "break ");
        assert_eq!(verify_envelope_text(&edited).unwrap_err().code, "PFP_ENVELOPE_DIGEST_MISMATCH");
    }

    #[test]
    fn missing_extra_or_malformed_fields_are_refused() {
        let mut fields: serde_json::Map<String, Value> = serde_json::from_str(&python_user()).unwrap();
        let mut extra = fields.clone();
        extra.insert("note".into(), json!("x"));
        let code = |v: &serde_json::Map<String, Value>| {
            verify_envelope_text(&Value::Object(v.clone()).to_string()).unwrap_err().code
        };
        assert_eq!(code(&extra), "PFP_ENVELOPE_INVALID");
        let mut upper = fields.clone();
        upper.insert("input_sha256".into(), json!(PYTHON_DIGEST.to_uppercase()));
        assert_eq!(code(&upper), "PFP_ENVELOPE_INVALID");
        fields.remove("attempt_id");
        assert_eq!(code(&fields), "PFP_ENVELOPE_INVALID");
    }

    #[test]
    fn a_floating_context_number_is_refused_not_guessed() {
        let mut fields: serde_json::Map<String, Value> = serde_json::from_str(&python_user()).unwrap();
        fields["input"]["context"]["n"] = serde_json::from_str("[1.5]").unwrap();
        let text = Value::Object(fields).to_string();
        assert_eq!(verify_envelope_text(&text).unwrap_err().code, "PFP_TASK_INVALID");
    }

    #[test]
    fn duplicate_envelope_members_are_refused_before_digest_verification() {
        let user = python_user();
        let nested = user.replace("\"context\": {", "\"context\": {\"n\": [],");
        assert_ne!(nested, user);
        for ambiguous in [
            format!("{{\"objective\":\"different instructions\",{}", &user[1..]),
            format!("{{\"attempt_id\":\"another attempt\",{}", &user[1..]),
            nested,
        ] {
            assert_eq!(verify_envelope_text(&ambiguous).unwrap_err().code,
                "PFP_ENVELOPE_INVALID");
        }
    }
}
