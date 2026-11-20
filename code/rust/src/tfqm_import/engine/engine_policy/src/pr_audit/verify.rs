//! VERIFY: replay a surviving subject under a bound preflight. AuthorityEffect: None.
//!
//! Port of `verification.py` and of the checks `ExecuteVerifyWorkflow` ran
//! before calling its runtime. The preflight digest is recomputed from the
//! request and decision, so a decision flipped to ALLOW after binding is
//! refused as INVALID_PREFLIGHT. Digests are SHA-256 over the Python
//! `json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False)`
//! bytes. Refusal messages are the Python `ValueError` messages.

use super::wire::{exact_object, is_lower_hex, python_json_bytes, sha256_hex};
use super::PrAuditRefusal;
use serde_json::{json, Map, Value};

pub const VERIFY_SCHEMA: &str = "omega.policy.pr_audit.verify.v1";

const MODES: [&str; 4] = [
    "REPRODUCE_EVIDENCE",
    "CHECK_INVARIANTS",
    "DIAGNOSTIC_TRACE",
    "PARITY_ASSERTION",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub target_digest: String,
    pub mode: String,
    pub max_execution_time_ms: i64,
    pub required_fixtures: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub observed_digest: String,
    pub execution_time_ms: i64,
    pub log_digest: String,
    pub metrics: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessment {
    pub disposition: &'static str,
    pub reason_code: &'static str,
    pub target_digest: String,
    pub observation: Option<Observation>,
    pub details: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub campaign_id: String,
    pub pr_number: i64,
    pub commit_oid: String,
    pub mode: String,
    pub authority: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decision {
    pub allowed: bool,
    pub disposition: String,
    pub reason: String,
    pub policy_digest: String,
}

fn sha_field(
    map: &Map<String, Value>,
    field: &'static str,
    code: &'static str,
) -> Result<String, PrAuditRefusal> {
    match map.get(field).and_then(Value::as_str) {
        Some(text) if is_lower_hex(text, 64) => Ok(text.to_owned()),
        _ => Err(PrAuditRefusal::with_message(
            code,
            format!("{field} must be a 64-char lowercase hex SHA-256 digest"),
        )),
    }
}

fn int_field(
    map: &Map<String, Value>,
    field: &str,
    code: &'static str,
) -> Result<i64, PrAuditRefusal> {
    map.get(field)
        .and_then(Value::as_i64)
        .ok_or_else(|| PrAuditRefusal::with_message(code, format!("{field} must be an integer")))
}

fn str_field(
    map: &Map<String, Value>,
    field: &str,
    code: &'static str,
) -> Result<String, PrAuditRefusal> {
    map.get(field)
        .and_then(Value::as_str)
        .map(str::to_owned)
        .ok_or_else(|| PrAuditRefusal::with_message(code, format!("{field} must be a string")))
}

fn mode_field(map: &Map<String, Value>) -> Result<String, PrAuditRefusal> {
    match map.get("mode").and_then(Value::as_str) {
        Some(mode) if MODES.contains(&mode) => Ok(mode.to_owned()),
        _ => Err(PrAuditRefusal::with_message(
            "VERIFY_MODE_REFUSED",
            "mode is not a valid VerificationMode",
        )),
    }
}

fn string_list(value: Option<&Value>, code: &'static str) -> Result<Vec<String>, PrAuditRefusal> {
    let refusal = || PrAuditRefusal::with_message(code, "expected a list of strings");
    let Some(Value::Array(items)) = value else {
        return Err(refusal());
    };
    items
        .iter()
        .map(|item| item.as_str().map(str::to_owned).ok_or_else(refusal))
        .collect()
}

pub fn parse_expectation(value: &Value) -> Result<Expectation, PrAuditRefusal> {
    let map = exact_object(
        value,
        &[
            "target_digest",
            "mode",
            "max_execution_time_ms",
            "required_fixtures",
        ],
        "VERIFY_EXPECTATION_WIRE_REFUSED",
    )?;
    let mode = mode_field(map)?;
    let target_digest = sha_field(map, "target_digest", "VERIFY_TARGET_DIGEST_REFUSED")?;
    let budget = int_field(map, "max_execution_time_ms", "VERIFY_BUDGET_REFUSED")?;
    if budget <= 0 {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_BUDGET_REFUSED",
            "max_execution_time_ms must be positive",
        ));
    }
    Ok(Expectation {
        target_digest,
        mode,
        max_execution_time_ms: budget,
        required_fixtures: string_list(map.get("required_fixtures"), "VERIFY_FIXTURES_REFUSED")?,
    })
}

pub fn parse_observation(value: &Value) -> Result<Observation, PrAuditRefusal> {
    let map = exact_object(
        value,
        &[
            "observed_digest",
            "execution_time_ms",
            "log_digest",
            "metrics",
        ],
        "VERIFY_OBSERVATION_WIRE_REFUSED",
    )?;
    let observed_digest = sha_field(map, "observed_digest", "VERIFY_OBSERVED_DIGEST_REFUSED")?;
    let log_digest = sha_field(map, "log_digest", "VERIFY_LOG_DIGEST_REFUSED")?;
    let execution_time_ms = int_field(map, "execution_time_ms", "VERIFY_EXECUTION_TIME_REFUSED")?;
    if execution_time_ms < 0 {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_EXECUTION_TIME_REFUSED",
            "execution_time_ms must be non-negative",
        ));
    }
    let refusal =
        || PrAuditRefusal::with_message("VERIFY_METRICS_REFUSED", "metrics must be string pairs");
    let Some(Value::Array(items)) = map.get("metrics") else {
        return Err(refusal());
    };
    let mut metrics = Vec::with_capacity(items.len());
    for item in items {
        let pair = string_list(Some(item), "VERIFY_METRICS_REFUSED")?;
        let [name, value] = <[String; 2]>::try_from(pair).map_err(|_| refusal())?;
        metrics.push((name, value));
    }
    Ok(Observation {
        observed_digest,
        execution_time_ms,
        log_digest,
        metrics,
    })
}

/// Python `str.isspace` for the characters `str.strip()` removes.
fn python_space(ch: char) -> bool {
    ch.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&ch)
}

pub fn parse_request(value: &Value) -> Result<Request, PrAuditRefusal> {
    let map = exact_object(
        value,
        &[
            "campaign_id",
            "pr_number",
            "commit_oid",
            "mode",
            "authority",
        ],
        "VERIFY_REQUEST_WIRE_REFUSED",
    )?;
    let campaign_id = str_field(map, "campaign_id", "VERIFY_CAMPAIGN_REFUSED")?;
    let pr_number = int_field(map, "pr_number", "VERIFY_PR_NUMBER_REFUSED")?;
    let commit_oid = str_field(map, "commit_oid", "VERIFY_COMMIT_OID_REFUSED")?;
    let mode = mode_field(map)?;
    let authority = str_field(map, "authority", "VERIFY_AUTHORITY_REFUSED")?;
    if campaign_id.chars().all(python_space) {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_CAMPAIGN_REFUSED",
            "campaign_id cannot be blank",
        ));
    }
    if pr_number <= 0 {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_PR_NUMBER_REFUSED",
            "pr_number must be positive",
        ));
    }
    if !is_lower_hex(&commit_oid, 40) {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_COMMIT_OID_REFUSED",
            "commit_oid must be a 40-char lowercase hex commit OID",
        ));
    }
    if authority != "NONE" {
        return Err(PrAuditRefusal::with_message(
            "VERIFY_AUTHORITY_REFUSED",
            "PRA-VERIFY-001 strictly enforces authority='NONE'",
        ));
    }
    Ok(Request {
        campaign_id,
        pr_number,
        commit_oid,
        mode,
        authority,
    })
}

pub fn parse_decision(value: &Value) -> Result<Decision, PrAuditRefusal> {
    let map = exact_object(
        value,
        &["allowed", "disposition", "reason", "policy_digest"],
        "VERIFY_DECISION_WIRE_REFUSED",
    )?;
    let allowed = map.get("allowed").and_then(Value::as_bool).ok_or_else(|| {
        PrAuditRefusal::with_message("VERIFY_DECISION_REFUSED", "allowed must be a boolean")
    })?;
    Ok(Decision {
        allowed,
        disposition: str_field(map, "disposition", "VERIFY_DECISION_REFUSED")?,
        reason: str_field(map, "reason", "VERIFY_DECISION_REFUSED")?,
        policy_digest: sha_field(map, "policy_digest", "VERIFY_POLICY_DIGEST_REFUSED")?,
    })
}

fn digest_of(payload: &Value) -> Result<String, PrAuditRefusal> {
    python_json_bytes(payload)
        .map(|bytes| sha256_hex(&bytes))
        .map_err(|e| PrAuditRefusal::with_message("VERIFY_ENCODING_REFUSED", e))
}

pub fn preflight_digest(request: &Request, decision: &Decision) -> Result<String, PrAuditRefusal> {
    digest_of(&json!({
        "request": {
            "campaign_id": request.campaign_id,
            "pr_number": request.pr_number,
            "commit_oid": request.commit_oid,
            "mode": request.mode,
            "authority": request.authority,
        },
        "decision": {
            "allowed": decision.allowed,
            "disposition": decision.disposition,
            "reason": decision.reason,
            "policy_digest": decision.policy_digest,
        },
    }))
}

fn observation_wire(observation: &Observation) -> Value {
    json!({
        "observed_digest": observation.observed_digest,
        "execution_time_ms": observation.execution_time_ms,
        "log_digest": observation.log_digest,
        "metrics": observation.metrics.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
    })
}

pub fn result_digest(
    preflight: &str,
    assessment: &Assessment,
    observed_at: &str,
) -> Result<String, PrAuditRefusal> {
    digest_of(&json!({
        "preflight_digest": preflight,
        "disposition": assessment.disposition,
        "reason_code": assessment.reason_code,
        "target_digest": assessment.target_digest,
        "observation": assessment.observation.as_ref().map(observation_wire),
        "observed_at": observed_at,
    }))
}

fn refused(expectation: &Expectation, reason_code: &'static str, details: String) -> Assessment {
    Assessment {
        disposition: "REFUSED",
        reason_code,
        target_digest: expectation.target_digest.clone(),
        observation: None,
        details,
    }
}

/// Derive the disposition from the observation; the caller never names it.
pub fn assess(
    expectation: &Expectation,
    observation: Option<&Observation>,
    refusal_reason: Option<&str>,
) -> Assessment {
    if let Some(reason) = refusal_reason {
        return refused(expectation, "EXECUTION_REFUSED", reason.to_owned());
    }
    let target = expectation.target_digest.clone();
    let Some(observation) = observation else {
        return Assessment {
            disposition: "INCONCLUSIVE",
            reason_code: "RUNTIME_ERROR",
            target_digest: target,
            observation: None,
            details: "No observation recorded from verification runtime".to_owned(),
        };
    };
    let (disposition, reason_code, details) =
        if observation.execution_time_ms > expectation.max_execution_time_ms {
            (
                "DIVERGED",
                "TIMEOUT",
                format!(
                    "Execution time {}ms exceeded bound {}ms",
                    observation.execution_time_ms, expectation.max_execution_time_ms
                ),
            )
        } else if observation.observed_digest == expectation.target_digest {
            (
                "REPRODUCED",
                "EXACT_MATCH",
                "Exact byte digest equality verified".to_owned(),
            )
        } else {
            (
                "DIVERGED",
                "DIGEST_MISMATCH",
                format!(
                    "Observed digest {} did not match target {}",
                    observation.observed_digest, expectation.target_digest
                ),
            )
        };
    Assessment {
        disposition,
        reason_code,
        target_digest: target,
        observation: Some(observation.clone()),
        details,
    }
}

/// The checks run before the verification runtime may be called.
///
/// `None` means proceed; otherwise the refused assessment to record.
pub fn gate(
    request: &Request,
    decision: &Decision,
    bound_digest: &str,
    expectation: &Expectation,
    fixture_names: &[String],
) -> Result<Option<Assessment>, PrAuditRefusal> {
    if preflight_digest(request, decision)? != bound_digest {
        return Ok(Some(refused(
            expectation,
            "INVALID_PREFLIGHT",
            "Preflight digest integrity verification failed".to_owned(),
        )));
    }
    if !decision.allowed {
        return Ok(Some(refused(
            expectation,
            "EXECUTION_REFUSED",
            format!("Preflight denied: {}", decision.reason),
        )));
    }
    let missing: Vec<&str> = expectation
        .required_fixtures
        .iter()
        .filter(|name| !fixture_names.contains(name))
        .map(String::as_str)
        .collect();
    if !missing.is_empty() {
        return Ok(Some(refused(
            expectation,
            "MISSING_FIXTURES",
            format!("Missing required fixtures: {}", missing.join(", ")),
        )));
    }
    Ok(None)
}

fn assessment_wire(assessment: &Assessment) -> Value {
    json!({
        "disposition": assessment.disposition,
        "reason_code": assessment.reason_code,
        "details": assessment.details,
        "observation": assessment.observation.as_ref().map(observation_wire),
    })
}

fn bound_sha(map: &Map<String, Value>, field: &'static str) -> Result<String, PrAuditRefusal> {
    sha_field(map, field, "VERIFY_PREFLIGHT_DIGEST_REFUSED")
}

fn optional<'a>(map: &'a Map<String, Value>, field: &str) -> Option<&'a Value> {
    map.get(field).filter(|value| !value.is_null())
}

fn preflight_wire(payload: &Value) -> Result<Value, PrAuditRefusal> {
    let Value::Object(map) = payload else {
        return Err(PrAuditRefusal::code("VERIFY_REQUEST_WIRE_REFUSED"));
    };
    let allowed_keys = ["request", "decision", "preflight_digest"];
    if map.keys().any(|k| !allowed_keys.contains(&k.as_str())) {
        return Err(PrAuditRefusal::code("VERIFY_REQUEST_WIRE_REFUSED"));
    }
    let request = parse_request(map.get("request").unwrap_or(&Value::Null))?;
    let decision = parse_decision(map.get("decision").unwrap_or(&Value::Null))?;
    let digest = preflight_digest(&request, &decision)?;
    let intact = match optional(map, "preflight_digest") {
        None => Value::Null,
        Some(_) => Value::Bool(bound_sha(map, "preflight_digest")? == digest),
    };
    Ok(json!({"preflight_digest": digest, "intact": intact}))
}

fn assess_wire_inner(payload: &Value) -> Result<Value, PrAuditRefusal> {
    let map = exact_object(
        payload,
        &[
            "expectation",
            "observation",
            "refusal_reason",
            "preflight_digest",
            "observed_at",
        ],
        "VERIFY_REQUEST_WIRE_REFUSED",
    )?;
    let expectation = parse_expectation(&map["expectation"])?;
    let observation = optional(map, "observation")
        .map(parse_observation)
        .transpose()?;
    let refusal_reason = match optional(map, "refusal_reason") {
        None => None,
        Some(Value::String(text)) => Some(text.as_str()),
        Some(_) => return Err(PrAuditRefusal::code("VERIFY_REQUEST_WIRE_REFUSED")),
    };
    let preflight = bound_sha(map, "preflight_digest")?;
    let observed_at = str_field(map, "observed_at", "VERIFY_OBSERVED_AT_REFUSED")?;
    let assessment = assess(&expectation, observation.as_ref(), refusal_reason);
    Ok(json!({
        "assessment": assessment_wire(&assessment),
        "result_digest": result_digest(&preflight, &assessment, &observed_at)?,
    }))
}

fn gate_wire_inner(payload: &Value) -> Result<Value, PrAuditRefusal> {
    let map = exact_object(
        payload,
        &["preflight", "expectation", "fixture_names", "observed_at"],
        "VERIFY_REQUEST_WIRE_REFUSED",
    )?;
    let preflight = exact_object(
        &map["preflight"],
        &["request", "decision", "preflight_digest"],
        "VERIFY_PREFLIGHT_WIRE_REFUSED",
    )?;
    let request = parse_request(&preflight["request"])?;
    let decision = parse_decision(&preflight["decision"])?;
    let bound = bound_sha(preflight, "preflight_digest")?;
    let expectation = parse_expectation(&map["expectation"])?;
    let names = string_list(map.get("fixture_names"), "VERIFY_FIXTURES_REFUSED")?;
    let observed_at = str_field(map, "observed_at", "VERIFY_OBSERVED_AT_REFUSED")?;
    Ok(
        match gate(&request, &decision, &bound, &expectation, &names)? {
            None => json!({"status": "PROCEED"}),
            Some(assessment) => json!({
                "status": "REFUSED_RESULT",
                "assessment": assessment_wire(&assessment),
                "result_digest": result_digest(&bound, &assessment, &observed_at)?,
            }),
        },
    )
}

fn envelope(result: Result<Value, PrAuditRefusal>) -> Value {
    match result {
        Ok(value) => json!({
            "schema_version": VERIFY_SCHEMA,
            "status": "OK",
            "value": value,
            "authority_effect": "None",
        }),
        Err(refusal) => json!({
            "schema_version": VERIFY_SCHEMA,
            "status": "REFUSED",
            "code": refusal.code,
            "message": refusal.message,
            "authority_effect": "None",
        }),
    }
}

/// `{"request", "decision", "preflight_digest"?}` -> recomputed digest and integrity.
pub fn preflight_wire_outcome(payload: &Value) -> Value {
    envelope(preflight_wire(payload))
}

/// `{"expectation", "observation"?, "refusal_reason"?, "preflight_digest", "observed_at"}`.
pub fn assess_wire_outcome(payload: &Value) -> Value {
    envelope(assess_wire_inner(payload))
}

/// `{"preflight", "expectation", "fixture_names", "observed_at"}`.
pub fn gate_wire_outcome(payload: &Value) -> Value {
    envelope(gate_wire_inner(payload))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request() -> Request {
        Request {
            campaign_id: "c".into(),
            pr_number: 1,
            commit_oid: "1".repeat(40),
            mode: "CHECK_INVARIANTS".into(),
            authority: "NONE".into(),
        }
    }

    fn decision(allowed: bool) -> Decision {
        Decision {
            allowed,
            disposition: "ALLOW".into(),
            reason: "r".into(),
            policy_digest: "a".repeat(64),
        }
    }

    #[test]
    fn flipped_decision_breaks_the_bound_digest() {
        let expectation = Expectation {
            target_digest: "b".repeat(64),
            mode: "CHECK_INVARIANTS".into(),
            max_execution_time_ms: 1,
            required_fixtures: vec![],
        };
        let bound = preflight_digest(&request(), &decision(false)).unwrap();
        let refused = gate(&request(), &decision(true), &bound, &expectation, &[])
            .unwrap()
            .unwrap();
        assert_eq!(refused.reason_code, "INVALID_PREFLIGHT");
        let denied = gate(&request(), &decision(false), &bound, &expectation, &[])
            .unwrap()
            .unwrap();
        assert_eq!(denied.reason_code, "EXECUTION_REFUSED");
    }

    #[test]
    fn timeout_is_checked_before_digest_equality() {
        let expectation = Expectation {
            target_digest: "b".repeat(64),
            mode: "CHECK_INVARIANTS".into(),
            max_execution_time_ms: 5,
            required_fixtures: vec![],
        };
        let observation = Observation {
            observed_digest: "b".repeat(64),
            execution_time_ms: 6,
            log_digest: "c".repeat(64),
            metrics: vec![],
        };
        assert_eq!(
            assess(&expectation, Some(&observation), None).reason_code,
            "TIMEOUT"
        );
    }
}
