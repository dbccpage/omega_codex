//! Native gate summary: coverage, residuals and the all-pass verdict derived
//! from retained native envelopes. This is the single owner of that
//! derivation; Python callers compare its output and never recompute it.
//! A summary is a diagnostic projection and carries `AuthorityEffect: None`.
use crate::stage::ports::Refusal;
use crate::{intergates, primary_gates};
use serde_json::{json, Map, Value};

pub const REFERENCE_SCHEMA: &str = "woland.native-gate-reference.v1";
pub const BATCH_V2_SCHEMA: &str = "woland.native-gate-batch.v2";

const TRANSITION_KEYS: [&str; 9] = [
    "intergate_id",
    "source_gate",
    "target_gate",
    "source_status",
    "edge_status",
    "target_status",
    "attempted",
    "admitted",
    "diagnostic_path_passed",
];

fn refusal(code: &str, message: impl Into<String>) -> Refusal {
    let mut result = Refusal::new(code, format!("{code}: {}", message.into()));
    result.locus = "omega_woland.native_gate_summary".into();
    result
}

fn invalid(message: impl Into<String>) -> Refusal {
    refusal("NATIVE_GATE_SUMMARY_INPUT_INVALID", message)
}

/// Every native gate id in the declared order: primary, intergate, empirical.
pub fn native_gate_ids() -> Vec<&'static str> {
    let primary = &primary_gates::IDS;
    let split = primary.len() - 3;
    primary[..split]
        .iter()
        .chain(intergates::IDS.iter())
        .chain(primary[split..].iter())
        .copied()
        .collect()
}

fn canonical_target(target: &str) -> &str {
    if target == "PFP-07-MASTER" {
        "PFP-07-THE-MASTER"
    } else {
        target
    }
}

fn contains(required: &[Value], id: &str) -> bool {
    required.iter().any(|v| v.as_str() == Some(id))
}

/// Only a selected predicate with both selected endpoints forms a path check.
pub fn required_edges(required: &[Value]) -> Vec<&'static str> {
    intergates::endpoints()
        .filter(|(id, from, to)| {
            contains(required, id)
                && contains(required, from)
                && contains(required, canonical_target(to))
        })
        .map(|(id, _, _)| id)
        .collect()
}

fn object<'a>(value: &'a Value, what: &str) -> Result<&'a Map<String, Value>, Refusal> {
    value
        .as_object()
        .ok_or_else(|| invalid(format!("{what} must be an object")))
}

fn field<'a>(map: &'a Map<String, Value>, key: &str, what: &str) -> Result<&'a Value, Refusal> {
    map.get(key)
        .ok_or_else(|| invalid(format!("{what} lacks '{key}'")))
}

/// The text a failed envelope's error is reported as (Python `str()` parity
/// for scalars; a structured error is refused, not flattened).
fn error_text(error: Option<&Value>) -> Result<String, Refusal> {
    match error {
        None | Some(Value::Null) => Ok("None".into()),
        Some(Value::String(text)) => Ok(text.clone()),
        Some(Value::Bool(true)) => Ok("True".into()),
        Some(Value::Bool(false)) => Ok("False".into()),
        Some(Value::Number(number)) => Ok(number.to_string()),
        Some(_) => Err(invalid("an unavailable envelope's error must be a scalar")),
    }
}

fn row_status(response: &Value) -> Result<(Value, Value), Refusal> {
    let envelope = object(response, "a row response")?;
    if envelope.get("success") != Some(&Value::Bool(true)) {
        let text = error_text(envelope.get("error"))?;
        return Ok((json!("UNAVAILABLE"), Value::String(text)));
    }
    let result = object(
        field(envelope, "result", "a successful envelope")?,
        "an envelope result",
    )?;
    match result.get("refusal") {
        None | Some(Value::Null) => {}
        Some(refused) => {
            let refused = object(refused, "a native refusal")?;
            return Ok((
                json!("REFUSE"),
                field(refused, "code", "a native refusal")?.clone(),
            ));
        }
    }
    let outcome = object(
        field(result, "outcome", "an envelope result")?,
        "a gate outcome",
    )?;
    let status = field(outcome, "status", "a gate outcome")?.clone();
    let code = outcome.get("refusal_code").cloned().unwrap_or(Value::Null);
    Ok((status, code))
}

struct Outcomes {
    observed: Vec<String>,
    by_gate: Map<String, Value>,
    residuals: Vec<Value>,
}

fn row_outcomes(rows: &[Value]) -> Result<Outcomes, Refusal> {
    let mut outcomes = Outcomes {
        observed: Vec::new(),
        by_gate: Map::new(),
        residuals: Vec::new(),
    };
    for row in rows {
        let row = object(row, "a result row")?;
        let gate_id = field(row, "gate_id", "a result row")?
            .as_str()
            .ok_or_else(|| invalid("a row gate_id must be a string"))?;
        let (status, code) = row_status(field(row, "response", "a result row")?)?;
        if !outcomes.by_gate.contains_key(gate_id) {
            outcomes.observed.push(gate_id.to_owned());
        }
        outcomes.by_gate.insert(gate_id.to_owned(), status.clone());
        if status.as_str() != Some("PASS") {
            outcomes
                .residuals
                .push(json!({"gate_id": gate_id, "status": status, "code": code}));
        }
    }
    Ok(outcomes)
}

fn transition_view(edge: &Value) -> Result<Value, Refusal> {
    let edge = object(edge, "a transition")?;
    let mut view = Map::new();
    for key in TRANSITION_KEYS {
        view.insert(key.into(), field(edge, key, "a transition")?.clone());
    }
    Ok(Value::Object(view))
}

fn list<'a>(body: &'a Map<String, Value>, key: &str) -> Result<&'a [Value], Refusal> {
    match body.get(key) {
        None => Ok(&[]),
        Some(Value::Array(values)) => Ok(values),
        Some(_) => Err(invalid(format!("'{key}' must be a list"))),
    }
}

fn all_pass(
    required: &[Value],
    complete: bool,
    residuals: &[Value],
    transitions: &[Value],
) -> Result<bool, Refusal> {
    if required.is_empty() || !complete || !residuals.is_empty() {
        return Ok(false);
    }
    if transitions.len() != required_edges(required).len() {
        return Ok(false);
    }
    for edge in transitions {
        let passed = object(edge, "a transition")?.get("diagnostic_path_passed");
        match passed {
            Some(Value::Bool(true)) => {}
            Some(Value::Bool(false)) => return Ok(false),
            _ => return Err(invalid("diagnostic_path_passed must be a boolean")),
        }
    }
    Ok(true)
}

/// Derive the summary from actual envelopes, never from a saved PASS
/// assertion. A reference receipt returns its retained summary unchanged.
pub fn summarize(receipt: &Value) -> Result<Value, Refusal> {
    let empty = Map::new();
    let body = match receipt {
        Value::Null => &empty,
        other => object(other, "a native gate receipt")?,
    };
    let schema = body.get("schema_version").and_then(Value::as_str);
    if schema == Some(REFERENCE_SCHEMA) {
        return Ok(field(body, "summary", "a reference receipt")?.clone());
    }
    let outcomes = row_outcomes(list(body, "results")?)?;
    let scoped = schema == Some(BATCH_V2_SCHEMA);
    let default_required: Vec<Value> = native_gate_ids().into_iter().map(Value::from).collect();
    let applicability = if scoped {
        Some(object(
            field(body, "applicability", "a scoped batch")?,
            "applicability",
        )?)
    } else {
        None
    };
    let required: &[Value] = match applicability {
        Some(scope) => field(scope, "required", "applicability")?
            .as_array()
            .ok_or_else(|| invalid("applicability.required must be a list"))?,
        None => &default_required,
    };
    let missing: Vec<Value> = required
        .iter()
        .filter(|gate| {
            gate.as_str()
                .is_none_or(|id| !outcomes.by_gate.contains_key(id))
        })
        .cloned()
        .collect();
    let execution_complete = match body.get("execution_complete") {
        None => true,
        Some(Value::Bool(flag)) => *flag,
        Some(_) => return Err(invalid("execution_complete must be a boolean")),
    };
    let complete = missing.is_empty() && execution_complete;
    let transitions = list(body, "transitions")?;
    let views = transitions
        .iter()
        .map(transition_view)
        .collect::<Result<Vec<_>, _>>()?;
    let passed = all_pass(required, complete, &outcomes.residuals, transitions)?;
    let mut summary = Map::new();
    summary.insert("required".into(), Value::Array(required.to_vec()));
    summary.insert("observed".into(), json!(outcomes.observed));
    summary.insert("missing".into(), Value::Array(missing));
    summary.insert("outcomes".into(), Value::Object(outcomes.by_gate));
    summary.insert("residuals".into(), Value::Array(outcomes.residuals));
    summary.insert("coverage_complete".into(), Value::Bool(complete));
    summary.insert("all_pass".into(), Value::Bool(passed));
    summary.insert("transitions".into(), Value::Array(views));
    summary.insert("authority_effect".into(), json!("None"));
    if let Some(scope) = applicability {
        for key in ["not_applicable", "deferred"] {
            summary.insert(key.into(), field(scope, key, "applicability")?.clone());
        }
    }
    Ok(Value::Object(summary))
}

pub const RESIDUAL_CENSUS_SCHEMA: &str = "woland.native-gate-residual-census.v1";

/// Count a summary's gate outcomes so that an unmeasured gate is never read as
/// a failed one. HOLD means a required witness was not supplied (unmeasured);
/// UNAVAILABLE means the envelope itself failed; PASS passed; every other
/// status (REFUSE, BLOCKED, DIVERTED, ...) is a failed predicate. Required
/// gates with no row at all are counted as not run. The summary is read, not
/// re-derived. AuthorityEffect: None.
pub fn residual_census(summary: &Value) -> Result<Value, Refusal> {
    let body = object(summary, "a native gate summary")?;
    let outcomes = object(field(body, "outcomes", "a summary")?, "summary.outcomes")?;
    let required = field(body, "required", "a summary")?
        .as_array()
        .ok_or_else(|| invalid("summary.required must be a list"))?;
    let not_run = field(body, "missing", "a summary")?
        .as_array()
        .ok_or_else(|| invalid("summary.missing must be a list"))?
        .len();
    let (mut pass, mut unmeasured, mut unavailable, mut failed) = (0usize, 0usize, 0usize, 0usize);
    let mut by_status = Map::new();
    for (gate_id, status) in outcomes {
        let status = status
            .as_str()
            .ok_or_else(|| invalid(format!("the status of {gate_id} must be a string")))?;
        match status {
            "PASS" => pass += 1,
            "HOLD" => unmeasured += 1,
            "UNAVAILABLE" => unavailable += 1,
            _ => failed += 1,
        }
        let seen = by_status.get(status).and_then(Value::as_u64).unwrap_or(0);
        by_status.insert(status.to_owned(), json!(seen + 1));
    }
    Ok(json!({
        "schema_version": RESIDUAL_CENSUS_SCHEMA,
        "required_count": required.len(),
        "observed_count": outcomes.len(),
        "pass_count": pass,
        "unmeasured_count": unmeasured,
        "unavailable_count": unavailable,
        "fail_count": failed,
        "not_run_count": not_run,
        "by_status": by_status,
        "authority_effect": "None",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_census_counts_unmeasured_apart_from_failed() {
        let summary = json!({
            "required": ["A", "B", "C", "D", "E"],
            "missing": ["E"],
            "outcomes": {"A": "PASS", "B": "HOLD", "C": "REFUSE", "D": "UNAVAILABLE"},
        });
        let census = residual_census(&summary).unwrap();
        assert_eq!(census["pass_count"], json!(1));
        assert_eq!(census["unmeasured_count"], json!(1));
        assert_eq!(census["fail_count"], json!(1));
        assert_eq!(census["unavailable_count"], json!(1));
        assert_eq!(census["not_run_count"], json!(1));
        assert_eq!(census["required_count"], json!(5));
        assert_eq!(census["by_status"]["HOLD"], json!(1));
    }

    #[test]
    fn the_census_of_a_missing_receipt_has_everything_not_run() {
        let census = residual_census(&summarize(&Value::Null).unwrap()).unwrap();
        assert_eq!(census["not_run_count"], json!(35));
        assert_eq!(census["fail_count"], json!(0));
        assert_eq!(census["unmeasured_count"], json!(0));
    }

    #[test]
    fn a_census_of_a_non_string_status_is_refused() {
        let summary = json!({"required": [], "missing": [], "outcomes": {"A": 1}});
        let error = residual_census(&summary).unwrap_err();
        assert_eq!(error.code, "NATIVE_GATE_SUMMARY_INPUT_INVALID");
    }

    #[test]
    fn the_default_census_is_thirty_five_gates_in_declared_order() {
        let ids = native_gate_ids();
        assert_eq!(ids.len(), 35);
        assert_eq!(ids[21], "PFP-22-RATSLAYER");
        assert_eq!(ids[22], "PFP-IG-01-FLOW-BAND");
        assert_eq!(ids[34], "PFP-EMP-GATE-003");
    }

    #[test]
    fn a_missing_receipt_is_incomplete_and_never_passes() {
        let summary = summarize(&Value::Null).unwrap();
        assert_eq!(summary["missing"].as_array().unwrap().len(), 35);
        assert_eq!(summary["coverage_complete"], json!(false));
        assert_eq!(summary["all_pass"], json!(false));
    }

    #[test]
    fn the_full_census_has_ten_edges_and_the_master_alias_resolves() {
        let all: Vec<Value> = native_gate_ids().into_iter().map(Value::from).collect();
        assert_eq!(required_edges(&all).len(), 10);
        let without_master: Vec<Value> = all
            .iter()
            .filter(|v| v.as_str() != Some("PFP-07-THE-MASTER"))
            .cloned()
            .collect();
        assert_eq!(required_edges(&without_master).len(), 8);
    }

    #[test]
    fn a_non_boolean_path_verdict_is_refused_not_coerced() {
        let pass = json!({"success": true,
            "result": {"refusal": null, "outcome": {"status": "PASS", "refusal_code": null}}});
        let ids = ["PFP-01-HELLA", "PFP-02-KOROVIEV", "PFP-IG-01-FLOW-BAND"];
        let rows: Vec<Value> = ids
            .iter()
            .map(|id| json!({"gate_id": id, "response": pass.clone()}))
            .collect();
        let receipt = json!({
            "schema_version": BATCH_V2_SCHEMA,
            "applicability": {"required": ids, "not_applicable": [], "deferred": []},
            "results": rows,
            "transitions": [{"intergate_id": "x", "source_gate": "a", "target_gate": "b",
                "source_status": "PASS", "edge_status": "PASS", "target_status": "PASS",
                "attempted": true, "admitted": true, "diagnostic_path_passed": 1}],
        });
        let error = summarize(&receipt).unwrap_err();
        assert_eq!(error.code, "NATIVE_GATE_SUMMARY_INPUT_INVALID");
    }
}
