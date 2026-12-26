use super::{
    accounts::{nonnegative_int, payers, summarize, PHASES},
    design, digest, encoded,
    evidence::{audit, check_receipt, Field, Observation, Request},
    review_bytes, sha256, Cell, Method, PreparedProof, Result, SCHEMA,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Eq, PartialEq, Serialize)]
pub struct ReplayReport {
    pub replayed_artifacts: usize,
    design_and_accounts: &'static str,
    timings: &'static str,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RetainedArtifact {
    method: Method,
    request: Value,
    initial: Value,
    output: Value,
    messages: Value,
}

fn float_token(text: &str) -> bool {
    text.contains(['.', 'e', 'E'])
}

// Preserve Python's distinction between integers, floats, and booleans, but
// allow a different spelling of the same parsed decimal where JSON permits it.
pub(super) fn same_value(left: &Value, right: &Value) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Value::Number(left), Value::Number(right)) => {
            let a = left.as_str();
            let b = right.as_str();
            match (float_token(a), float_token(b)) {
                (false, false) => (a == "-0" && b == "0") || (a == "0" && b == "-0"),
                (true, true) => left.as_f64().zip(right.as_f64()).is_some_and(|(a, b)| {
                    a.is_finite() && b.is_finite() && a.to_bits() == b.to_bits()
                }),
                _ => false,
            }
        }
        (Value::Array(left), Value::Array(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(left, right)| same_value(left, right))
        }
        (Value::Object(left), Value::Object(right)) => {
            left.len() == right.len()
                && left.iter().all(|(key, value)| {
                    right.get(key).is_some_and(|other| same_value(value, other))
                })
        }
        _ => false,
    }
}

fn same(actual: Option<&Value>, expected: &Value, label: &str) -> Result<()> {
    if !actual.is_some_and(|value| same_value(value, expected)) {
        return Err(label.to_owned().into());
    }
    Ok(())
}

fn check_phases(row: &Value, method: Method) -> Result<()> {
    let full = method == Method::FullInformation;
    let repaired = u64::from(!full);
    let calls = [
        2,
        1 + repaired,
        repaired,
        repaired,
        1,
        1 + repaired,
        2 * u64::from(method == Method::ExecutableObligations),
        1,
    ];
    let costs = row
        .get("costs")
        .and_then(Value::as_object)
        .ok_or("cost phases")?;
    if costs.len() != PHASES.len() {
        return Err("cost phases".into());
    }
    for (phase, count) in PHASES.into_iter().zip(calls) {
        let label = phase.labels().0;
        let cost = costs
            .get(label)
            .and_then(Value::as_object)
            .ok_or("cost phases")?;
        if cost.len() != 3 || !cost.contains_key("cpu_ns") || !cost.contains_key("wall_ns") {
            return Err("cost schema".into());
        }
        same(cost.get("calls"), &json!(count), "phase call count")?;
        for metric in ["wall_ns", "cpu_ns"] {
            let value = nonnegative_int(&cost[metric])?;
            if count == 0 && value != num_bigint::BigUint::ZERO {
                return Err("uncharged phase time".into());
            }
        }
    }
    Ok(())
}

fn verify_case(
    cell: &Cell,
    index: usize,
    row: &Value,
    line: &[u8],
    proof: &PreparedProof,
) -> Result<()> {
    for (key, expected) in [
        ("artifact_line", json!(index + 1)),
        ("state_index", json!(cell.state_index)),
        ("repetition", json!(cell.repetition)),
        ("position", json!(cell.position)),
        ("method", json!(cell.method)),
    ] {
        same(row.get(key), &expected, &format!("design binding: {key}"))?;
    }
    same(
        row.get("artifact_sha256"),
        &json!(sha256(line)),
        "artifact hash",
    )?;
    let artifact: RetainedArtifact = serde_json::from_slice(line)?;
    if artifact.method != cell.method {
        return Err("method binding".into());
    }

    // Derive the public presentations and message sequence independently from the schedule.
    let source = &cell.source;
    let full = cell.method == Method::FullInformation;
    let mut final_request = Request::reserve(&source.snapshot);
    let total = Observation::seal(
        &final_request.scope,
        "total",
        Field::Total,
        json!(source.total),
    )?;
    let reserve = Observation::seal(&final_request.scope, "b", Field::B, json!(source.b))?;
    let raw = [&total, &reserve];
    let mut initial_request = final_request.clone();
    initial_request.observations = vec![total.clone()];
    let bit = Observation::seal(
        &final_request.scope,
        "repair",
        Field::BNonnegative,
        json!(source.b >= 0),
    )?;
    final_request.observations = vec![
        total.clone(),
        if full { reserve.clone() } else { bit.clone() },
    ];
    same(
        Some(&artifact.request),
        &serde_json::to_value(&final_request)?,
        "public request/evidence",
    )?;

    let delivered = if full { &raw[..] } else { &raw[..1] };
    let mut messages =
        vec![json!({"from": "collector", "to": "operator", "observations": delivered})];
    if !full {
        messages.extend([
            json!({"from": "operator", "to": "collector", "request": "b_nonnegative", "scope": final_request.scope}),
            json!({"from": "collector", "to": "operator", "observations": [bit]}),
        ]);
    }
    same(
        Some(&artifact.messages),
        &serde_json::to_value(&messages)?,
        "transcript",
    )?;
    if !audit(&final_request, &artifact.output, proof)? {
        return Err("final answer audit".into());
    }
    if full {
        same(
            Some(&artifact.initial),
            &Value::Null,
            "unexpected initial answer",
        )?;
    } else if !audit(&initial_request, &artifact.initial, proof)? {
        return Err("initial answer audit".into());
    }
    if cell.method == Method::ExecutableObligations
        && (!check_receipt(&final_request, &artifact.output, proof)?
            || !check_receipt(&initial_request, &artifact.initial, proof)?)
    {
        return Err("receipt audit".into());
    }

    let mut review_material = review_bytes(&final_request, &artifact.output)?;
    if !full {
        review_material += review_bytes(&initial_request, &artifact.initial)?;
    }
    let wire_bytes = messages.iter().try_fold(0, |total, message| {
        Ok::<_, Box<dyn std::error::Error>>(total + encoded(message)?.len())
    })?;
    let (expected, authorization) = if cell.state_index <= 100 {
        ("supported", "authorized_simulation")
    } else {
        ("refuted", "denied")
    };
    for (key, value) in [
        (
            "source_sha256",
            json!(digest(&serde_json::to_value(source)?)?),
        ),
        (
            "acquired_sha256",
            json!(digest(&serde_json::to_value(raw)?)?),
        ),
        ("acquisition_reads", json!(2)),
        ("acquired_json_bytes", json!(encoded(&raw)?.len())),
        ("repair_requests", json!(usize::from(!full))),
        ("message_count", json!(messages.len())),
        ("transmitted_json_bytes", json!(wire_bytes)),
        ("review_material_json_bytes", json!(review_material)),
        ("retained_jsonl_bytes", json!(line.len())),
        (
            "initial_verdict",
            json!((!full).then_some("underdetermined")),
        ),
        ("verdict", json!(expected)),
        ("authorization", json!(authorization)),
        ("expected", json!(expected)),
        ("expected_authorization", json!(authorization)),
        ("correct", json!(true)),
    ] {
        same(row.get(key), &value, &format!("account binding: {key}"))?;
    }
    check_phases(row, cell.method)
}

/// Recheck design coverage, evidence predicates, transcripts, account totals and receipt bytes.
/// Reconcile retained clock totals against the recorded rows.
pub fn validate_records(
    root: &Path,
    summary: &Value,
    rows: &[Value],
    artifacts: &[impl AsRef<[u8]>],
) -> Result<ReplayReport> {
    let proof = PreparedProof::check(root)?;
    proof.validate_records(summary, rows, artifacts)
}

impl PreparedProof {
    /// Validate records with a freshly prepared repository proof. The source
    /// identity remains checked at each independent audit.
    pub fn validate_records(
        &self,
        summary: &Value,
        rows: &[Value],
        artifacts: &[impl AsRef<[u8]>],
    ) -> Result<ReplayReport> {
        if summary["schema"] != SCHEMA {
            return Err("unsupported benchmark schema".into());
        }
        let repetitions = summary["repetitions"]
            .as_u64()
            .and_then(|value| usize::try_from(value).ok())
            .ok_or("repetitions must be 1..60")?;
        let seed = summary["seed"]
            .as_number()
            .ok_or("seed must be an integer")?;
        let states: Vec<i64> = Vec::deserialize(&summary["state_indices"])?;
        let schedule = design(repetitions, seed, &states)?;
        same(
            summary.get("state_count"),
            &json!(states.len()),
            "state count",
        )?;
        same(
            summary.get("payer_allocation_stipulated"),
            &payers(),
            "payers",
        )?;
        if rows.len() != schedule.len() || artifacts.len() != schedule.len() {
            return Err("design coverage".into());
        }
        for (index, ((row, artifact), cell)) in
            rows.iter().zip(artifacts).zip(&schedule).enumerate()
        {
            verify_case(cell, index, row, artifact.as_ref(), self)
                .map_err(|e| format!("benchmark row {}: {e}", index + 1))?;
        }
        same(
            summary.get("summary"),
            &summarize(rows)?,
            "summary reconciliation",
        )?;
        let prep = &summary["shared_proof_preparation"];
        nonnegative_int(&prep["wall_ns"])?;
        nonnegative_int(&prep["cpu_ns"])?;
        same(prep.get("proof"), &self.metadata, "proof preparation")?;
        Ok(ReplayReport {
            replayed_artifacts: rows.len(),
            design_and_accounts: "checked",
            timings: "retained measurements reconciled, not rerun",
        })
    }
}
