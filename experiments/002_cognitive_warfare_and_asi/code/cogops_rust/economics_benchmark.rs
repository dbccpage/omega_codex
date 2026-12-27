//! Paired accounting experiment on the synthetic reserve model.

mod accounts;
mod evidence;
mod files;
mod schedule;
mod validation;

use accounts::{payers, summarize, Clock, Meter, Phase};
pub use evidence::PreparedProof;
use evidence::{answer, audit, check_receipt, Field, Observation, Request};
pub use files::{replay, write_run};
pub use schedule::{design, Cell, Method, Source, METHODS};
use serde::Serialize;
use serde_json::{json, Number, Value};
use sha2::{Digest, Sha256};
use std::{env, io, path::Path};
pub use validation::{validate_records, ReplayReport};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SCHEMA: &str = "controlled-economics/3";

fn encoded(value: &impl Serialize) -> Result<Vec<u8>> {
    // Value holds object keys in sorted order and emits compact UTF-8 JSON.
    Ok(serde_json::to_vec(&serde_json::to_value(value)?)?)
}

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn digest(value: &Value) -> Result<String> {
    Ok(crate::finite_decisions::digest(value)?)
}

pub struct Trial {
    pub row: Value,
    /// Canonical retained JSONL bytes, including the newline.
    pub artifact: Vec<u8>,
}

#[derive(Serialize)]
struct Artifact<'a> {
    method: Method,
    request: &'a Request,
    initial: &'a Option<Value>,
    output: &'a Value,
    messages: &'a [Value],
}

fn delivery(observations: &[Observation]) -> Value {
    json!({"from": "collector", "to": "operator", "observations": observations})
}

fn repair_request(request: &Request) -> Value {
    json!({"from": "operator", "to": "collector", "request": "b_nonnegative", "scope": request.scope})
}

fn repair_observation(request: &Request, reserve: i64) -> Result<Observation> {
    Observation::seal(
        &request.scope,
        "repair",
        Field::BNonnegative,
        json!(reserve >= 0),
    )
}

fn review_bytes(request: &Request, output: &Value) -> Result<usize> {
    Ok(encoded(&json!({"request": request, "output": output}))?.len())
}

fn verify_decision(
    meter: &mut Meter,
    request: &Request,
    output: &Value,
    method: Method,
    proof: &PreparedProof,
    stage: &str,
) -> Result<()> {
    if !meter.call(Phase::VerificationCommon, || audit(request, output, proof))? {
        return Err(format!("{stage} audit failed").into());
    }
    if method == Method::ExecutableObligations
        && !meter.call(Phase::VerificationReceipt, || {
            check_receipt(request, output, proof)
        })?
    {
        return Err(format!("{stage} receipt failed").into());
    }
    Ok(())
}

/// Measure one paired workflow's treatment and retain its audited artifact.
pub fn trial(source: &Source, method: Method, proof: &PreparedProof) -> Result<Trial> {
    source.validate()?;
    let mut request = Request::reserve(&source.snapshot);
    let mut meter = Meter::default();
    let raw = [
        meter.call(Phase::Acquisition, || {
            Observation::seal(&request.scope, "total", Field::Total, json!(source.total))
        })?,
        meter.call(Phase::Acquisition, || {
            Observation::seal(&request.scope, "b", Field::B, json!(source.b))
        })?,
    ];
    let full = method.is_full();
    request.observations = meter.call(Phase::Representation, || {
        Ok(if full {
            raw.to_vec()
        } else {
            raw[..1].to_vec()
        })
    })?;
    let mut messages = vec![delivery(&request.observations)];
    let initial = if full {
        None
    } else {
        let answer = meter.call(Phase::InitialDecision, || answer(&request, method, proof))?;
        if answer["result"]["verdict"] != "underdetermined" {
            return Err("unexpected initial verdict".into());
        }
        verify_decision(&mut meter, &request, &answer, method, proof, "initial")?;
        messages.push(meter.call(Phase::Repair, || {
            if method == Method::ExecutableObligations
                && answer["result"]["obligations"][0]["state"] != "open"
            {
                return Err("missing evidence obligation".into());
            }
            Ok(repair_request(&request))
        })?);
        let bit = meter.call(Phase::Representation, || {
            repair_observation(
                &request,
                raw[1].value.as_i64().expect("acquired integer reserve"),
            )
        })?;
        messages.push(delivery(std::slice::from_ref(&bit)));
        request.observations.push(bit);
        Some(answer)
    };
    let output = meter.call(Phase::FinalDecision, || answer(&request, method, proof))?;
    verify_decision(&mut meter, &request, &output, method, proof, "final")?;
    let (artifact, wire_bytes, review_material) = meter.call(Phase::Serialization, || {
        let mut artifact = encoded(&Artifact {
            method,
            request: &request,
            initial: &initial,
            output: &output,
            messages: &messages,
        })?;
        artifact.push(b'\n');
        let wire_bytes = messages.iter().try_fold(0, |total, message| {
            Ok::<_, Box<dyn std::error::Error>>(total + encoded(message)?.len())
        })?;
        let mut review_material = review_bytes(&request, &output)?;
        if let Some(initial) = &initial {
            let mut initial_request = request.clone();
            initial_request.observations.truncate(1);
            review_material += review_bytes(&initial_request, initial)?;
        }
        Ok((artifact, wire_bytes, review_material))
    })?;
    Ok(Trial {
        row: json!({
            "method": method,
            "source_sha256": digest(&serde_json::to_value(source)?)?,
            "acquired_sha256": digest(&serde_json::to_value(&raw)?)?,
            "acquisition_reads": raw.len(),
            "acquired_json_bytes": encoded(&raw)?.len(),
            "repair_requests": usize::from(initial.is_some()),
            "message_count": messages.len(),
            "transmitted_json_bytes": wire_bytes,
            "review_material_json_bytes": review_material,
            "retained_jsonl_bytes": artifact.len(),
            "artifact_sha256": sha256(&artifact),
            "initial_verdict": initial.as_ref().map(|value| &value["result"]["verdict"]),
            "verdict": output["result"]["verdict"],
            "authorization": output["result"]["authorization"],
            "costs": meter.costs(),
        }),
        artifact,
    })
}

/// Run a schedule and optionally stream each retained artifact to its caller.
pub fn run(
    root: &Path,
    repetitions: usize,
    seed: &Number,
    states: &[i64],
    mut retain: impl FnMut(&[u8]) -> io::Result<()>,
) -> Result<Value> {
    let schedule = design(repetitions, seed, states)?;
    let clock = Clock::start()?;
    let proof = PreparedProof::check(root)?;
    let (wall, cpu) = clock.elapsed()?;
    let preparation = json!({"wall_ns": wall, "cpu_ns": cpu, "proof": proof.metadata});
    let mut rows = Vec::with_capacity(schedule.len());
    for cell in schedule {
        let Trial { mut row, artifact } = trial(&cell.source, cell.method, &proof)?;
        let (expected, authorization) = if cell.state_index <= 100 {
            ("supported", "authorized_simulation")
        } else {
            ("refuted", "denied")
        };
        if row["verdict"] != expected || row["authorization"] != authorization {
            return Err("incorrect workflow result".into());
        }
        row["state_index"] = json!(cell.state_index);
        row["repetition"] = json!(cell.repetition);
        row["position"] = json!(cell.position);
        row["expected"] = json!(expected);
        row["expected_authorization"] = json!(authorization);
        row["correct"] = json!(true);
        row["artifact_line"] = json!(rows.len() + 1);
        retain(&artifact)?;
        rows.push(row);
    }
    Ok(json!({
        "schema": SCHEMA,
        "seed": seed,
        "repetitions": repetitions,
        "state_count": states.len(),
        "state_indices": states,
        "runtime": "Rust",
        "platform": env::consts::OS,
        "processor": env::consts::ARCH,
        "shared_proof_preparation": preparation,
        "payer_allocation_stipulated": payers(),
        "summary": summarize(&rows)?,
        "rows": rows,
    }))
}
