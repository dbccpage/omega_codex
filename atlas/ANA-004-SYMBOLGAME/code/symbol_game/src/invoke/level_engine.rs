//! Level Engine checks through the runtime seam. AuthorityEffect: None.
//!
//! `level_engine` takes `{"family": "ladder" | "bind" | "check", "op": ...}`
//! and answers the value `lifts::level_engine` computes for that
//! operation. `level_engine_file` carries the same request in a size- and
//! digest-bound file, for requests above the envelope ceiling. A refusal is
//! the outcome error `CODE: detail` with the Python engine's code; no answer
//! grants authority.

use std::collections::BTreeSet;
use std::io::Read;

use lifts::level_engine::{bind, checks, ladder::Fault, ladder_cert, pyjson::Refusal};
use serde_json::json;

use super::*;

fn refusal(r: Refusal) -> String {
    r.to_string()
}

fn fault(f: Fault) -> String {
    f.to_string()
}

fn text<'a>(p: &'a Value, key: &str) -> Result<&'a str, String> {
    p.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("LEVEL_ENGINE_PAYLOAD: payload.{key} must be text"))
}

fn field<'a>(p: &'a Value, key: &str) -> Result<&'a Value, String> {
    p.get(key)
        .ok_or_else(|| format!("LEVEL_ENGINE_PAYLOAD: payload.{key} is required"))
}

fn pinned(p: &Value) -> Result<ladder_cert::Pinned, String> {
    let props = field(p, "proposals")?;
    ladder_cert::load_pinned(
        props,
        field(p, "evidence")?.clone(),
        field(p, "lean")?,
        field(p, "class_doc")?.clone(),
        text(p, "class_text")?,
        field(p, "frozen")?,
    )
    .map_err(fault)
}

fn policy(p: &Value) -> BTreeSet<String> {
    p.get("policy")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

fn ladder(op: &str, p: &Value) -> Result<Value, String> {
    let props = field(p, "proposals")?;
    let pin = pinned(p)?;
    match op {
        "pin" => Ok(pin.summary()),
        "census" => Ok(json!(ladder_cert::census_agrees(
            &pin,
            field(p, "evidence")?
        )
        .map_err(fault)?)),
        "chain" => Ok(ladder_cert::chain(props, &pin).map_err(fault)?.to_wire()),
        "step" => {
            let index = field(p, "index")?
                .as_u64()
                .ok_or("LEVEL_ENGINE_PAYLOAD: index")? as usize;
            let variant = p
                .get("variant")
                .and_then(Value::as_str)
                .unwrap_or("carrier");
            Ok(
                ladder_cert::certify_step(props, index, &pin, &policy(p), variant)
                    .map_err(fault)?
                    .to_wire(),
            )
        }
        "certify" => {
            let result = ladder_cert::certify_ladder(props, &pin, &policy(p)).map_err(fault)?;
            let mut wire = result.to_wire();
            wire["verdicts"] = ladder_cert::verdicts(&result);
            wire["report"] = json!(ladder_cert::report_lines(&result));
            wire["pinned"] = pin.summary();
            if let Some(expected) = p.get("expected") {
                wire["drift"] = json!(ladder_cert::drift(&result, expected).map_err(fault)?);
            }
            Ok(wire)
        }
        other => Err(format!("UNKNOWN_LEVEL_ENGINE_OP: ladder {other}")),
    }
}

fn hex_bytes(s: &str) -> Result<Vec<u8>, String> {
    hex::decode(s).map_err(|e| format!("LEVEL_ENGINE_PAYLOAD: table_hex: {e}"))
}

fn bind_op(op: &str, p: &Value) -> Result<Value, String> {
    if op == "target" {
        let level = field(p, "level")?
            .as_i64()
            .ok_or("LEVEL_ENGINE_PAYLOAD: level")?;
        let entry = p.get("checker_sha256").and_then(Value::as_str);
        return bind::target(field(p, "checkers")?, level, entry).map_err(refusal);
    }
    let records = bind::records(field(p, "levels")?, field(p, "tree_replays")?).map_err(refusal)?;
    let listed: Vec<Value> = records
        .iter()
        .map(|r| {
            json!({"tag": r.tag, "level": r.level, "tree": r.tree, "meta": r.meta,
                        "checker": p.get("checkers").and_then(|c| bind::checker_for(c, r.level))})
        })
        .collect();
    if op == "records" {
        return Ok(json!({"records": listed}));
    }
    if op != "build" {
        return Err(format!("UNKNOWN_LEVEL_ENGINE_OP: bind {op}"));
    }
    let table = hex_bytes(text(p, "table_hex")?)?;
    let (commit, path) = bind::table_identity(field(p, "pins")?, field(p, "active_table")?, &table)
        .map_err(refusal)?;
    let empty = json!({});
    let inputs = bind::BindInputs {
        commit: &commit,
        path: &path,
        table: &table,
        fixture_rows: field(p, "fixture_rows")?,
        checkers: field(p, "checkers")?,
        checker_sha256: p.get("checker_sha256").unwrap_or(&empty),
    };
    let committed = p
        .get("committed_root")
        .and_then(Value::as_str)
        .map(std::path::Path::new);
    let (bindings, drift) = bind::build(&records, &inputs, committed).map_err(refusal)?;
    Ok(
        json!({"records": listed, "commit": commit, "path": path, "bindings": bindings, "drift": drift}),
    )
}

fn evaluate(p: &Value) -> Result<Value, String> {
    let family = text(p, "family")?;
    let op = text(p, "op")?;
    match family {
        "ladder" => ladder(op, p),
        "bind" => bind_op(op, p),
        "check" => checks::evaluate(op, p).map_err(refusal),
        other => Err(format!("UNKNOWN_LEVEL_ENGINE_FAMILY: {other}")),
    }
}

fn bound_file(p: &Value) -> Result<Value, String> {
    use sha2::{Digest, Sha256};
    let invalid = |m: String| format!("HOST_BOUND_FILE_INVALID: {m}");
    let size = p["size"]
        .as_u64()
        .filter(|s| *s <= 64 * 1024 * 1024)
        .ok_or_else(|| invalid("size".into()))?;
    let path = p["request_file"]
        .as_str()
        .ok_or_else(|| invalid("request_file".into()))?;
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .map_err(|e| invalid(e.to_string()))?
        .take(size + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| invalid(e.to_string()))?;
    let digest = format!("sha256:{}", hex::encode(Sha256::digest(&bytes)));
    if bytes.len() as u64 != size || digest != p["sha256"].as_str().unwrap_or("") {
        return Err(invalid("size or digest does not match its bytes".into()));
    }
    serde_json::from_slice(&bytes).map_err(|e| invalid(e.to_string()))
}

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let request = match action {
        "level_engine" => Ok(req.payload.clone()),
        "level_engine_file" => bound_file(&req.payload),
        other => return outcome_err(action, format!("unsupported runtime action: {other}")),
    };
    match request.and_then(|p| evaluate(&p)) {
        Ok(value) => outcome_ok(action, value),
        Err(error) => outcome_err(action, error),
    }
}
