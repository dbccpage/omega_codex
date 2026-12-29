//! Host stage rules of the staged PFP pipeline. AuthorityEffect: None.
//!
//! Ported from the Python `host_stages` module: stage 1 admission, stage 8
//! selection, stage 9 receipt terminal and its obligation-rule check. Inputs
//! are host facts only (tagged Python values); the Python side still validates
//! the stage records with its models and assembles the wire records.

use serde_json::{json, Value};

use super::pyval::{Kind, PyVal};
use super::text::strip;

pub const DECLARATION_KEYS: [&str; 3] = ["grammar", "equality_test", "coefficient_profile"];
pub const OBLIGATION_CODES: [&str; 2] =
    ["ADVERSARY_CHECKED_NOTHING", "DECLARATION_FROM_MODEL_REPAIR"];

fn exact(value: &PyVal, name: &str) -> bool {
    value.type_name == name
}

fn exact_str(value: Option<&PyVal>) -> Option<&str> {
    value
        .filter(|value| exact(value, "str"))
        .and_then(PyVal::as_str)
}

fn input_err(detail: &str) -> String {
    format!("PFP_STAGE_INPUT: {detail}")
}

/// What keeps a seed declaration from admission; empty when it admits.
pub fn declaration_problems(declaration: &PyVal) -> Result<Vec<PyVal>, String> {
    if !(exact(declaration, "dict") && declaration.as_dict().is_some()) {
        return Ok(DECLARATION_KEYS.iter().map(|key| PyVal::str(key)).collect());
    }
    let mut problems: Vec<PyVal> = DECLARATION_KEYS
        .iter()
        .filter(|key| exact_str(declaration.get(key)).is_none_or(|text| strip(text).is_empty()))
        .map(|key| PyVal::str(key))
        .collect();
    let mut unknown: Vec<&PyVal> = declaration
        .as_dict()
        .unwrap_or_default()
        .iter()
        .map(|(key, _)| key)
        .filter(|key| {
            key.as_str()
                .is_none_or(|text| !DECLARATION_KEYS.contains(&text))
        })
        .collect();
    if unknown.iter().all(|key| key.as_str().is_some()) {
        unknown.sort_by(|a, b| a.as_str().cmp(&b.as_str()));
    } else if unknown.iter().all(|key| key.as_int().is_some()) {
        unknown.sort_by(|a, b| a.as_int().cmp(&b.as_int()));
    } else if unknown.len() > 1 {
        return Err("PY_TYPE_ERROR: declaration keys cannot be ordered".into());
    }
    problems.extend(
        unknown
            .into_iter()
            .map(|key| PyVal::str(&format!("UNKNOWN_DECLARATION_KEY:{}", key.py_str()))),
    );
    Ok(problems)
}

fn required<'a>(value: &'a PyVal, key: &str) -> Result<&'a PyVal, String> {
    value.get(key).ok_or_else(|| format!("PY_KEY_ERROR: {key}"))
}

/// Stage 1 admission: status, missing declarations and the proposal's declared values.
pub fn admit(declaration: &PyVal, repair: &PyVal) -> Result<Value, String> {
    let (source, proposal, missing, refused) = if repair.is_none() {
        (
            "seed",
            declaration,
            declaration_problems(declaration)?,
            false,
        )
    } else {
        let proposal = required(repair, "admission_proposal")?;
        let mut fields = Vec::new();
        for key in DECLARATION_KEYS {
            fields.push((key, required(proposal, key)?.clone()));
        }
        let mut missing = declaration_problems(&PyVal::dict(fields))?;
        match &required(proposal, "missing_declarations")?.kind {
            Kind::List(items) | Kind::Tuple(items) => missing.extend(items.iter().cloned()),
            Kind::Dict(items) => missing.extend(items.iter().map(|(key, _)| key.clone())),
            Kind::Str { value, .. } => {
                missing.extend(value.chars().map(|c| PyVal::str(&c.to_string())))
            }
            _ => return Err("PY_TYPE_ERROR: missing_declarations is not iterable".into()),
        }
        let refused = required(proposal, "status")?.as_str() == Some("refuse");
        ("model_repair", proposal, missing, refused)
    };
    let admits = missing.is_empty()
        && (repair.is_none() || required(proposal, "status")?.as_str() == Some("admit"));
    let status = if refused {
        "refuse"
    } else if admits {
        "admit"
    } else {
        "needs_declaration"
    };
    let is_dict = exact(proposal, "dict") && proposal.as_dict().is_some();
    let values: Vec<(&str, Value)> = DECLARATION_KEYS
        .iter()
        .map(|key| {
            let value = proposal
                .get(key)
                .filter(|value| is_dict && exact(value, "str"))
                .map_or_else(|| PyVal::none().encode(), PyVal::encode);
            (*key, value)
        })
        .collect();
    Ok(json!({
        "status": status,
        "declaration_source": source,
        "missing_declarations": missing.iter().map(PyVal::encode).collect::<Vec<_>>(),
        "values": values.into_iter().map(|(key, value)| json!([key, value])).collect::<Vec<_>>(),
    }))
}

/// `host_passed`: the stage 5 host verdict is PASS with exact checks passed.
pub fn host_passed(host: &PyVal) -> bool {
    host.get("host_verdict").and_then(PyVal::as_str) == Some("PASS")
        && host.get("exact_checks_passed").is_some_and(PyVal::is_true)
}

fn failure(code: &str, message: &str) -> Value {
    json!({"failure": {"code": code, "message": message}})
}

/// Stage 8: stage 5 survivors less every candidate with an open obstruction.
pub fn select(host: &PyVal, obstructed: &[PyVal]) -> Result<Value, String> {
    if !host_passed(host) {
        return Ok(failure("HOST_CHECK_FAILED", "SELECTION_WITHOUT_HOST_PASS"));
    }
    let passed: Vec<PyVal> = match host.get("surviving_candidates").map(|value| &value.kind) {
        None => Vec::new(),
        Some(Kind::List(items) | Kind::Tuple(items)) => items.clone(),
        Some(Kind::Dict(items)) => items.iter().map(|(key, _)| key.clone()).collect(),
        Some(_) => return Err("PY_TYPE_ERROR: surviving_candidates is not iterable".into()),
    };
    let survivors: Vec<PyVal> = passed
        .into_iter()
        .filter(|candidate| !obstructed.iter().any(|blocked| blocked.py_eq(candidate)))
        .collect();
    if survivors.len() > 1 {
        return Ok(failure("HOST_CHECK_FAILED", "SELECTION_NEEDS_MASTER_TURN"));
    }
    if survivors.is_empty() && obstructed.is_empty() {
        return Ok(failure("HOST_CHECK_FAILED", "SELECTION_WITHOUT_SURVIVOR"));
    }
    Ok(json!({
        "disposition": if survivors.is_empty() { "REJECT" } else { "SELECT" },
        "selected_candidate_id": survivors.first().map_or_else(|| PyVal::none().encode(), PyVal::encode),
        "survivors": survivors.iter().map(PyVal::encode).collect::<Vec<_>>(),
        "rule": "STAGE5_SURVIVORS_LESS_STAGE7_OBSTRUCTIONS",
    }))
}

/// Stage 9: the terminal and the remaining obligation codes, from host facts only.
///
/// `replay` is `None` when stage 7 has not run, else `(checked_count, has_obstruction)`.
pub fn receipt_terminal(
    host: &PyVal,
    admission: &PyVal,
    replay: Option<(u64, bool)>,
) -> (&'static str, Vec<&'static str>) {
    let mut codes = Vec::new();
    if replay.is_none_or(|(checked, _)| checked == 0) {
        codes.push(OBLIGATION_CODES[0]);
    }
    if admission.get("declaration_source").and_then(PyVal::as_str) != Some("seed") {
        codes.push(OBLIGATION_CODES[1]);
    }
    let obligations: Vec<&'static str> = OBLIGATION_CODES
        .into_iter()
        .filter(|code| codes.contains(code))
        .collect();
    let terminal = if !host_passed(host) {
        "BLOCKED_BY_EVIDENCE"
    } else if replay.is_some_and(|(_, obstructed)| obstructed) {
        "OPEN_OBSTRUCTION"
    } else if obligations.is_empty() {
        "VERIFIED"
    } else {
        "VERIFIED_WITH_RESIDUALS"
    };
    (terminal, obligations)
}

/// Stage 9 receipt decision, including the obligation-rule coverage check.
pub fn receipt(
    host: &PyVal,
    admission: &PyVal,
    replay: Option<(u64, bool)>,
    rule_keys: &[String],
) -> Value {
    let (terminal, codes) = receipt_terminal(host, admission, replay);
    let mut missing: Vec<&str> = codes
        .iter()
        .copied()
        .filter(|code| !rule_keys.iter().any(|key| key == code))
        .collect();
    missing.sort_unstable();
    missing.dedup();
    if !missing.is_empty() {
        let listed: Vec<String> = missing.iter().map(|code| format!("'{code}'")).collect();
        return failure(
            "SCHEMA_VIOLATION",
            &format!("RECEIPT_OBLIGATION_RULE_MISSING: [{}]", listed.join(", ")),
        );
    }
    json!({
        "terminal": terminal,
        "obligations": codes,
        "diagnostic_only": terminal != "VERIFIED",
    })
}

fn replay_facts(value: &Value) -> Result<Option<(u64, bool)>, String> {
    match value {
        Value::Null => Ok(None),
        Value::Object(map) => {
            let checked = map
                .get("checked_count")
                .and_then(Value::as_u64)
                .ok_or_else(|| input_err("replay.checked_count must be a count"))?;
            let obstructed = map
                .get("has_obstruction")
                .and_then(Value::as_bool)
                .ok_or_else(|| input_err("replay.has_obstruction must be a boolean"))?;
            Ok(Some((checked, obstructed)))
        }
        _ => Err(input_err("replay must be an object or null")),
    }
}

fn node(payload: &Value, key: &str) -> Result<PyVal, String> {
    PyVal::decode(
        payload
            .get(key)
            .ok_or_else(|| input_err(&format!("missing field {key}")))?,
        key,
    )
}

/// Runtime entry: `operation` selects one stage rule.
///
/// A Python `TypeError` or `KeyError` the old rule raised is answered as
/// `{"py_error": "TypeError" | "KeyError", "detail": ...}` so the adapter can
/// raise it; any other failure is a malformed request.
pub fn execute(payload: &Value) -> Result<Value, String> {
    match execute_rule(payload) {
        Err(error) if error.starts_with("PY_TYPE_ERROR: ") => {
            Ok(json!({"py_error": "TypeError", "detail": &error["PY_TYPE_ERROR: ".len()..]}))
        }
        Err(error) if error.starts_with("PY_KEY_ERROR: ") => {
            Ok(json!({"py_error": "KeyError", "detail": &error["PY_KEY_ERROR: ".len()..]}))
        }
        other => other,
    }
}

fn execute_rule(payload: &Value) -> Result<Value, String> {
    let operation = payload
        .get("operation")
        .and_then(Value::as_str)
        .ok_or_else(|| input_err("operation must be a string"))?;
    match operation {
        "admit" => admit(&node(payload, "declaration")?, &node(payload, "repair")?),
        "declaration_problems" => Ok(
            json!({"problems": declaration_problems(&node(payload, "declaration")?)?
            .iter()
            .map(PyVal::encode)
            .collect::<Vec<_>>()}),
        ),
        "select" => {
            let obstructed = node(payload, "obstructed")?;
            let items = obstructed
                .as_list()
                .ok_or_else(|| input_err("obstructed must be a list"))?;
            select(&node(payload, "host")?, items)
        }
        "receipt_terminal" => {
            let replay = replay_facts(payload.get("replay").unwrap_or(&Value::Null))?;
            let (terminal, obligations) = receipt_terminal(
                &node(payload, "host")?,
                &node(payload, "admission")?,
                replay,
            );
            Ok(json!({"terminal": terminal, "obligations": obligations}))
        }
        "receipt" => {
            let keys = payload
                .get("rule_keys")
                .and_then(Value::as_array)
                .ok_or_else(|| input_err("rule_keys must be an array"))?
                .iter()
                .map(|key| key.as_str().map(str::to_owned))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| input_err("rule_keys must be strings"))?;
            let replay = replay_facts(payload.get("replay").unwrap_or(&Value::Null))?;
            Ok(receipt(
                &node(payload, "host")?,
                &node(payload, "admission")?,
                replay,
                &keys,
            ))
        }
        _ => Err(input_err(&format!("unknown operation {operation}"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOLDEN: &str = include_str!("host_stage_golden.v1.json");

    /// Follow an answer node back into the tagged request, as the Python adapter does.
    fn resolve<'a>(request: &'a Value, node: &'a Value) -> &'a Value {
        if node["t"] != "ref" {
            return node;
        }
        let mut at = &request[node["root"].as_str().unwrap()];
        for index in node["path"].as_array().unwrap() {
            let index = index.as_u64().unwrap() as usize;
            at = if at["t"] == "dict" {
                &at["v"][index][1]
            } else {
                &at["v"][index]
            };
        }
        at
    }

    fn repr(request: &Value, node: &Value) -> String {
        PyVal::decode(resolve(request, node), "answer")
            .unwrap()
            .py_repr()
    }

    fn reprs(request: &Value, nodes: &Value) -> Vec<String> {
        nodes
            .as_array()
            .unwrap()
            .iter()
            .map(|node| repr(request, node))
            .collect()
    }

    fn list_repr(request: &Value, nodes: &Value) -> String {
        let items = nodes.as_array().unwrap().iter();
        PyVal::list(
            items
                .map(|node| PyVal::decode(resolve(request, node), "answer").unwrap())
                .collect(),
        )
        .py_repr()
    }

    #[test]
    fn every_golden_case_matches_the_python_stage_rules() {
        let golden: Value = serde_json::from_str(GOLDEN).unwrap();
        let cases = golden["cases"].as_array().unwrap();
        assert!(cases.len() > 300);
        for case in cases {
            let (request, want) = (&case["request"], &case["want"]);
            let got = execute(request).unwrap_or_else(|error| panic!("{error}: {case}"));
            if let Some(kind) = want.get("py_error") {
                assert_eq!(&got["py_error"], kind, "{case}");
                continue;
            }
            if let Some(failure) = want.get("failure") {
                assert_eq!(
                    json!([got["failure"]["code"], got["failure"]["message"]]),
                    *failure,
                    "{case}"
                );
                continue;
            }
            let ok = &want["ok"];
            match case["operation"].as_str().unwrap() {
                "declaration_problems" => {
                    assert_eq!(json!(reprs(request, &got["problems"])), *ok, "{case}")
                }
                "admit" => {
                    assert_eq!(
                        ok["status"],
                        format!("'{}'", got["status"].as_str().unwrap()),
                        "{case}"
                    );
                    assert_eq!(
                        ok["declaration_source"],
                        format!("'{}'", got["declaration_source"].as_str().unwrap()),
                        "{case}"
                    );
                    assert_eq!(
                        ok["missing_declarations"],
                        list_repr(request, &got["missing_declarations"]),
                        "{case}"
                    );
                    for pair in got["values"].as_array().unwrap() {
                        assert_eq!(
                            ok[pair[0].as_str().unwrap()],
                            repr(request, &pair[1]),
                            "{case}"
                        );
                    }
                }
                "select" => {
                    assert_eq!(ok["disposition"], got["disposition"], "{case}");
                    assert_eq!(
                        ok["selected"],
                        repr(request, &got["selected_candidate_id"]),
                        "{case}"
                    );
                    assert_eq!(
                        ok["survivors"],
                        json!(reprs(request, &got["survivors"])),
                        "{case}"
                    );
                }
                "receipt_terminal" => {
                    assert_eq!(*ok, json!([got["terminal"], got["obligations"]]), "{case}")
                }
                "receipt" => {
                    assert_eq!(ok["terminal"], got["terminal"], "{case}");
                    assert_eq!(ok["obligations"], got["obligations"], "{case}");
                    assert_eq!(ok["diagnostic_only"], got["diagnostic_only"], "{case}");
                }
                other => panic!("unknown golden operation {other}"),
            }
        }
    }

    #[test]
    fn execute_refuses_malformed_stage_requests() {
        assert!(execute(&json!({})).is_err());
        assert!(execute(&json!({"operation": "nope"})).is_err());
        assert!(execute(
            &json!({"operation": "select", "host": {"t": "none"}, "obstructed": {"t": "none"}})
        )
        .is_err());
        let bad_replay = json!({"operation": "receipt_terminal", "host": {"t": "none"}, "admission": {"t": "none"}, "replay": {"checked_count": -1, "has_obstruction": false}});
        assert!(execute(&bad_replay).is_err());
        let bad_keys = json!({"operation": "receipt", "host": {"t": "none"}, "admission": {"t": "none"}, "replay": null, "rule_keys": [1]});
        assert!(execute(&bad_keys).is_err());
    }

    fn host(pass: bool, survivors: &[&str]) -> PyVal {
        PyVal::dict(vec![
            (
                "host_verdict",
                PyVal::str(if pass { "PASS" } else { "FAIL" }),
            ),
            ("exact_checks_passed", PyVal::boolean(true)),
            (
                "surviving_candidates",
                PyVal::list(survivors.iter().map(|id| PyVal::str(id)).collect()),
            ),
        ])
    }

    #[test]
    fn admission_follows_the_declaration_rules() {
        let full = PyVal::dict(vec![
            ("grammar", PyVal::str("g")),
            ("equality_test", PyVal::str("e")),
            ("coefficient_profile", PyVal::str("c")),
        ]);
        assert!(declaration_problems(&full).unwrap().is_empty());
        let partial = PyVal::dict(vec![
            ("grammar", PyVal::str(" ")),
            ("zeta", PyVal::int(1)),
            ("alpha", PyVal::int(2)),
        ]);
        let problems: Vec<String> = declaration_problems(&partial)
            .unwrap()
            .iter()
            .map(PyVal::py_str)
            .collect();
        assert_eq!(
            problems,
            [
                "grammar",
                "equality_test",
                "coefficient_profile",
                "UNKNOWN_DECLARATION_KEY:alpha",
                "UNKNOWN_DECLARATION_KEY:zeta"
            ]
        );
        assert_eq!(declaration_problems(&PyVal::none()).unwrap().len(), 3);
        assert_eq!(admit(&full, &PyVal::none()).unwrap()["status"], "admit");
        assert_eq!(
            admit(&partial, &PyVal::none()).unwrap()["status"],
            "needs_declaration"
        );
        let repair = PyVal::dict(vec![(
            "admission_proposal",
            PyVal::dict(vec![
                ("status", PyVal::str("refuse")),
                ("grammar", PyVal::str("g")),
                ("equality_test", PyVal::str("e")),
                ("coefficient_profile", PyVal::str("c")),
                ("missing_declarations", PyVal::list(vec![])),
            ]),
        )]);
        let refused = admit(&PyVal::none(), &repair).unwrap();
        assert_eq!(refused["status"], "refuse");
        assert_eq!(refused["declaration_source"], "model_repair");
    }

    #[test]
    fn selection_and_receipt_follow_host_facts() {
        assert_eq!(
            select(&host(false, &["a"]), &[]).unwrap()["failure"]["message"],
            "SELECTION_WITHOUT_HOST_PASS"
        );
        assert_eq!(
            select(&host(true, &["a", "b"]), &[]).unwrap()["failure"]["message"],
            "SELECTION_NEEDS_MASTER_TURN"
        );
        assert_eq!(
            select(&host(true, &[]), &[]).unwrap()["failure"]["message"],
            "SELECTION_WITHOUT_SURVIVOR"
        );
        let chosen = select(&host(true, &["a", "b"]), &[PyVal::str("b")]).unwrap();
        assert_eq!(chosen["disposition"], "SELECT");
        let rejected = select(&host(true, &["b"]), &[PyVal::str("b")]).unwrap();
        assert_eq!(rejected["disposition"], "REJECT");
        let seed = PyVal::dict(vec![("declaration_source", PyVal::str("seed"))]);
        assert_eq!(
            receipt_terminal(&host(true, &[]), &seed, Some((2, false))),
            ("VERIFIED", vec![])
        );
        assert_eq!(
            receipt_terminal(&host(true, &[]), &PyVal::dict(vec![]), None),
            ("VERIFIED_WITH_RESIDUALS", OBLIGATION_CODES.to_vec())
        );
        assert_eq!(
            receipt_terminal(&host(true, &[]), &seed, Some((1, true))).0,
            "OPEN_OBSTRUCTION"
        );
        assert_eq!(
            receipt_terminal(&host(false, &[]), &seed, Some((1, true))).0,
            "BLOCKED_BY_EVIDENCE"
        );
        let missing = receipt(&host(true, &[]), &seed, None, &[]);
        assert_eq!(
            missing["failure"]["message"],
            "RECEIPT_OBLIGATION_RULE_MISSING: ['ADVERSARY_CHECKED_NOTHING']"
        );
    }
}
