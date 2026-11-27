//! Op inventory checks OI2 to OI7 over a decoded inventory. AuthorityEffect: None.
//!
//! Moved from `skill_compiler/op_inventory_support.py::check_inventory`. Python
//! still loads the YAML (OI1), reads the coarse operad signature and checks the
//! source bindings (OI8, which reads files). The port colours are the span-sort
//! family of the colour catalog (`engine_operad_theory::ADMITTED_FINITE_COLOURS`),
//! so a port such as `Witness`, which that family does not list, is refused.
//! Messages keep the Python text, including the planar term errors.

use crate::compose::{python_list_repr, python_repr};
use engine_operad_theory::ADMITTED_FINITE_COLOURS;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
struct Inventory {
    #[serde(default)]
    subcolours: BTreeMap<String, Vec<String>>,
    skills: Vec<Skill>,
}

#[derive(Deserialize)]
struct Skill {
    skill_id: String,
    ops: Vec<Op>,
    #[serde(default)]
    anti_ops: Vec<AntiOp>,
    wiring: Value,
}

#[derive(Clone, Deserialize)]
struct Op {
    op_id: String,
    #[serde(default)]
    inputs: Vec<String>,
    output: String,
}

#[derive(Deserialize)]
struct AntiOp {
    op_id: String,
    guards: String,
    slot: u64,
    inspects: String,
}

fn finding(code: &str, place: &str, message: String) -> Value {
    json!({"code": code, "where": place, "message": message})
}

fn admitted(colour: &str) -> bool {
    ADMITTED_FINITE_COLOURS.contains(&colour)
}

fn port_error(port: &str, subcolours: &BTreeMap<String, Vec<String>>) -> Option<String> {
    let (colour, sub) = port.split_once('.').unwrap_or((port, ""));
    if !admitted(colour) {
        return Some(format!(
            "{}: {} is not an admitted colour",
            python_repr(port),
            python_repr(colour)
        ));
    }
    let declared = subcolours
        .get(colour)
        .is_some_and(|s| s.iter().any(|x| x == sub));
    if !sub.is_empty() && !declared {
        return Some(format!(
            "{}: subcolour {} is not declared under {colour}",
            python_repr(port),
            python_repr(sub)
        ));
    }
    None
}

fn leaves(wire: &Value, out: &mut Vec<String>) {
    match wire {
        Value::String(port) => out.push(port.clone()),
        Value::Object(node) => {
            if let Some(Value::Array(args)) = node.get("args") {
                args.iter().for_each(|a| leaves(a, out));
            }
        }
        _ => {}
    }
}

fn wired_ops(wire: &Value, out: &mut BTreeSet<String>) {
    if let Value::Object(node) = wire {
        if let Some(op) = node.get("op").and_then(Value::as_str) {
            out.insert(op.to_owned());
        }
        if let Some(Value::Array(args)) = node.get("args") {
            args.iter().for_each(|a| wired_ops(a, out));
        }
    }
}

/// Python `str(exc).strip("'\"")`.
fn stripped(text: String) -> String {
    text.trim_matches(|c| c == '\'' || c == '"').to_owned()
}

/// Build the wiring as `planar` did: (name, colour) of the root, or the error text.
fn term(wire: &Value, ops: &BTreeMap<String, Op>) -> Result<(String, String), String> {
    if let Some(port) = wire.as_str() {
        return Ok((format!("input:{port}"), port.to_owned()));
    }
    let op_id = wire.get("op").and_then(Value::as_str).unwrap_or_default();
    let Some(op) = ops.get(op_id) else {
        let message = format!("wiring names undeclared op {}", python_repr(op_id));
        return Err(stripped(python_repr(&message)));
    };
    let mut children = Vec::new();
    for arg in wire
        .get("args")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[])
    {
        children.push(term(arg, ops)?);
    }
    if children.len() != op.inputs.len() {
        return Err(format!(
            "OPERAD_ERROR: Arity mismatch in {op_id}: expected {}, got {}",
            op.inputs.len(),
            children.len()
        ));
    }
    for (slot, ((name, colour), expected)) in children.iter().zip(&op.inputs).enumerate() {
        if colour != expected {
            return Err(stripped(format!(
                "OPERAD_ERROR: Color mismatch at slot {slot} of {}: expected {}, got {} from {}",
                python_repr(op_id),
                python_repr(expected),
                python_repr(colour),
                python_repr(name)
            )));
        }
    }
    Ok((op_id.to_owned(), op.output.clone()))
}

/// Python `str()` of a JSON value read from the coarse signature.
fn python_text(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Array(items) if items.iter().all(Value::is_string) => {
            let strings: Vec<String> = items
                .iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect();
            python_list_repr(&strings)
        }
        other => other.to_string(),
    }
}

fn base_colour(port: &str) -> &str {
    port.split_once('.').map_or(port, |(c, _)| c)
}

fn skill_findings(skill: &Skill, inv: &Inventory, coarse: &Value) -> Vec<Value> {
    let place = skill.skill_id.as_str();
    let mut out = Vec::new();
    let mut wire_leaves = Vec::new();
    leaves(&skill.wiring, &mut wire_leaves);
    let mut ports: Vec<&str> = Vec::new();
    for op in &skill.ops {
        ports.extend(op.inputs.iter().map(String::as_str));
        ports.push(&op.output);
    }
    ports.extend(skill.anti_ops.iter().map(|a| a.inspects.as_str()));
    ports.extend(wire_leaves.iter().map(String::as_str));
    let mut seen = BTreeSet::new();
    for port in ports {
        if seen.insert(port) {
            if let Some(error) = port_error(port, &inv.subcolours) {
                out.push(finding("OI2_PORT", place, error));
            }
        }
    }
    let ops: BTreeMap<String, Op> = skill
        .ops
        .iter()
        .map(|o| (o.op_id.clone(), o.clone()))
        .collect();
    let root = match term(&skill.wiring, &ops) {
        Ok(root) => Some(root),
        Err(error) => {
            out.push(finding("OI4_WIRING", place, error));
            None
        }
    };
    match (coarse.get(place), root) {
        (None, _) => out.push(finding(
            "OI5_REFINES",
            place,
            "no coarse op in operad_signature.json".to_owned(),
        )),
        (Some(op), Some((_, colour))) => {
            let bases: Vec<String> = wire_leaves
                .iter()
                .map(|p| base_colour(p).to_owned())
                .collect();
            let sources = op.get("source_colours").cloned().unwrap_or(Value::Null);
            if json!(bases) != sources {
                out.push(finding(
                    "OI5_REFINES",
                    place,
                    format!(
                        "tree takes {}, coarse op takes {}",
                        python_list_repr(&bases),
                        python_text(&sources)
                    ),
                ));
            }
            let target = op.get("target_colour").cloned().unwrap_or(Value::Null);
            if json!(base_colour(&colour)) != target {
                out.push(finding(
                    "OI5_REFINES",
                    place,
                    format!(
                        "tree yields {colour}, coarse op yields {}",
                        python_text(&target)
                    ),
                ));
            }
        }
        (Some(_), None) => {}
    }
    let mut wired = BTreeSet::new();
    wired_ops(&skill.wiring, &mut wired);
    let declared: BTreeSet<&String> = skill.ops.iter().map(|o| &o.op_id).collect();
    for unused in declared.into_iter().filter(|id| !wired.contains(*id)) {
        out.push(finding(
            "OI6_UNUSED_OP",
            place,
            format!("{unused} is not wired"),
        ));
    }
    for anti in &skill.anti_ops {
        let message = match ops.get(&anti.guards) {
            None => Some(format!("guards unknown op {}", anti.guards)),
            Some(g) => match usize::try_from(anti.slot)
                .ok()
                .and_then(|s| g.inputs.get(s))
            {
                None => Some(format!("{} has no slot {}", anti.guards, anti.slot)),
                Some(port) if *port != anti.inspects => Some(format!(
                    "inspects {}, slot {} of {} is {port}",
                    anti.inspects, anti.slot, anti.guards
                )),
                Some(_) => None,
            },
        };
        if let Some(message) = message {
            out.push(finding("OI7_ANTI_OP", &anti.op_id, message));
        }
    }
    out
}

/// Runtime entry: `{inventory_json, subcolour_order, coarse}`.
///
/// Answers `{"global": [...], "skills": [[...], ...]}`: the inventory-wide findings,
/// then one list per skill in inventory order (Python appends its OI8 findings there).
pub fn check_request(payload: &Value) -> Result<Value, String> {
    let text = payload
        .get("inventory_json")
        .and_then(Value::as_str)
        .ok_or("OP_INVENTORY_REQUEST_INVALID: inventory_json must be text")?;
    let inv: Inventory =
        serde_json::from_str(text).map_err(|e| format!("OP_INVENTORY_REQUEST_INVALID: {e}"))?;
    let order: Vec<String> = match payload.get("subcolour_order") {
        None => inv.subcolours.keys().cloned().collect(),
        Some(v) => serde_json::from_value(v.clone())
            .map_err(|e| format!("OP_INVENTORY_REQUEST_INVALID: subcolour_order: {e}"))?,
    };
    let coarse = payload.get("coarse").cloned().unwrap_or_else(|| json!({}));
    if !coarse.is_object() {
        return Err("OP_INVENTORY_REQUEST_INVALID: coarse must be an object".into());
    }
    let mut global = Vec::new();
    for colour in &order {
        if !admitted(colour) {
            global.push(finding(
                "OI2_PORT",
                "subcolours",
                format!("{} is not admitted", python_repr(colour)),
            ));
        }
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for skill in &inv.skills {
        let ids = skill.ops.iter().map(|o| o.op_id.as_str());
        for id in ids.chain(skill.anti_ops.iter().map(|a| a.op_id.as_str())) {
            *counts.entry(id).or_insert(0) += 1;
        }
    }
    for (id, count) in counts.into_iter().filter(|(_, c)| *c > 1) {
        global.push(finding(
            "OI3_DUPLICATE_OP",
            id,
            format!("declared {count} times"),
        ));
    }
    let skills: Vec<Value> = inv
        .skills
        .iter()
        .map(|s| Value::Array(skill_findings(s, &inv, &coarse)))
        .collect();
    Ok(json!({"global": global, "skills": skills}))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(inputs: &str, wiring: Value, coarse: Value) -> Value {
        let inv = json!({"schema_version": "omega.oewas.op_inventory.v3",
            "subcolours": {"Audit": ["x"], "Witness": ["y"]},
            "skills": [{"skill_id": "s", "wiring": wiring,
                "ops": [{"op_id": "a", "inputs": [inputs], "output": "Audit.x"},
                        {"op_id": "b", "inputs": ["Code"], "output": "Code"}],
                "anti_ops": [{"op_id": "g", "guards": "a", "slot": 1, "inspects": "Code"}]}]});
        json!({"inventory_json": inv.to_string(), "subcolour_order": ["Witness", "Audit"],
               "coarse": coarse})
    }

    #[test]
    fn findings_keep_python_codes_and_text() {
        let coarse = json!({"s": {"source_colours": ["Code"], "target_colour": "Audit"}});
        let out = check_request(&request(
            "Witness",
            json!({"op": "a", "args": ["Code"]}),
            coarse,
        ))
        .unwrap();
        assert_eq!(
            out["global"],
            json!([{"code": "OI2_PORT", "where": "subcolours", "message": "'Witness' is not admitted"}])
        );
        let codes: Vec<&str> = out["skills"][0]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["code"].as_str().unwrap())
            .collect();
        assert_eq!(
            codes,
            ["OI2_PORT", "OI4_WIRING", "OI6_UNUSED_OP", "OI7_ANTI_OP"]
        );
        assert_eq!(
            out["skills"][0][1]["message"],
            "OPERAD_ERROR: Color mismatch at slot 0 of 'a': expected 'Witness', got 'Code' from 'input:Code"
        );
        assert_eq!(out["skills"][0][3]["message"], "a has no slot 1");
    }

    #[test]
    fn undeclared_op_and_refinement_messages() {
        let out =
            check_request(&request("Code", json!({"op": "zz", "args": []}), json!({}))).unwrap();
        assert_eq!(
            out["skills"][0][0]["message"],
            "wiring names undeclared op 'zz"
        );
        let coarse = json!({"s": {"source_colours": ["Paper"], "target_colour": "Code"}});
        let out = check_request(&request(
            "Code",
            json!({"op": "a", "args": ["Code"]}),
            coarse,
        ))
        .unwrap();
        let messages: Vec<&str> = out["skills"][0]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["message"].as_str().unwrap())
            .collect();
        assert_eq!(
            messages[..2],
            [
                "tree takes ['Code'], coarse op takes ['Paper']",
                "tree yields Audit.x, coarse op yields Code"
            ]
        );
    }
}
