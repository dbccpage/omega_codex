//! C005 decode-control checks. AuthorityEffect: None.
//!
//! Three exact host checks for Challenge C005, ported from the retired Python
//! `decode_controls` package:
//!
//! * `verify_consistency`: an integer potential certificate satisfies every edge
//!   `pi(v) - pi(u) == c_uv`, or an INCONSISTENT verdict is backed by a
//!   contradictory closed walk found by independent propagation.
//! * `verify_cycle_repair`: repaired claims sum to zero, the declared weighted L1
//!   cost matches the host value, and optimality against `|sum| * min(w)`.
//! * `validate_schema`: the answer-shape screen for both answer schemas.
//!
//! Inputs arrive as a tagged value tree ([`PyValue`]) that keeps dict order and
//! the caller's type names, so the messages match the retired rule; the frozen
//! capture `tests/engine_certifiers/fixtures/c005_decode_checks_golden.json` holds
//! them equal. Integer text longer than 4300 digits is refused as the retired rule's
//! interpreter refused it. All arithmetic is exact (`BigInt`).

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use serde_json::{json, Value};
use std::collections::HashMap;

/// The digit ceiling the retired rule's integer parser enforced.
pub const MAX_INT_TEXT_DIGITS: usize = 4300;

/// One caller value: its kind, and the caller's type name when it is a subtype.
#[derive(Debug, Clone, PartialEq)]
pub struct PyValue {
    pub kind: Kind,
    pub subtype: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    None,
    Bool(bool),
    Int(BigInt),
    Float(String),
    Str(String),
    List(Vec<PyValue>),
    Tuple(Vec<PyValue>),
    Dict(Vec<(PyValue, PyValue)>),
    Other { text: String, repr: String },
}

/// The outcome of a consistency or cycle-repair check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckResult {
    pub is_valid: bool,
    pub is_optimal: bool,
    pub calculated_cost: Option<BigInt>,
    pub error_message: Option<String>,
}

fn refused(message: impl Into<String>) -> CheckResult {
    CheckResult {
        is_valid: false,
        is_optimal: false,
        calculated_cost: None,
        error_message: Some(message.into()),
    }
}

fn accepted() -> CheckResult {
    CheckResult {
        is_valid: true,
        is_optimal: true,
        calculated_cost: None,
        error_message: None,
    }
}

impl PyValue {
    /// Decode `{"k": kind, "v": payload, "type"?: name}`.
    pub fn from_wire(node: &Value) -> Result<Self, String> {
        let kind_name = node
            .get("k")
            .and_then(Value::as_str)
            .ok_or("node.k missing")?;
        let v = node.get("v");
        let list = |v: Option<&Value>| -> Result<Vec<PyValue>, String> {
            v.and_then(Value::as_array)
                .ok_or("node.v must be an array")?
                .iter()
                .map(PyValue::from_wire)
                .collect()
        };
        let text = |v: Option<&Value>| -> Result<String, String> {
            Ok(v.and_then(Value::as_str)
                .ok_or("node.v must be text")?
                .to_owned())
        };
        let kind = match kind_name {
            "none" => Kind::None,
            "bool" => Kind::Bool(v.and_then(Value::as_bool).ok_or("node.v must be a bool")?),
            "int" => Kind::Int(
                text(v)?
                    .parse::<BigInt>()
                    .map_err(|_| "node.v must be decimal integer text")?,
            ),
            "float" => Kind::Float(text(v)?),
            "str" => Kind::Str(text(v)?),
            "list" => Kind::List(list(v)?),
            "tuple" => Kind::Tuple(list(v)?),
            "dict" => Kind::Dict(
                v.and_then(Value::as_array)
                    .ok_or("node.v must be an array of pairs")?
                    .iter()
                    .map(|pair| match pair.as_array().map(Vec::as_slice) {
                        Some([key, value]) => {
                            Ok((PyValue::from_wire(key)?, PyValue::from_wire(value)?))
                        }
                        _ => Err("dict entry must be a [key, value] pair".to_owned()),
                    })
                    .collect::<Result<_, String>>()?,
            ),
            "other" => {
                let field = |name: &str| -> Result<String, String> {
                    Ok(node
                        .get(name)
                        .and_then(Value::as_str)
                        .ok_or(format!("other node needs {name}"))?
                        .to_owned())
                };
                return Ok(PyValue {
                    kind: Kind::Other {
                        text: field("str")?,
                        repr: field("repr")?,
                    },
                    subtype: Some(field("type")?),
                });
            }
            other => return Err(format!("unknown node kind {other}")),
        };
        let subtype = match node.get("type") {
            None => None,
            Some(Value::String(name)) => Some(name.clone()),
            Some(_) => return Err("node.type must be text".to_owned()),
        };
        Ok(PyValue { kind, subtype })
    }

    fn exact(&self) -> bool {
        self.subtype.is_none()
    }

    fn as_str(&self) -> Option<&str> {
        match &self.kind {
            Kind::Str(text) => Some(text),
            _ => None,
        }
    }

    fn exact_str(&self) -> Option<&str> {
        self.as_str().filter(|_| self.exact())
    }

    fn exact_int(&self) -> Option<&BigInt> {
        match &self.kind {
            Kind::Int(value) if self.exact() => Some(value),
            _ => None,
        }
    }

    fn exact_list(&self) -> Option<&[PyValue]> {
        match &self.kind {
            Kind::List(items) if self.exact() => Some(items),
            _ => None,
        }
    }

    fn dict(&self) -> Option<&[(PyValue, PyValue)]> {
        match &self.kind {
            Kind::Dict(entries) => Some(entries),
            _ => None,
        }
    }

    fn get(&self, key: &str) -> Option<&PyValue> {
        self.dict()?
            .iter()
            .find(|(k, _)| k.as_str() == Some(key))
            .map(|(_, v)| v)
    }

    /// The caller's `type(x)` text.
    pub fn type_text(&self) -> String {
        if let Some(name) = &self.subtype {
            return name.clone();
        }
        let base = match &self.kind {
            Kind::None => "NoneType",
            Kind::Bool(_) => "bool",
            Kind::Int(_) => "int",
            Kind::Float(_) => "float",
            Kind::Str(_) => "str",
            Kind::List(_) => "list",
            Kind::Tuple(_) => "tuple",
            Kind::Dict(_) => "dict",
            Kind::Other { .. } => "object",
        };
        format!("<class '{base}'>")
    }

    /// The caller's `str(x)` text.
    pub fn text(&self) -> String {
        match &self.kind {
            Kind::Str(text) => text.clone(),
            Kind::Other { text, .. } => text.clone(),
            _ => self.repr(),
        }
    }

    /// The caller's `repr(x)` text.
    pub fn repr(&self) -> String {
        let join = |items: &[PyValue]| {
            items
                .iter()
                .map(PyValue::repr)
                .collect::<Vec<_>>()
                .join(", ")
        };
        match &self.kind {
            Kind::None => "None".to_owned(),
            Kind::Bool(true) => "True".to_owned(),
            Kind::Bool(false) => "False".to_owned(),
            Kind::Int(value) => value.to_string(),
            Kind::Float(text) => text.clone(),
            Kind::Str(text) => str_repr(text),
            Kind::List(items) => format!("[{}]", join(items)),
            Kind::Tuple(items) if items.len() == 1 => format!("({},)", items[0].repr()),
            Kind::Tuple(items) => format!("({})", join(items)),
            Kind::Dict(entries) => format!(
                "{{{}}}",
                entries
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k.repr(), v.repr()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Kind::Other { repr, .. } => repr.clone(),
        }
    }
}

fn non_printable(c: char) -> bool {
    c.is_control()
        || (c.is_whitespace() && c != ' ')
        || matches!(c, '\u{ad}' | '\u{200b}'..='\u{200f}' | '\u{2060}'..='\u{2064}' | '\u{feff}')
}

/// String repr: single quotes unless the text holds `'` and no `"`.
fn str_repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(text.len() + 2);
    out.push(quote);
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c if (c as u32) < 0x7f => out.push(c),
            c if non_printable(c) => {
                let n = c as u32;
                if n <= 0xff {
                    out.push_str(&format!("\\x{n:02x}"));
                } else if n <= 0xffff {
                    out.push_str(&format!("\\u{n:04x}"));
                } else {
                    out.push_str(&format!("\\U{n:08x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Exact `str` holding `-?(0|[1-9][0-9]*)`, not `-0`.
fn canonical_integer(value: &PyValue) -> bool {
    let Some(text) = value.exact_str() else {
        return false;
    };
    let digits = text.strip_prefix('-').unwrap_or(text);
    text != "-0"
        && !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'))
}

/// Parse canonical integer text; `None` past the digit ceiling.
fn parse_integer(text: &str) -> Option<BigInt> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.len() > MAX_INT_TEXT_DIGITS {
        return None;
    }
    text.parse().ok()
}

struct EdgeRow<'a> {
    from: &'a str,
    to: &'a str,
    delta: &'a BigInt,
}

fn exact_edges(edges: &PyValue) -> Option<Vec<EdgeRow<'_>>> {
    edges
        .exact_list()?
        .iter()
        .map(|edge| {
            let parts = match &edge.kind {
                Kind::List(p) | Kind::Tuple(p) if edge.exact() => p,
                _ => return None,
            };
            match parts.as_slice() {
                [u, v, d] => Some(EdgeRow {
                    from: u.exact_str()?,
                    to: v.exact_str()?,
                    delta: d.exact_int()?,
                }),
                _ => None,
            }
        })
        .collect()
}

/// Independent propagation: true when some closed walk contradicts the deltas.
fn has_contradiction(edges: &[EdgeRow<'_>]) -> bool {
    let mut order: Vec<&str> = Vec::new();
    let mut adjacent: HashMap<&str, Vec<(&str, BigInt)>> = HashMap::new();
    for edge in edges {
        for (a, b, d) in [
            (edge.from, edge.to, edge.delta.clone()),
            (edge.to, edge.from, -edge.delta.clone()),
        ] {
            adjacent
                .entry(a)
                .or_insert_with(|| {
                    order.push(a);
                    Vec::new()
                })
                .push((b, d));
        }
    }
    let mut potentials: HashMap<&str, BigInt> = HashMap::new();
    for root in order {
        if potentials.contains_key(root) {
            continue;
        }
        potentials.insert(root, BigInt::zero());
        let mut pending = vec![root];
        while let Some(u) = pending.pop() {
            for (v, delta) in &adjacent[u] {
                let expected = &potentials[u] + delta;
                match potentials.get(v) {
                    Some(known) if *known != expected => return true,
                    Some(_) => {}
                    None => {
                        potentials.insert(v, expected);
                        pending.push(v);
                    }
                }
            }
        }
    }
    false
}

/// Verify a consistency verdict and its certificate.
pub fn verify_consistency(
    edges: &PyValue,
    verdict: &PyValue,
    certificate: &PyValue,
) -> CheckResult {
    let verdict_text = verdict
        .as_str()
        .filter(|v| matches!(*v, "CONSISTENT" | "INCONSISTENT"));
    let Some(verdict_text) = verdict_text else {
        return refused(format!("Invalid verdict {}", verdict.text()));
    };
    let Some(rows) = exact_edges(edges) else {
        return refused("Malformed exact difference relation");
    };
    if verdict_text == "INCONSISTENT" {
        if !certificate.dict().is_some_and(<[_]>::is_empty) {
            return refused("INCONSISTENT requires an empty certificate");
        }
        if has_contradiction(&rows) {
            return accepted();
        }
        return refused("INCONSISTENT verdict on a consistent system");
    }
    let entries = match certificate.dict() {
        Some(entries) if !entries.is_empty() => entries,
        _ => return refused("CONSISTENT verdict requires a non-empty certificate dictionary"),
    };
    let mut potentials: HashMap<&str, BigInt> = HashMap::new();
    for (node, value) in entries {
        if !canonical_integer(value) {
            return refused(format!(
                "Potential for node {} must be string, got {}",
                node.text(),
                value.type_text()
            ));
        }
        let Some(parsed) = value.as_str().and_then(parse_integer) else {
            return refused(format!(
                "Could not parse potential {} as int for node {}",
                value.repr(),
                node.text()
            ));
        };
        if let Some(key) = node.as_str() {
            potentials.insert(key, parsed);
        }
    }
    for edge in &rows {
        let (Some(pu), Some(pv)) = (potentials.get(edge.from), potentials.get(edge.to)) else {
            let missing = if potentials.contains_key(edge.from) {
                edge.to
            } else {
                edge.from
            };
            return refused(format!("Missing potential for node {missing}"));
        };
        let diff = pv - pu;
        if &diff != edge.delta {
            return refused(format!(
                "Edge {u} -> {v} violated: pi({v}) - pi({u}) = {diff} != {d}",
                u = edge.from,
                v = edge.to,
                d = edge.delta
            ));
        }
    }
    accepted()
}

/// Verify a single-cycle repair, its declared cost and its optimality.
pub fn verify_cycle_repair(
    original_claims: &PyValue,
    weights: &PyValue,
    repaired_claims: &PyValue,
    declared_cost: &PyValue,
) -> CheckResult {
    let claims = original_claims
        .exact_list()
        .filter(|c| !c.is_empty())
        .and_then(|c| c.iter().map(PyValue::exact_int).collect::<Option<Vec<_>>>());
    let weight_values = weights.exact_list().and_then(|w| {
        w.iter()
            .map(|x| x.exact_int().filter(|x| x.is_positive()))
            .collect::<Option<Vec<_>>>()
    });
    let repaired = repaired_claims.exact_list();
    let (Some(claims), Some(weight_values), Some(repaired), true) = (
        claims,
        weight_values,
        repaired,
        canonical_integer(declared_cost),
    ) else {
        return refused("Malformed exact cycle-repair input or cost");
    };
    let k = claims.len();
    if weight_values.len() != k {
        return refused(format!(
            "Weights length {} != claims length {k}",
            weight_values.len()
        ));
    }
    if repaired.len() != k {
        return refused(format!(
            "Repaired claims length {} != expected {k}",
            repaired.len()
        ));
    }
    let mut parsed = Vec::with_capacity(k);
    for (idx, claim) in repaired.iter().enumerate() {
        if !canonical_integer(claim) {
            return refused(format!(
                "Repaired claim at index {idx} must be string, got {}",
                claim.type_text()
            ));
        }
        match claim.as_str().and_then(parse_integer) {
            Some(value) => parsed.push(value),
            None => {
                return refused(format!(
                    "Repaired claim {} is not a valid integer",
                    claim.repr()
                ))
            }
        }
    }
    let cycle_sum: BigInt = parsed.iter().sum();
    if !cycle_sum.is_zero() {
        return refused(format!(
            "Repaired cycle sum is {cycle_sum} != 0 (Phi_1 > 0)"
        ));
    }
    let actual: BigInt = weight_values
        .iter()
        .zip(&claims)
        .zip(&parsed)
        .map(|((w, c), cp)| *w * (*c - cp).abs())
        .sum();
    let with_cost = |message: String| CheckResult {
        is_valid: false,
        is_optimal: false,
        calculated_cost: Some(actual.clone()),
        error_message: Some(message),
    };
    match declared_cost.as_str().and_then(parse_integer) {
        None => {
            return with_cost(format!(
                "Declared weighted_l1 {} not an int",
                declared_cost.repr()
            ))
        }
        Some(declared) if declared != actual => {
            return with_cost(format!(
                "Declared weighted_l1 {declared} != host calculated {actual}"
            ))
        }
        Some(_) => {}
    }
    let total: BigInt = claims.iter().copied().sum();
    let min_weight = weight_values
        .iter()
        .min()
        .copied()
        .cloned()
        .unwrap_or_default();
    let optimal = total.abs() * min_weight;
    let is_optimal = actual == optimal;
    CheckResult {
        is_valid: true,
        is_optimal,
        error_message: (!is_optimal)
            .then(|| format!("Repaired at cost {actual} > optimal {optimal}")),
        calculated_cost: Some(actual),
    }
}

fn keys_repr(entries: &[(PyValue, PyValue)]) -> String {
    let keys: Vec<String> = entries.iter().map(|(k, _)| k.repr()).collect();
    format!("[{}]", keys.join(", "))
}

fn has_exact_keys(entries: &[(PyValue, PyValue)], expected: &[&str]) -> bool {
    entries.len() == expected.len()
        && expected
            .iter()
            .all(|key| entries.iter().any(|(k, _)| k.as_str() == Some(key)))
}

/// The answer-shape screen. `Ok(())` is valid; `Err` carries the reason.
pub fn validate_schema(obj: &PyValue, schema_name: &PyValue) -> Result<(), String> {
    let Some(entries) = obj.dict() else {
        return Err("Output root must be a JSON object".to_owned());
    };
    let is_str = |v: &PyValue| v.as_str().is_some();
    match schema_name.as_str() {
        Some("consistency_verdict") => {
            if !has_exact_keys(entries, &["verdict", "certificate"]) {
                return Err(format!(
                    "Keys must be exactly verdict and certificate, got {}",
                    keys_repr(entries)
                ));
            }
            let verdict = obj.get("verdict").ok_or("verdict missing")?;
            if !matches!(verdict.as_str(), Some("CONSISTENT" | "INCONSISTENT")) {
                return Err(format!("Invalid verdict value: {}", verdict.text()));
            }
            let cert = obj.get("certificate").and_then(PyValue::dict);
            let Some(cert) = cert else {
                return Err("Certificate must be a dictionary".to_owned());
            };
            if let Some((k, v)) = cert.iter().find(|(k, v)| !is_str(k) || !is_str(v)) {
                return Err(format!(
                    "Certificate entry must be str -> str, got {} -> {}",
                    k.type_text(),
                    v.type_text()
                ));
            }
            Ok(())
        }
        Some("cycle_repair_solution") => {
            if !has_exact_keys(entries, &["status", "repaired", "weighted_l1"]) {
                return Err(format!(
                    "Keys must be exactly status, repaired, weighted_l1, got {}",
                    keys_repr(entries)
                ));
            }
            let status = obj.get("status").ok_or("status missing")?;
            if !matches!(status.as_str(), Some("SOLVED" | "UNPARSEABLE")) {
                return Err(format!("Invalid status: {}", status.text()));
            }
            let repaired_ok = obj.get("repaired").is_some_and(|r| match &r.kind {
                Kind::List(items) => items.iter().all(is_str),
                _ => false,
            });
            if !repaired_ok {
                return Err("Repaired must be a list of strings".to_owned());
            }
            if !obj.get("weighted_l1").is_some_and(is_str) {
                return Err("weighted_l1 must be a string".to_owned());
            }
            Ok(())
        }
        _ => Err(format!("Unknown schema_name: {}", schema_name.text())),
    }
}

fn check_json(result: CheckResult) -> Value {
    json!({
        "is_valid": result.is_valid,
        "is_optimal": result.is_optimal,
        "calculated_cost": result.calculated_cost.map(|c| c.to_string()),
        "error_message": result.error_message,
        "authority_effect": "None",
    })
}

fn field(payload: &Value, name: &str) -> Result<PyValue, String> {
    let node = payload
        .get(name)
        .ok_or_else(|| format!("C005_INPUT_INVALID: payload.{name} missing"))?;
    PyValue::from_wire(node).map_err(|e| format!("C005_INPUT_INVALID: {name}: {e}"))
}

/// Wire entry for `c005_verify_consistency`.
pub fn evaluate_consistency(payload: &Value) -> Result<Value, String> {
    Ok(check_json(verify_consistency(
        &field(payload, "edges")?,
        &field(payload, "verdict")?,
        &field(payload, "certificate")?,
    )))
}

/// Wire entry for `c005_verify_cycle_repair`.
pub fn evaluate_cycle_repair(payload: &Value) -> Result<Value, String> {
    Ok(check_json(verify_cycle_repair(
        &field(payload, "original_claims")?,
        &field(payload, "weights")?,
        &field(payload, "repaired_claims")?,
        &field(payload, "declared_cost")?,
    )))
}

/// Wire entry for `c005_validate_schema`.
pub fn evaluate_schema(payload: &Value) -> Result<Value, String> {
    let outcome = validate_schema(&field(payload, "obj")?, &field(payload, "schema_name")?);
    Ok(json!({
        "valid": outcome.is_ok(),
        "reason": outcome.err(),
        "authority_effect": "None",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn golden() -> Value {
        serde_json::from_str(include_str!(
            "../../tests/engine_certifiers/fixtures/c005_decode_checks_golden.json"
        ))
        .expect("golden fixture")
    }

    #[test]
    fn retired_python_rule_matches_every_golden_case() {
        let doc = golden();
        let cases = doc["cases"].as_array().expect("cases");
        assert!(cases.len() >= 90);
        for (index, case) in cases.iter().enumerate() {
            let args: Vec<PyValue> = case["args"]
                .as_array()
                .expect("args")
                .iter()
                .map(|a| PyValue::from_wire(a).expect("arg"))
                .collect();
            let actual = match case["function"].as_str().expect("function") {
                "consistency" => check_json(verify_consistency(&args[0], &args[1], &args[2])),
                "cycle_repair" => {
                    check_json(verify_cycle_repair(&args[0], &args[1], &args[2], &args[3]))
                }
                "schema" => {
                    let outcome = validate_schema(&args[0], &args[1]);
                    json!({"valid": outcome.is_ok(), "reason": outcome.err()})
                }
                other => panic!("unknown function {other}"),
            };
            for (key, expected) in case["expected"].as_object().expect("expected") {
                assert_eq!(&actual[key], expected, "case {index} field {key}");
            }
        }
    }

    #[test]
    fn malformed_wire_nodes_are_refused() {
        assert!(PyValue::from_wire(&json!({"k": "int", "v": "1.5"})).is_err());
        assert!(PyValue::from_wire(&json!({"k": "dict", "v": [[{"k": "none"}]]})).is_err());
        assert!(PyValue::from_wire(&json!({"k": "mystery"})).is_err());
        assert!(evaluate_consistency(&json!({"edges": {"k": "list", "v": []}})).is_err());
    }

    #[test]
    fn string_repr_picks_quotes_and_escapes() {
        assert_eq!(str_repr("a'b"), "\"a'b\"");
        assert_eq!(str_repr("a'b\"c"), "'a\\'b\"c'");
        assert_eq!(str_repr("\u{a0}\u{1}\u{e9}"), "'\\xa0\\x01\u{e9}'");
        assert_eq!(str_repr("\u{2028}"), "'\\u2028'");
    }
}
