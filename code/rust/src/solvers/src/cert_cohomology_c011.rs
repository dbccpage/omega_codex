//! Independent certificate check for the C011..C020 cohomology challenge answers.
//!
//! AuthorityEffect: None.
//!
//! C011 is checked exactly: primal feasibility `c_e - r_e = p_v - p_u`, the dual
//! bound `|y_e| <= w_e`, a zero dual divergence at every node, a zero duality
//! gap and the reported `phi1`. An OUT_OF_SCOPE answer must name a defect that
//! the C011 or C012 input really has. UNKNOWN is a refusal, never a pass, and
//! C012..C020 SOLVED answers are not certified here.
//!
//! The messages and their order follow the Python checker this replaced, so a
//! caller reading `error` sees the same text. Rationals are exact; a JSON float
//! or bool where a rational belongs is refused.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value};

type Checked<T> = Result<T, String>;

/// Python `repr` of a JSON value, used inside error messages.
pub fn py_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => repr_str(s),
        Value::Array(items) => {
            let inner: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Object(map) => {
            let inner: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", repr_str(k), py_repr(v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

fn repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `str` of a JSON value.
pub fn py_str(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        other => py_repr(other),
    }
}

fn py_truthy(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => {
            let text = n.to_string();
            !text
                .trim_start_matches('-')
                .chars()
                .all(|c| c == '0' || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-')
        }
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(m) => !m.is_empty(),
    }
}

/// An exact JSON integer, read from its literal text (no float detour).
fn json_integer(value: &Value) -> Option<BigInt> {
    let Value::Number(n) = value else {
        return None;
    };
    let text = n.to_string();
    let digits = text.strip_prefix('-').unwrap_or(&text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    BigInt::from_str(&text).ok()
}

fn ascii_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// Digits with single underscores between them, as Python's numeric grammar allows.
fn py_digit_run(s: &str) -> bool {
    !s.is_empty() && s.split('_').all(ascii_digits)
}

/// True when Python's `Fraction(text)` would parse the text (any spelling).
fn python_fraction_parses(text: &str) -> bool {
    let t = text.trim_matches(|c: char| c.is_whitespace());
    let t = t.strip_prefix(['+', '-']).unwrap_or(t);
    if let Some((num, den)) = t.split_once('/') {
        return py_digit_run(num)
            && py_digit_run(den)
            && den.bytes().any(|b| b != b'0' && b != b'_');
    }
    let (mantissa, exponent) = match t.find(['e', 'E']) {
        Some(i) => (&t[..i], Some(&t[i + 1..])),
        None => (t, None),
    };
    if let Some(exp) = exponent {
        let exp = exp.strip_prefix(['+', '-']).unwrap_or(exp);
        if !py_digit_run(exp) {
            return false;
        }
    }
    match mantissa.split_once('.') {
        Some((int, frac)) => {
            let int_ok = int.is_empty() || py_digit_run(int);
            let frac_ok = frac.is_empty() || py_digit_run(frac);
            int_ok && frac_ok && !(int.is_empty() && frac.is_empty())
        }
        None => py_digit_run(mantissa),
    }
}

/// The canonical `n` or `n/d` spelling that Python's `str(Fraction)` writes.
fn canonical_rational(text: &str) -> Option<BigRational> {
    let body = text.strip_prefix('-').unwrap_or(text);
    let canonical_int = |s: &str| ascii_digits(s) && (s == "0" || !s.starts_with('0'));
    let (num, den) = match body.split_once('/') {
        Some((n, d)) => (n, Some(d)),
        None => (body, None),
    };
    if !canonical_int(num) || (text.starts_with('-') && num == "0") {
        return None;
    }
    let n = BigInt::from_str(num).ok()?;
    let n = if text.starts_with('-') { -n } else { n };
    match den {
        None => Some(BigRational::from_integer(n)),
        Some(d) => {
            if !canonical_int(d) || d == "0" || d == "1" {
                return None;
            }
            let d = BigInt::from_str(d).ok()?;
            let q = BigRational::new(n.clone(), d.clone());
            (q.numer() == &n && q.denom() == &d).then_some(q)
        }
    }
}

/// An exact rational: a JSON integer or a canonical rational string.
pub fn exact_fraction(value: &Value) -> Checked<BigRational> {
    if let Some(i) = json_integer(value) {
        return Ok(BigRational::from_integer(i));
    }
    let Value::String(text) = value else {
        return Err(
            "Rationals must be canonical strings or exact integers, not floats/bools".to_owned(),
        );
    };
    if let Some(q) = canonical_rational(text) {
        return Ok(q);
    }
    if python_fraction_parses(text) {
        Err(format!("Noncanonical rational: {}", repr_str(text)))
    } else {
        Err(format!("Invalid rational: {}", repr_str(text)))
    }
}

fn sequence<'a>(value: Option<&'a Value>, label: &str) -> Checked<&'a Vec<Value>> {
    match value {
        Some(Value::Array(items)) => Ok(items),
        _ => Err(format!("{label} must be a list")),
    }
}

fn mapping<'a>(value: Option<&'a Value>, label: &str) -> Checked<&'a Map<String, Value>> {
    match value {
        Some(Value::Object(map)) => Ok(map),
        _ => Err(format!("{label} must be an object")),
    }
}

fn identifier(value: Option<&Value>) -> Checked<String> {
    let shown = value.cloned().unwrap_or(Value::Null);
    let text = match &shown {
        Value::String(s) => Some(s.clone()),
        v @ Value::Number(_) => json_integer(v).map(|i| i.to_string()),
        _ => None,
    };
    match text {
        Some(t) if !t.is_empty() && !t.contains("->") => Ok(t),
        _ => Err(format!("Invalid identifier: {}", py_repr(&shown))),
    }
}

fn identifiers(value: Option<&Value>, label: &str) -> Checked<Vec<String>> {
    let items = sequence(value, label)?;
    let ids = items
        .iter()
        .map(|item| identifier(Some(item)))
        .collect::<Checked<Vec<String>>>()?;
    let distinct: BTreeSet<&String> = ids.iter().collect();
    if distinct.len() != ids.len() {
        return Err(format!("Duplicate {label}"));
    }
    Ok(ids)
}

/// A sparse exact vector; an unknown coordinate is refused, not ignored.
pub fn exact_values(
    value: Option<&Value>,
    allowed: &BTreeSet<String>,
    label: &str,
) -> Checked<BTreeMap<String, BigRational>> {
    let mut out = BTreeMap::new();
    for (key, raw) in mapping(value, label)? {
        if !allowed.contains(key) || out.contains_key(key) {
            return Err(format!(
                "Unknown or duplicate {label} coordinate: {}",
                repr_str(key)
            ));
        }
        out.insert(key.clone(), exact_fraction(raw)?);
    }
    Ok(out)
}

/// The validated C011 carrier: nodes, edges, claims and weights.
pub struct C011Case {
    pub nodes: Vec<String>,
    pub edges: Vec<(String, String)>,
    pub claims: BTreeMap<String, BigRational>,
    pub weights: BTreeMap<String, BigRational>,
}

fn edge_key(u: &str, v: &str) -> String {
    format!("{u}->{v}")
}

fn absent_or<'a>(case: &'a Map<String, Value>, key: &str, empty: &'a Value) -> &'a Value {
    case.get(key).unwrap_or(empty)
}

pub fn parse_c011_case(case: &Map<String, Value>) -> Checked<C011Case> {
    let nodes = identifiers(case.get("nodes"), "nodes")?;
    let mut edges = Vec::new();
    for raw in sequence(case.get("edges"), "edges")? {
        let edge = sequence(Some(raw), "edge")?;
        if edge.len() != 2 {
            return Err("Each C011 edge must have exactly two endpoints".to_owned());
        }
        edges.push((identifier(edge.first())?, identifier(edge.get(1))?));
    }
    let distinct: BTreeSet<&(String, String)> = edges.iter().collect();
    if distinct.len() != edges.len() {
        return Err("Parallel C011 edges require distinct wire coordinates".to_owned());
    }
    let keys: BTreeSet<String> = edges.iter().map(|(u, v)| edge_key(u, v)).collect();
    let empty = Value::Object(Map::new());
    let claims = exact_values(Some(absent_or(case, "claims", &empty)), &keys, "claims")?;
    let weights = exact_values(Some(absent_or(case, "weights", &empty)), &keys, "weights")?;
    Ok(C011Case {
        nodes,
        edges,
        claims,
        weights,
    })
}

fn defect(edge: &str, reason: &str) -> Value {
    serde_json::json!({"edge": edge, "reason": reason})
}

fn c011_violations(case: &Map<String, Value>) -> Checked<Vec<Value>> {
    let parsed = parse_c011_case(case)?;
    let node_set: BTreeSet<&String> = parsed.nodes.iter().collect();
    let mut defects = Vec::new();
    for (u, v) in &parsed.edges {
        let key = edge_key(u, v);
        if u == v {
            defects.push(defect(&key, "SELF_LOOP"));
        }
        if !node_set.contains(u) || !node_set.contains(v) {
            defects.push(defect(&key, "UNKNOWN_ENDPOINT"));
        }
        let weight = parsed
            .weights
            .get(&key)
            .cloned()
            .unwrap_or_else(BigRational::one);
        if !weight.is_positive() {
            defects.push(defect(&key, "NONPOSITIVE_WEIGHT"));
        }
    }
    Ok(defects)
}

fn dimension(value: &Value) -> Checked<BigInt> {
    if let Some(i) = json_integer(value) {
        if !i.is_negative() {
            return Ok(i);
        }
    }
    if let Value::String(s) = value {
        if ascii_digits(s) && (s == "0" || !s.starts_with('0')) {
            if let Ok(i) = BigInt::from_str(s) {
                return Ok(i);
            }
        }
    }
    Err(format!(
        "Stalk dimensions must be nonnegative exact integers: {}",
        py_repr(value)
    ))
}

fn alias<'a>(
    case: &'a Map<String, Value>,
    primary: &str,
    alternate: &str,
    default: &'a Value,
) -> Checked<&'a Value> {
    if let (Some(a), Some(b)) = (case.get(primary), case.get(alternate)) {
        if a != b {
            return Err(format!("Conflicting {primary}/{alternate} values"));
        }
    }
    Ok(case
        .get(primary)
        .or_else(|| case.get(alternate))
        .unwrap_or(default))
}

fn c012_violations(case: &Map<String, Value>) -> Checked<Vec<Value>> {
    let vertices = identifiers(case.get("vertices"), "vertices")?;
    let vertex_set: BTreeSet<String> = vertices.into_iter().collect();
    let mut edges: Vec<(String, String, String)> = Vec::new();
    let mut edge_ids: BTreeSet<String> = BTreeSet::new();
    for raw in sequence(case.get("edges"), "edges")? {
        let (edge_id, u, v) = if let Value::Object(map) = raw {
            let u = identifier(map.get("tail"))?;
            let v = identifier(map.get("head"))?;
            let id = match map.get("id") {
                Some(id) => identifier(Some(id))?,
                None => edge_key(&u, &v),
            };
            (id, u, v)
        } else {
            let parts = sequence(Some(raw), "edge")?;
            match parts.len() {
                2 => {
                    let u = identifier(parts.first())?;
                    let v = identifier(parts.get(1))?;
                    (edge_key(&u, &v), u, v)
                }
                3 => (
                    identifier(parts.first())?,
                    identifier(parts.get(1))?,
                    identifier(parts.get(2))?,
                ),
                _ => {
                    return Err(
                        "Each C012 edge must have two endpoints and an optional id".to_owned()
                    )
                }
            }
        };
        if edge_ids.contains(&edge_id) || !vertex_set.contains(&u) || !vertex_set.contains(&v) {
            return Err("Duplicate edge id or unknown endpoint in C012".to_owned());
        }
        edge_ids.insert(edge_id.clone());
        edges.push((edge_id, u, v));
    }

    let empty_map = Value::Object(Map::new());
    let dims_v_raw = mapping(
        Some(alias(
            case,
            "stalk_dims_v",
            "vertex_stalk_dims",
            &empty_map,
        )?),
        "vertex dimensions",
    )?;
    let dims_e_raw = mapping(
        Some(alias(case, "stalk_dims_e", "edge_stalk_dims", &empty_map)?),
        "edge dimensions",
    )?;
    let mut dims_v: BTreeMap<String, BigInt> = BTreeMap::new();
    for (k, v) in dims_v_raw {
        dims_v.insert(k.clone(), dimension(v)?);
    }
    let mut dims_e: BTreeMap<String, BigInt> = BTreeMap::new();
    for (k, v) in dims_e_raw {
        dims_e.insert(k.clone(), dimension(v)?);
    }
    if dims_v.keys().any(|k| !vertex_set.contains(k))
        || dims_e.keys().any(|k| !edge_ids.contains(k))
    {
        return Err("Stalk dimensions reference unknown vertices or edges".to_owned());
    }
    let restrictions = mapping(
        Some(alias(case, "restrictions", "restriction_maps", &empty_map)?),
        "restrictions",
    )?;
    let one = BigInt::one();
    let mut defects = Vec::new();
    for (edge_id, u, v) in &edges {
        let d_e = dims_e.get(edge_id).unwrap_or(&one);
        for vertex in [u, v] {
            let mut entries: Vec<&Value> = [
                format!("{vertex}<={edge_id}"),
                format!("{vertex}<= {edge_id}"),
            ]
            .iter()
            .filter_map(|key| restrictions.get(key))
            .collect();
            if let Some(nested) = restrictions.get(edge_id) {
                let nested = mapping(Some(nested), "nested restrictions")?;
                if let Some(entry) = nested.get(vertex) {
                    entries.push(entry);
                }
            }
            if let Some(first) = entries.first() {
                if entries[1..].iter().any(|e| e != first) {
                    return Err("Conflicting restriction map aliases".to_owned());
                }
            }
            let Some(first) = entries.first().filter(|e| !e.is_null()) else {
                defects.push(defect(edge_id, "MISSING_RESTRICTION_MAP"));
                continue;
            };
            let matrix = sequence(Some(first), "restriction matrix")?;
            let rows = matrix
                .iter()
                .map(|row| sequence(Some(row), "restriction row"))
                .collect::<Checked<Vec<_>>>()?;
            for row in &rows {
                for scalar in row.iter() {
                    exact_fraction(scalar)?;
                }
            }
            let d_v = dims_v.get(vertex).unwrap_or(&one);
            if BigInt::from(rows.len()) != *d_e
                || rows.iter().any(|row| BigInt::from(row.len()) != *d_v)
            {
                defects.push(defect(edge_id, "RESTRICTION_SHAPE_MISMATCH"));
            }
        }
    }

    let empty_list = Value::Array(Vec::new());
    let targets = sequence(
        Some(alias(case, "targets", "target_cochains", &empty_list)?),
        "targets",
    )?;
    let dim_c1: BigInt = edges
        .iter()
        .map(|(id, _, _)| dims_e.get(id).cloned().unwrap_or_else(BigInt::one))
        .sum();
    for target in targets {
        let coordinates = sequence(Some(target), "target")?;
        if BigInt::from(coordinates.len()) != dim_c1 {
            return Err("Target cochain has the wrong dimension".to_owned());
        }
        for scalar in coordinates {
            exact_fraction(scalar)?;
        }
    }
    Ok(defects)
}

/// The challenge id a case declares, or the one its fields indicate.
pub fn detect_challenge(case: &Map<String, Value>) -> String {
    if case.contains_key("challenge") || case.contains_key("challenge_id") {
        let declared = case
            .get("challenge")
            .or_else(|| case.get("challenge_id"))
            .unwrap_or(&Value::Null);
        let cid = py_str(declared).to_lowercase();
        if ascii_digits(&cid) {
            let trimmed = cid.trim_start_matches('0');
            let trimmed = if trimmed.is_empty() { "0" } else { trimmed };
            return format!("c{trimmed:0>3}");
        }
        return cid;
    }
    let has = |k: &str| case.contains_key(k);
    let filtration = case.get("filtration");
    if matches!(filtration, Some(Value::String(_))) {
        return "c020".to_owned();
    }
    if has("dh") || has("horizontal_maps") || has("double_complex") {
        return "c020".to_owned();
    }
    if has("X") && has("Y") {
        return "c016".to_owned();
    }
    if has("lattice") || has("plaquette") {
        return "c017".to_owned();
    }
    if has("flow") || (has("delta0") && has("faces")) {
        return "c014".to_owned();
    }
    if matches!(filtration, Some(Value::Array(_))) {
        return "c015".to_owned();
    }
    let mode_qz = case
        .get("mode")
        .is_some_and(|m| matches!(py_str(m).to_uppercase().as_str(), "Q" | "Z"));
    if has("partial2") || has("target_b") || mode_qz {
        return "c019".to_owned();
    }
    if has("restrictions") || has("stalk_dims_v") {
        return "c012".to_owned();
    }
    if has("maximal_simplices")
        || (has("simplices") && py_repr(&Value::Object(case.clone())).contains("betti"))
    {
        return "c013".to_owned();
    }
    if has("signs") {
        return "c018".to_owned();
    }
    "c011".to_owned()
}

/// Defects the C011 or C012 input really has; other challenges are refused.
pub fn scope_violations(case: &Value) -> Checked<Vec<Value>> {
    let case = mapping(Some(case), "case")?;
    match detect_challenge(case).as_str() {
        "c011" => c011_violations(case),
        "c012" => c012_violations(case),
        cid => Err(format!("Scope verification unavailable for {cid}")),
    }
}

fn check_out_of_scope(
    case: &Value,
    result: &Map<String, Value>,
) -> Checked<(bool, Option<String>)> {
    let Some(Value::Object(witness)) = result.get("witness") else {
        return Ok((
            false,
            Some("OUT_OF_SCOPE requires an object witness".to_owned()),
        ));
    };
    let (Some(Value::String(reason)), Some(Value::String(edge))) =
        (witness.get("reason"), witness.get("edge"))
    else {
        return Ok((
            false,
            Some("OUT_OF_SCOPE witness needs a reason and edge".to_owned()),
        ));
    };
    let defects = scope_violations(case)?;
    let matched = defects
        .iter()
        .any(|d| d["reason"] == *reason.as_str() && d["edge"] == *edge.as_str());
    if matched {
        Ok((true, None))
    } else {
        Ok((
            false,
            Some("OUT_OF_SCOPE witness does not match a defect in the input".to_owned()),
        ))
    }
}

fn check_c011(case: &Value, result: &Map<String, Value>) -> Checked<(bool, Option<String>)> {
    let fail = |m: String| Ok((false, Some(m)));
    if !scope_violations(case)?.is_empty() {
        return fail("C011 input is out of scope and cannot be certified SOLVED".to_owned());
    }
    let parsed = parse_c011_case(mapping(Some(case), "case")?)?;
    let node_set: BTreeSet<String> = parsed.nodes.iter().cloned().collect();
    let edge_set: BTreeSet<String> = parsed.edges.iter().map(|(u, v)| edge_key(u, v)).collect();
    let phi1 = exact_fraction(result.get("phi1").ok_or_else(|| "'phi1'".to_owned())?)?;
    let potential = exact_values(result.get("potential"), &node_set, "potential")?;
    if potential.len() != node_set.len() {
        return fail("Potential must give an exact value for every node".to_owned());
    }
    let empty = Value::Object(Map::new());
    let repair = exact_values(
        Some(result.get("repair").unwrap_or(&empty)),
        &edge_set,
        "repair",
    )?;
    let dual = exact_values(
        Some(result.get("dual").unwrap_or(&empty)),
        &edge_set,
        "dual",
    )?;

    let zero = BigRational::zero();
    let one = BigRational::one();
    let mut primal_l1 = BigRational::zero();
    let mut dual_val = BigRational::zero();
    let mut divergence: BTreeMap<&String, BigRational> = parsed
        .nodes
        .iter()
        .map(|n| (n, BigRational::zero()))
        .collect();
    for (u, v) in &parsed.edges {
        let key = edge_key(u, v);
        let c_e = parsed.claims.get(&key).unwrap_or(&zero);
        let w_e = parsed.weights.get(&key).unwrap_or(&one);
        let r_e = repair.get(&key).unwrap_or(&zero);
        let y_e = dual.get(&key).unwrap_or(&zero);
        if c_e - r_e != &potential[v] - &potential[u] {
            return fail(format!("Primal feasibility violated on {key}"));
        }
        if y_e.abs() > *w_e {
            return fail(format!("Dual bound violated on {key}"));
        }
        primal_l1 += w_e * r_e.abs();
        dual_val += c_e * y_e;
        if let Some(d) = divergence.get_mut(u) {
            *d -= y_e;
        }
        if let Some(d) = divergence.get_mut(v) {
            *d += y_e;
        }
    }
    for node in &parsed.nodes {
        if !divergence[node].is_zero() {
            return fail(format!("Dual circulation condition violated at {node}"));
        }
    }
    if primal_l1 != dual_val {
        return fail(format!(
            "Duality gap non-zero: primal {primal_l1} != dual {dual_val}"
        ));
    }
    if primal_l1 != phi1 {
        return fail(format!(
            "Phi1 mismatch: reported {phi1} != calculated {primal_l1}"
        ));
    }
    Ok((true, None))
}

/// Verify one answer. The verdict object has the fields of the Python
/// `CertificateCheckResult`: case_id, challenge_id, passed, status, error.
pub fn check_certificate(case: &Value, result: &Value) -> Value {
    let mut cid = "unknown".to_owned();
    let mut case_id = "unnamed".to_owned();
    let mut status = "INVALID".to_owned();
    let mut run = || -> Checked<(bool, Option<String>)> {
        let (Value::Object(case_map), Value::Object(result_map)) = (case, result) else {
            return Err("Case and result must be objects".to_owned());
        };
        cid = detect_challenge(case_map);
        let named = [case_map.get("case_id"), case_map.get("id")]
            .into_iter()
            .flatten()
            .find(|v| py_truthy(v));
        case_id = named.map(py_str).unwrap_or_else(|| "unnamed".to_owned());
        let raw_status = result_map.get("status").unwrap_or(&Value::Null);
        status = py_str(raw_status);
        let Value::String(state) = raw_status else {
            return Err("Status must be a string".to_owned());
        };
        let supported = (11..=20).any(|n| cid == format!("c{n:03}"));
        if !supported {
            return Err(format!("Unsupported challenge: {cid}"));
        }
        match state.as_str() {
            "UNKNOWN" => Ok((
                false,
                Some("UNKNOWN is a refusal, not a verified certificate".to_owned()),
            )),
            "OUT_OF_SCOPE" => check_out_of_scope(case, result_map),
            "SOLVED" if cid == "c011" => check_c011(case, result_map),
            "SOLVED" => Ok((
                false,
                Some(format!(
                    "Independent certificate verification unavailable for {cid}"
                )),
            )),
            other => Ok((false, Some(format!("Unexpected status: {other}")))),
        }
    };
    let (passed, error) = match run() {
        Ok(verdict) => verdict,
        Err(message) => (false, Some(format!("Invalid certificate input: {message}"))),
    };
    serde_json::json!({
        "case_id": case_id,
        "challenge_id": cid,
        "passed": passed,
        "status": status,
        "error": error,
        "authority_effect": "None",
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn triangle() -> Value {
        json!({
            "case_id": "t1", "nodes": ["a", "b", "c"],
            "edges": [["a", "b"], ["b", "c"], ["a", "c"]],
            "claims": {"a->b": "1", "b->c": "1", "a->c": "1"},
        })
    }

    #[test]
    fn an_exact_optimum_with_matching_dual_passes() {
        let answer = json!({
            "status": "SOLVED", "phi1": "1",
            "potential": {"a": "0", "b": "1", "c": "2"},
            "repair": {"a->c": "-1"},
            "dual": {"a->b": "1", "b->c": "1", "a->c": "-1"},
        });
        let verdict = check_certificate(&triangle(), &answer);
        assert_eq!(verdict["passed"], true, "{verdict}");
        assert_eq!(verdict["challenge_id"], "c011");
        assert_eq!(verdict["case_id"], "t1");
    }

    #[test]
    fn a_wrong_phi1_and_a_gap_are_named() {
        let answer = json!({
            "status": "SOLVED", "phi1": "2",
            "potential": {"a": "0", "b": "1", "c": "2"},
            "repair": {"a->c": "-1"},
            "dual": {"a->b": "1", "b->c": "1", "a->c": "-1"},
        });
        let verdict = check_certificate(&triangle(), &answer);
        assert_eq!(
            verdict["error"],
            "Phi1 mismatch: reported 2 != calculated 1"
        );
        let gap = json!({
            "status": "SOLVED", "phi1": "1",
            "potential": {"a": "0", "b": "1", "c": "2"},
            "repair": {"a->c": "-1"}, "dual": {},
        });
        let verdict = check_certificate(&triangle(), &gap);
        assert_eq!(verdict["error"], "Duality gap non-zero: primal 1 != dual 0");
    }

    #[test]
    fn floats_noncanonical_and_missing_fields_are_invalid_input() {
        // A JSON number with a fraction part, parsed from text so no Rust
        // float literal is written.
        let float: Value =
            serde_json::from_str(r#"{"status": "SOLVED", "phi1": 1.5, "potential": {}}"#)
                .expect("valid JSON");
        let verdict = check_certificate(&triangle(), &float);
        assert_eq!(
            verdict["error"],
            "Invalid certificate input: Rationals must be canonical strings or exact integers, not floats/bools"
        );
        let spelled = json!({"status": "SOLVED", "phi1": "2/4"});
        assert_eq!(
            check_certificate(&triangle(), &spelled)["error"],
            "Invalid certificate input: Noncanonical rational: '2/4'"
        );
        let junk = json!({"status": "SOLVED", "phi1": "abc"});
        assert_eq!(
            check_certificate(&triangle(), &junk)["error"],
            "Invalid certificate input: Invalid rational: 'abc'"
        );
        let missing = json!({"status": "SOLVED"});
        assert_eq!(
            check_certificate(&triangle(), &missing)["error"],
            "Invalid certificate input: 'phi1'"
        );
    }

    #[test]
    fn refusals_and_status_shapes() {
        let unknown = check_certificate(&triangle(), &json!({"status": "UNKNOWN"}));
        assert_eq!(unknown["passed"], false);
        let bad = check_certificate(&triangle(), &json!({"status": 3}));
        assert_eq!(bad["status"], "3");
        assert_eq!(
            bad["error"],
            "Invalid certificate input: Status must be a string"
        );
        let not_obj = check_certificate(&json!([]), &json!({}));
        assert_eq!(not_obj["challenge_id"], "unknown");
        assert_eq!(not_obj["status"], "INVALID");
    }

    #[test]
    fn out_of_scope_needs_a_real_defect() {
        let case = json!({"nodes": ["a"], "edges": [["a", "a"]]});
        let good =
            json!({"status": "OUT_OF_SCOPE", "witness": {"reason": "SELF_LOOP", "edge": "a->a"}});
        assert_eq!(check_certificate(&case, &good)["passed"], true);
        let forged =
            json!({"status": "OUT_OF_SCOPE", "witness": {"reason": "SELF_LOOP", "edge": "b->b"}});
        assert_eq!(check_certificate(&case, &forged)["passed"], false);
    }

    #[test]
    fn c012_shape_and_missing_maps_are_defects() {
        let case = json!({
            "challenge": "12", "vertices": ["u", "v"], "edges": [["u", "v"]],
            "stalk_dims_v": {"u": 1, "v": 2},
            "restrictions": {"u<=u->v": [["1"]]},
        });
        let defects = scope_violations(&case).unwrap();
        assert_eq!(defects, vec![defect("u->v", "MISSING_RESTRICTION_MAP")]);
        let shaped = json!({
            "challenge": "c012", "vertices": ["u", "v"], "edges": [["u", "v"]],
            "restrictions": {"u<=u->v": [["1"]], "v<=u->v": [["1", "2"]]},
        });
        assert_eq!(
            scope_violations(&shaped).unwrap(),
            vec![defect("u->v", "RESTRICTION_SHAPE_MISMATCH")]
        );
    }

    #[test]
    fn detection_follows_the_declared_then_structural_order() {
        let map = |v: Value| v.as_object().unwrap().clone();
        assert_eq!(detect_challenge(&map(json!({"challenge": "7"}))), "c007");
        assert_eq!(detect_challenge(&map(json!({"X": 1, "Y": 2}))), "c016");
        assert_eq!(detect_challenge(&map(json!({"mode": "q"}))), "c019");
        assert_eq!(
            detect_challenge(&map(json!({"simplices": [], "note": "betti"}))),
            "c013"
        );
        assert_eq!(detect_challenge(&map(json!({}))), "c011");
    }

    #[test]
    fn matches_the_frozen_python_checker() {
        let golden: Value =
            serde_json::from_str(include_str!("cert_cohomology_c011_golden.json")).unwrap();
        let mut mismatches = Vec::new();
        for (i, entry) in golden["cases"].as_array().unwrap().iter().enumerate() {
            let mut got = check_certificate(&entry["case"], &entry["result"]);
            got.as_object_mut().unwrap().remove("authority_effect");
            if got != entry["verdict"] {
                mismatches.push(format!("verdict {i}: got {got} want {}", entry["verdict"]));
            }
            let scope = match scope_violations(&entry["case"]) {
                Ok(d) => json!({"ok": d}),
                Err(e) => json!({"error": e}),
            };
            if scope != entry["scope"] {
                mismatches.push(format!("scope {i}: got {scope} want {}", entry["scope"]));
            }
        }
        assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    }
}
