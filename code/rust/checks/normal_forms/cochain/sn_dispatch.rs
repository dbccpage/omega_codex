//! Dispatch a normal-form name to its bound check and map the local route.
//!
//! Ports sn_dispatch.py. S(n) forms stay in [`super::sn_forms`];
//! `nf.physics.rpcnf` is bound here. Contracts are read from the JSON copies
//! under `crate::contracts_json_dir()` (`{name}.json` in place of the
//! Python `{name}.yaml`).

use super::pyval::{py_eq, py_repr, py_str, str_repr, type_name, view, Py, PyError, PyErrorKind};
use super::sn_forms::{evaluate_sn_pdnf, evaluate_sn_pvnf, evaluate_sn_rpnf, evaluate_sn_scnf, evaluate_sn_state, Form, FormOutcome};
use num_rational::BigRational;
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Contract name of the relational point coincidence form.
pub const RPCNF_ID: &str = "nf.physics.rpcnf";
const DEFAULT_KEY: [&str; 4] = ["phi0", "phi1", "phi2", "phi3"];
const BARE_CHART_COORDINATES: [&str; 8] = ["x0", "x1", "x2", "x3", "t", "x", "y", "z"];

type Fixture = Map<String, Value>;

/// The check bound to a contract name, if any.
pub fn lookup_form(contract_id: &str) -> Option<Form> {
    let f: Form = match contract_id {
        RPCNF_ID => evaluate_rpcnf,
        "nf.derivation.pdnf" | "pdnf" => evaluate_sn_pdnf,
        "nf.derivation.rpnf" | "rpnf" => evaluate_sn_rpnf,
        "nf.derivation.scnf" | "scnf" => evaluate_sn_scnf,
        "nf.epistemic.state" | "state" => evaluate_sn_state,
        "nf.epistemic.pvnf" | "pvnf" => evaluate_sn_pvnf,
        _ => return None,
    };
    Some(f)
}

/// Return the check function the normal-form name calls (KeyError when unbound).
pub fn checker_for(contract_id: &str) -> Result<Form, PyError> {
    lookup_form(contract_id).ok_or_else(|| PyError::new(PyErrorKind::KeyError, str_repr(contract_id)))
}

/// Load one contract: an explicit JSON file, otherwise `{name}.json` in the contract catalog.
///
/// An explicit file is parsed as JSON (a JSON-compatible YAML file reads the
/// same); other YAML is refused, since contracts are read from their JSON copies.
pub fn resolve_contract(contract_id: &str, contract_path: Option<&Path>) -> Result<Map<String, Value>, PyError> {
    let target: PathBuf = match contract_path {
        Some(p) if p.is_file() => p.to_path_buf(),
        _ => {
            let t = crate::contracts_json_dir().join(format!("{contract_id}.json"));
            if !t.is_file() {
                return Err(PyError::new(
                    PyErrorKind::FileNotFoundError,
                    format!("Cannot resolve contract YAML for {contract_id}"),
                ));
            }
            t
        }
    };
    let text = std::fs::read_to_string(&target)
        .map_err(|e| PyError::new(PyErrorKind::FileNotFoundError, format!("{}: {e}", target.display())))?;
    let data: Value = serde_json::from_str(&text).map_err(|e| {
        PyError::value_error(format!("Contract {} is not JSON (read its JSON copy): {e}", target.display()))
    })?;
    match data {
        Value::Object(m) => Ok(m),
        _ => Err(PyError::value_error(format!("Contract {} does not parse to a dictionary", target.display()))),
    }
}

/// The dictionary `evaluate_sn_transition` returns.
#[derive(Clone, Debug, PartialEq)]
pub struct SnTransition {
    /// The local result (without the keys the dispatcher sets).
    pub outcome: FormOutcome,
    pub contract_id: String,
    pub canonical_terminal: Value,
    pub terminal_route_map: Map<String, Value>,
    pub admitted: bool,
}

impl SnTransition {
    pub fn to_map(&self) -> Map<String, Value> {
        let mut m = self.outcome.to_map();
        m.insert("contract_id".into(), Value::String(self.contract_id.clone()));
        m.insert("canonical_terminal".into(), self.canonical_terminal.clone());
        m.insert("terminal_route_map".into(), Value::Object(self.terminal_route_map.clone()));
        m.insert("admitted".into(), Value::Bool(self.admitted));
        m
    }
}

fn contains(container: &Value, item: &str) -> Result<bool, PyError> {
    match container {
        Value::Array(a) => Ok(a.iter().any(|v| py_eq(v, &Value::String(item.into())))),
        Value::Object(m) => Ok(m.contains_key(item)),
        Value::String(s) => Ok(s.contains(item)),
        other => Err(PyError::type_error(format!("argument of type '{}' is not iterable", type_name(other)))),
    }
}

/// Run the check bound to `contract_id` and admit only the canonical Preserve route.
pub fn evaluate_sn_transition(
    contract_id: &str,
    fixture: &Fixture,
    contract_path: Option<&Path>,
) -> Result<SnTransition, PyError> {
    let contract = resolve_contract(contract_id, contract_path)?;
    let terminal_routes = contract.get("terminal_routes").cloned().unwrap_or(Value::Array(Vec::new()));
    let route_map = match contract.get("terminal_route_map") {
        None => Map::new(),
        Some(Value::Object(m)) => m.clone(),
        Some(other) => {
            return Err(PyError::type_error(format!("terminal_route_map is a '{}', not a mapping", type_name(other))))
        }
    };
    let cid = match contract.get("identity") {
        None => contract_id.to_string(),
        Some(Value::Object(identity)) => identity.get("id").map_or_else(|| contract_id.to_string(), py_str),
        Some(other) => {
            return Err(PyError::new(
                PyErrorKind::AttributeError,
                format!("'{}' object has no attribute 'get'", type_name(other)),
            ))
        }
    };
    let form = lookup_form(&cid)
        .ok_or_else(|| PyError::value_error(format!("Unsupported S(n) normal form contract: {cid}")))?;
    let mut outcome = form(fixture, Some(&route_map))?;
    let local = outcome.local_terminal.clone();
    if !contains(&terminal_routes, &local)? {
        return Err(PyError::value_error(format!(
            "Evaluator returned route '{local}' not declared in terminal_routes: {}",
            py_str(&terminal_routes)
        )));
    }
    let Some(canonical) = route_map.get(&local).cloned() else {
        return Err(PyError::value_error(format!(
            "Local route '{local}' not mapped in terminal_route_map: {}",
            py_str(&Value::Object(route_map.clone()))
        )));
    };
    outcome.extra.remove("contract_id");
    outcome.extra.remove("admitted");
    let admitted = py_eq(&canonical, &Value::String("Preserve".into()));
    Ok(SnTransition { outcome, contract_id: cid, canonical_terminal: canonical, terminal_route_map: route_map, admitted })
}

/// Open an in-memory session, evaluate one transition, and close it.
pub fn evaluate_sn_state_transition(
    contract_id: &str,
    fixture: &Fixture,
    contract_path: Option<&Path>,
) -> Result<SnTransition, PyError> {
    let evaluator = super::evaluator::NormalFormsEvaluator::new();
    evaluator.evaluate_sn_transition(contract_id, fixture, contract_path)
}

/// An exact relational atom: a rational (from an int) or a string.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Atom {
    Rat(BigRational),
    Str(String),
}

fn atom(value: &Value) -> Result<Atom, PyError> {
    match view(value) {
        Py::Bool(_) | Py::Float(_) => Err(PyError::type_error(format!("inexact atom refused: {}", py_repr(value)))),
        Py::Str(s) => Ok(Atom::Str(s.to_string())),
        Py::Int(i) => Ok(Atom::Rat(BigRational::from_integer(i))),
        _ => Err(PyError::type_error(format!("atom must be a Fraction, an int, or a str: {}", py_repr(value)))),
    }
}

type Row = std::collections::BTreeMap<String, Atom>;
type Tuple = Vec<Atom>;

fn parse_rows(fixture: &Fixture) -> Result<Vec<Row>, PyError> {
    let raw = match fixture.get("rows") {
        Some(Value::Array(a)) if !a.is_empty() => a,
        _ => return Err(PyError::value_error("rows must be a non-empty list")),
    };
    let mut parsed = Vec::with_capacity(raw.len());
    for row in raw {
        let Value::Object(m) = row else {
            return Err(PyError::value_error("each row must be a non-empty attribute mapping"));
        };
        if m.is_empty() {
            return Err(PyError::value_error("each row must be a non-empty attribute mapping"));
        }
        let mut r = Row::new();
        for (name, v) in m {
            r.insert(name.clone(), atom(v)?);
        }
        parsed.push(r);
    }
    let headings: BTreeSet<Vec<&String>> = parsed.iter().map(|r| r.keys().collect()).collect();
    if headings.len() != 1 {
        return Err(PyError::value_error("rows must share one attribute set"));
    }
    Ok(parsed)
}

fn key_of(fixture: &Fixture) -> Result<Vec<String>, PyError> {
    let default = Value::Array(DEFAULT_KEY.iter().map(|s| Value::String((*s).into())).collect());
    let raw = fixture.get("key").or_else(|| fixture.get("K")).unwrap_or(&default);
    let items = match raw {
        Value::Array(a) if !a.is_empty() => a,
        _ => return Err(PyError::value_error("key K must be a non-empty list of attribute names")),
    };
    let key: Vec<String> = items.iter().map(py_str).collect();
    let distinct: BTreeSet<&String> = key.iter().collect();
    if distinct.len() != key.len() {
        return Err(PyError::value_error("key K contains a duplicate attribute"));
    }
    Ok(key)
}

fn project(rows: &[Row], attrs: &[String]) -> BTreeSet<Tuple> {
    rows.iter().map(|r| attrs.iter().map(|a| r[a].clone()).collect()).collect()
}

fn natural_join(
    left: &BTreeSet<Tuple>,
    left_attrs: &[String],
    right: &BTreeSet<Tuple>,
    right_attrs: &[String],
    heading: &[String],
) -> BTreeSet<Tuple> {
    let common: Vec<&String> = left_attrs.iter().filter(|n| right_attrs.contains(n)).collect();
    let li: Vec<usize> = common.iter().map(|n| left_attrs.iter().position(|a| a == *n).unwrap_or(0)).collect();
    let ri: Vec<usize> = common.iter().map(|n| right_attrs.iter().position(|a| a == *n).unwrap_or(0)).collect();
    let mut joined = BTreeSet::new();
    for l in left {
        for r in right {
            if li.iter().zip(&ri).all(|(&i, &j)| l[i] == r[j]) {
                let mut merged: std::collections::BTreeMap<&String, &Atom> = left_attrs.iter().zip(l).collect();
                merged.extend(right_attrs.iter().zip(r));
                joined.insert(heading.iter().map(|h| merged[h].clone()).collect());
            }
        }
    }
    joined
}

/// Heath: K -> U makes pi_{K + A}(R) join pi_{K + B}(R) equal R.
fn heath_lossless(rows: &[Row], heading: &[String], key: &[String]) -> bool {
    let nonkey: Vec<String> = heading.iter().filter(|n| !key.contains(n)).cloned().collect();
    let determined: Vec<String> = nonkey.first().cloned().into_iter().collect();
    let rest: Vec<String> = nonkey.iter().skip(1).cloned().collect();
    let sorted_union = |extra: &[String]| -> Vec<String> {
        let s: BTreeSet<String> = key.iter().chain(extra).cloned().collect();
        s.into_iter().collect()
    };
    let left_attrs = sorted_union(&determined);
    let right_attrs = sorted_union(&rest);
    let joined = natural_join(&project(rows, &left_attrs), &left_attrs, &project(rows, &right_attrs), &right_attrs, heading);
    joined == project(rows, heading)
}

fn functionally_determines(rows: &[Row], attrs: &[String]) -> bool {
    let heading: Vec<String> = rows[0].keys().cloned().collect();
    let mut seen: std::collections::BTreeMap<Tuple, Tuple> = std::collections::BTreeMap::new();
    for r in rows {
        let k: Tuple = attrs.iter().map(|a| r[a].clone()).collect();
        let v: Tuple = heading.iter().map(|a| r[a].clone()).collect();
        if let Some(prev) = seen.get(&k) {
            if prev != &v {
                return false;
            }
        }
        seen.insert(k, v);
    }
    true
}

/// No proper subset of K determines the relation; dropping one attribute is enough.
fn key_is_minimal(rows: &[Row], key: &[String]) -> bool {
    (0..key.len()).all(|i| {
        let subset: Vec<String> = key.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, a)| a.clone()).collect();
        !functionally_determines(rows, &subset)
    })
}

fn route(local: &str, reason: &str, admitted: bool) -> FormOutcome {
    FormOutcome::new(local, reason)
        .with("contract_id", Value::String(RPCNF_ID.into()))
        .with("admitted", Value::Bool(admitted))
}

/// Admit a relation whose candidate key K determines U and whose join is lossless.
///
/// A row that carries chart coordinates and no relational key is refused.
/// This check does not solve the Einstein equations or quantum gravity.
pub fn evaluate_rpcnf(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    let parsed = parse_rows(fixture).and_then(|rows| Ok((rows, key_of(fixture)?)));
    let (rows, key) = match parsed {
        Ok(p) => p,
        Err(e) => return Ok(route("Unsupported", &e.message, false)),
    };
    let heading: Vec<String> = rows[0].keys().cloned().collect();
    let bare = heading.iter().any(|n| BARE_CHART_COORDINATES.contains(&n.as_str()));
    let missing_key = key.iter().any(|n| !heading.contains(n));
    if bare && missing_key {
        return Ok(route(
            "BareCoordinateContamination",
            "chart coordinates are present and relational key K is absent",
            false,
        ));
    }
    if bare {
        return Ok(route("BareCoordinateContamination", "bare chart coordinates are not attributes of U", false));
    }
    if missing_key {
        return Ok(route("NonKeyCoincidenceViolation", "candidate key K is not contained in U", false));
    }
    if !functionally_determines(&rows, &key) {
        return Ok(route("NonKeyCoincidenceViolation", "functional dependency K -> U fails", false));
    }
    if !heath_lossless(&rows, &heading, &key) {
        return Ok(route("LossyObserverDecomposition", "Heath join on K does not recover the relation", false));
    }
    let key_set: BTreeSet<&str> = key.iter().map(String::as_str).collect();
    if key_set != DEFAULT_KEY.into_iter().collect() {
        return Ok(route(
            "NonKeyCoincidenceViolation",
            "candidate key K is not exactly {phi0, phi1, phi2, phi3}",
            false,
        ));
    }
    if !key_is_minimal(&rows, &key) {
        return Ok(route("NonKeyCoincidenceViolation", "candidate key K is not minimal", false));
    }
    Ok(route("RelationalPointCertified", "K determines U and the Heath join is lossless", true))
}
