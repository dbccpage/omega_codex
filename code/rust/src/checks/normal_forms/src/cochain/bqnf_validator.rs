//! Boundary-Quotient Normal Form (BQNF) pure domain validator.
//!
//! Ports domain/bqnf_validator.py: CDC events are evaluated against a
//! declared query boundary. Scalar extremum and scalar mean reports are
//! insufficient (Unsupported); a mean carrying (SUM, COUNT) and a predicated
//! SUM are repaired exactly by a coboundary delta. Values in event images are
//! JSON values read with Python semantics (`float()`, `int()`, `str()`).

use super::pyval::{py_eq, py_float, py_int, py_iter, py_str, str_list_repr, truthy, PyError, PyErrorKind};
use super::rop::{Refusal, RopResult};
use num_traits::ToPrimitive;
use serde_json::{Map, Value};

type Record = Map<String, Value>;

/// Declared query boundary for incremental change maintenance.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BqnfBoundary {
    pub relations: Vec<String>,
    pub attributes: Vec<String>,
    pub predicates: Vec<String>,
    pub groups: Vec<String>,
    pub aggregates: Vec<String>,
    pub retained_structure: Vec<String>,
}

fn str_items(data: &Record, key: &str) -> Result<Vec<String>, PyError> {
    let Some(v) = data.get(key) else { return Ok(Vec::new()) };
    py_iter(v)?
        .into_iter()
        .map(|item| match item {
            Value::String(s) => Ok(s),
            other => Err(PyError::type_error(format!(
                "boundary {key} entries must be strings, got {}",
                super::pyval::py_repr(&other)
            ))),
        })
        .collect()
}

impl BqnfBoundary {
    /// `BqnfBoundary.from_dict`. Each field is iterated as Python `tuple()`
    /// iterates (a string gives its characters, a mapping its keys); entries
    /// must be strings (a non-string entry is refused as TypeError here).
    pub fn from_dict(data: &Record) -> Result<BqnfBoundary, PyError> {
        Ok(BqnfBoundary {
            relations: str_items(data, "relations")?,
            attributes: str_items(data, "attributes")?,
            predicates: str_items(data, "predicates")?,
            groups: str_items(data, "groups")?,
            aggregates: str_items(data, "aggregates")?,
            retained_structure: str_items(data, "retained_structure")?,
        })
    }
}

/// CDC write event containing operation type and before/after images.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct BqnfCdcEvent {
    pub op: String,
    pub relation: String,
    pub old: Option<Record>,
    pub new: Option<Record>,
}

fn image(data: &Record, key: &str) -> Result<Option<Record>, PyError> {
    match data.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Object(m)) => Ok(Some(m.clone())),
        // `event.old or {}` reads a falsy image as an empty mapping.
        Some(v) if !truthy(v) => Ok(None),
        Some(v) => Err(PyError::type_error(format!(
            "event {key} image must be a mapping, got '{}'",
            super::pyval::type_name(v)
        ))),
    }
}

impl BqnfCdcEvent {
    pub fn new(op: &str, relation: &str, old: Option<Record>, new: Option<Record>) -> Self {
        BqnfCdcEvent { op: op.to_string(), relation: relation.to_string(), old, new }
    }

    /// `BqnfCdcEvent.from_dict`: op defaults to UPDATE and is upper-cased.
    pub fn from_dict(data: &Record) -> Result<BqnfCdcEvent, PyError> {
        let op = data.get("op").map_or_else(|| "UPDATE".to_string(), py_str).to_uppercase();
        let relation = data.get("relation").map_or_else(String::new, py_str);
        Ok(BqnfCdcEvent { op, relation, old: image(data, "old")?, new: image(data, "new")? })
    }
}

/// The repair a Repair decision carries.
#[derive(Clone, Debug, PartialEq)]
pub enum BqnfRepair {
    /// Mean maintained through (SUM, COUNT); the new state is present when an
    /// initial (sum, count) state was supplied.
    Average {
        group_key: Value,
        delta_sum: f64,
        delta_count: i64,
        new_state: Option<AverageState>,
    },
    /// Predicated SUM revenue delta.
    Revenue { customer_id: Value, delta_revenue: f64 },
}

/// Repaired (sum, count, mean) of an average report.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AverageState {
    pub new_sum: f64,
    pub new_count: i64,
    pub new_mean: f64,
}

impl BqnfRepair {
    /// The Python repair dictionary.
    pub fn to_map(&self) -> Map<String, Value> {
        let mut m = Map::new();
        match self {
            BqnfRepair::Average { group_key, delta_sum, delta_count, new_state } => {
                m.insert("group_key".into(), group_key.clone());
                m.insert("delta_sum".into(), Value::from(*delta_sum));
                m.insert("delta_count".into(), Value::from(*delta_count));
                if let Some(s) = new_state {
                    m.insert("new_sum".into(), Value::from(s.new_sum));
                    m.insert("new_count".into(), Value::from(s.new_count));
                    m.insert("new_mean".into(), Value::from(s.new_mean));
                }
            }
            BqnfRepair::Revenue { customer_id, delta_revenue } => {
                m.insert("customer_id".into(), customer_id.clone());
                m.insert("delta_revenue".into(), Value::from(*delta_revenue));
            }
        }
        m
    }

    /// A numeric field of the repair dictionary by name.
    pub fn get_f64(&self, key: &str) -> Option<f64> {
        self.to_map().get(key).and_then(Value::as_f64)
    }
}

/// Result of BQNF change evaluation against a declared boundary.
#[derive(Clone, Debug, PartialEq)]
pub struct BqnfEvaluationResult {
    pub normal_form: String,
    pub decision: String,
    pub terminal_route: String,
    pub obstruction_class: String,
    pub repair: Option<BqnfRepair>,
    pub evidence_sufficient: bool,
    pub certified: bool,
    pub authorized: bool,
    pub reason: Option<String>,
}

impl BqnfEvaluationResult {
    /// `to_dict()`: `reason` is present only when set.
    pub fn to_map(&self) -> Map<String, Value> {
        let mut m = Map::new();
        m.insert("normal_form".into(), Value::String(self.normal_form.clone()));
        m.insert("decision".into(), Value::String(self.decision.clone()));
        m.insert("terminal_route".into(), Value::String(self.terminal_route.clone()));
        m.insert("obstruction_class".into(), Value::String(self.obstruction_class.clone()));
        m.insert("repair".into(), self.repair.as_ref().map_or(Value::Null, |r| Value::Object(r.to_map())));
        m.insert("evidence_sufficient".into(), Value::Bool(self.evidence_sufficient));
        m.insert("certified".into(), Value::Bool(self.certified));
        m.insert("authorized".into(), Value::Bool(self.authorized));
        if let Some(r) = &self.reason {
            m.insert("reason".into(), Value::String(r.clone()));
        }
        m
    }
}

fn result(
    decision: &str,
    obstruction: &str,
    repair: Option<BqnfRepair>,
    evidence: bool,
    certified: bool,
    reason: Option<String>,
) -> BqnfEvaluationResult {
    BqnfEvaluationResult {
        normal_form: "BQNF".into(),
        decision: decision.into(),
        terminal_route: decision.into(),
        obstruction_class: obstruction.into(),
        repair,
        evidence_sufficient: evidence,
        certified,
        authorized: false,
        reason,
    }
}

fn empty() -> Record {
    Record::new()
}

fn evidence_failure(boundary: &BqnfBoundary, event: &BqnfCdcEvent) -> Option<BqnfEvaluationResult> {
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    let missing_old: Vec<String> = boundary.attributes.iter().filter(|a| !old.contains_key(*a)).cloned().collect();
    let missing_new: Vec<String> = boundary.attributes.iter().filter(|a| !new.contains_key(*a)).cloned().collect();
    let reason = if event.op == "INSERT" && !missing_new.is_empty() {
        format!("INSERT event missing required attributes: {}", str_list_repr(&missing_new))
    } else if event.op == "DELETE" && !missing_old.is_empty() {
        format!("DELETE event missing required attributes: {}", str_list_repr(&missing_old))
    } else if event.op != "INSERT" && event.op != "DELETE" && (!missing_old.is_empty() || !missing_new.is_empty()) {
        format!(
            "Missing required columns in event. Old missing: {}, New missing: {}",
            str_list_repr(&missing_old),
            str_list_repr(&missing_new)
        )
    } else {
        return None;
    };
    Some(result("Invalidate", "[NonZero - MissingEvidence]", None, false, false, Some(reason)))
}

fn boundary_unchanged(boundary: &BqnfBoundary, event: &BqnfCdcEvent) -> bool {
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    let null = Value::Null;
    event.op == "UPDATE"
        && !boundary
            .attributes
            .iter()
            .any(|a| !py_eq(old.get(a).unwrap_or(&null), new.get(a).unwrap_or(&null)))
}

fn has_average_structure(boundary: &BqnfBoundary, initial_state: Option<&Record>) -> bool {
    let retained = &boundary.retained_structure;
    let state_has_pair = initial_state.is_some_and(|s| s.contains_key("count") && s.contains_key("sum"));
    retained.iter().any(|item| item == "COUNT") || retained.iter().any(|item| item.contains("COUNT")) || state_has_pair
}

fn value_attribute<'a>(boundary: &'a BqnfBoundary, preferred: &'a str, fallback: &'a str) -> Result<&'a str, PyError> {
    if boundary.attributes.iter().any(|a| a == preferred) {
        return Ok(preferred);
    }
    if boundary.attributes.iter().any(|a| a == fallback) {
        return Ok(fallback);
    }
    boundary
        .attributes
        .first()
        .map(String::as_str)
        .ok_or_else(|| PyError::new(PyErrorKind::IndexError, "tuple index out of range"))
}

fn key_error(key: &str) -> PyError {
    PyError::new(PyErrorKind::KeyError, super::pyval::str_repr(key))
}

fn field<'a>(record: &'a Record, key: &str) -> Result<&'a Value, PyError> {
    record.get(key).ok_or_else(|| key_error(key))
}

fn average_delta(event: &BqnfCdcEvent, attr: &str) -> Result<(f64, i64), PyError> {
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    match event.op.as_str() {
        "INSERT" => Ok((py_float(field(new, attr)?)?, 1)),
        "DELETE" => Ok((-py_float(field(old, attr)?)?, -1)),
        _ => Ok((py_float(field(new, attr)?)? - py_float(field(old, attr)?)?, 0)),
    }
}

fn evaluate_average(
    boundary: &BqnfBoundary,
    event: &BqnfCdcEvent,
    initial_state: Option<&Record>,
) -> Result<BqnfEvaluationResult, PyError> {
    if !has_average_structure(boundary, initial_state) {
        return Ok(result(
            "Unsupported",
            "[NonZero - LimitOfSubstrate]",
            None,
            true,
            false,
            Some(
                "Aggregate AVG requires auxiliary state (SUM, COUNT) to maintain incrementally; \
                 scalar mean alone suffers from report insufficiency."
                    .into(),
            ),
        ));
    }
    let attr = value_attribute(boundary, "value", "amount")?;
    let group_attribute = boundary.groups.first().map_or("dataset_id", String::as_str);
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    let group_value = new.get(group_attribute).or_else(|| old.get(group_attribute)).cloned().unwrap_or(Value::Null);
    let (delta_sum, delta_count) = average_delta(event, attr)?;
    let new_state = match initial_state {
        Some(s) if s.contains_key("sum") && s.contains_key("count") => {
            let new_sum = py_float(&s["sum"])? + delta_sum;
            let count = py_int(&s["count"])?
                .to_i64()
                .ok_or_else(|| PyError::overflow("count exceeds the i64 range"))?;
            let new_count = count.checked_add(delta_count).ok_or_else(|| PyError::overflow("count exceeds the i64 range"))?;
            let new_mean = if new_count > 0 { new_sum / new_count as f64 } else { 0.0 };
            Some(AverageState { new_sum, new_count, new_mean })
        }
        _ => None,
    };
    Ok(result(
        "Repair",
        "[0]",
        Some(BqnfRepair::Average { group_key: group_value, delta_sum, delta_count, new_state }),
        true,
        true,
        None,
    ))
}

fn predicate_activity(boundary: &BqnfBoundary, event: &BqnfCdcEvent) -> (bool, bool) {
    let Some(predicate) = boundary.predicates.first() else { return (true, true) };
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    match event.op.as_str() {
        "INSERT" => (false, BqnfValidator::parse_predicate(predicate, new)),
        "DELETE" => (BqnfValidator::parse_predicate(predicate, old), false),
        _ => (BqnfValidator::parse_predicate(predicate, old), BqnfValidator::parse_predicate(predicate, new)),
    }
}

fn revenue_delta(was_active: bool, is_active: bool, old: f64, new: f64) -> f64 {
    match (was_active, is_active) {
        (true, true) => new - old,
        (false, true) => new,
        (true, false) => -old,
        (false, false) => 0.0,
    }
}

fn evaluate_sum(boundary: &BqnfBoundary, event: &BqnfCdcEvent) -> Result<BqnfEvaluationResult, PyError> {
    let (was_active, is_active) = predicate_activity(boundary, event);
    let attr = value_attribute(boundary, "amount", "value")?;
    let e = empty();
    let old = event.old.as_ref().unwrap_or(&e);
    let new = event.new.as_ref().unwrap_or(&e);
    let zero = Value::from(0);
    let old_amount = py_float(old.get(attr).unwrap_or(&zero))?;
    let new_amount = py_float(new.get(attr).unwrap_or(&zero))?;
    let delta = revenue_delta(was_active, is_active, old_amount, new_amount);
    let repairing = was_active || is_active;
    let group_attribute = boundary.groups.first().map_or("customer_id", String::as_str);
    let customer_id = new.get(group_attribute).or_else(|| old.get(group_attribute)).cloned().unwrap_or(Value::Null);
    let repair = repairing.then_some(BqnfRepair::Revenue { customer_id, delta_revenue: delta });
    Ok(result(if repairing { "Repair" } else { "Preserve" }, "[0]", repair, true, true, None))
}

/// Evaluates CDC events against declared BQNF boundaries.
pub struct BqnfValidator;

impl BqnfValidator {
    /// Evaluate simple equality predicates like `status = paid`.
    pub fn parse_predicate(predicate: &str, record: &Record) -> bool {
        let Some((left, right)) = predicate.split_once('=') else { return true };
        let left = super::pyval::py_strip(left);
        let right = super::pyval::py_strip(right).trim_matches(['\'', '"']);
        let val = record.get(left).map_or_else(String::new, py_str);
        val == right
    }

    /// Evaluate a CDC event against a boundary. Errors are the exceptions
    /// the Python raises on malformed values (IndexError, KeyError,
    /// TypeError, ValueError, OverflowError).
    pub fn evaluate(
        boundary: &BqnfBoundary,
        event: &BqnfCdcEvent,
        initial_state: Option<&Record>,
    ) -> Result<BqnfEvaluationResult, PyError> {
        if !boundary.relations.contains(&event.relation) {
            return Ok(result("Preserve", "[0]", None, true, true, Some("Relation is outside the declared boundary.".into())));
        }
        if !matches!(event.op.as_str(), "INSERT" | "UPDATE" | "DELETE") {
            return Ok(result(
                "Unsupported",
                "[NonZero - LimitOfSubstrate]",
                None,
                true,
                false,
                Some(format!("Unsupported CDC operation: {}", event.op)),
            ));
        }
        if let Some(failure) = evidence_failure(boundary, event) {
            return Ok(failure);
        }
        if boundary_unchanged(boundary, event) {
            return Ok(result("Preserve", "[0]", None, true, true, Some("No columns tracked by the boundary were modified.".into())));
        }
        if boundary.aggregates.iter().any(|a| a.starts_with("MAX") || a.starts_with("MIN")) {
            return Ok(result(
                "Unsupported",
                "[NonZero - LimitOfSubstrate]",
                None,
                true,
                false,
                Some(
                    "Aggregate functions MAX/MIN without extremum witness require auxiliary state or full table recomputation."
                        .into(),
                ),
            ));
        }
        if boundary.aggregates.iter().any(|a| a.starts_with("AVG")) {
            return evaluate_average(boundary, event, initial_state);
        }
        evaluate_sum(boundary, event)
    }

    /// A typed refusal when malformed values cannot be evaluated.
    pub fn evaluate_result(
        boundary: &BqnfBoundary,
        event: &BqnfCdcEvent,
        initial_state: Option<&Record>,
    ) -> RopResult<BqnfEvaluationResult> {
        Self::evaluate(boundary, event, initial_state)
            .map_err(|e| Refusal::internal("BQNF_EVALUATION_REFUSED", &e.message, "bqnf.evaluate"))
    }

    /// Entrypoint for dictionary case representations (`boundary`, `event`, `initial_state`).
    pub fn evaluate_case(case: &Record) -> Result<Map<String, Value>, PyError> {
        let e = empty();
        let as_map = |key: &str| -> Result<Record, PyError> {
            match case.get(key) {
                None => Ok(e.clone()),
                Some(Value::Object(m)) => Ok(m.clone()),
                Some(v) => Err(PyError::new(
                    PyErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'get'", super::pyval::type_name(v)),
                )),
            }
        };
        let boundary = BqnfBoundary::from_dict(&as_map("boundary")?)?;
        let event = BqnfCdcEvent::from_dict(&as_map("event")?)?;
        let initial_state = match case.get("initial_state") {
            None | Some(Value::Null) => None,
            Some(Value::Object(m)) => Some(m.clone()),
            Some(v) => {
                return Err(PyError::type_error(format!(
                    "initial_state must be a mapping, got '{}'",
                    super::pyval::type_name(v)
                )))
            }
        };
        Ok(Self::evaluate(&boundary, &event, initial_state.as_ref())?.to_map())
    }
}
