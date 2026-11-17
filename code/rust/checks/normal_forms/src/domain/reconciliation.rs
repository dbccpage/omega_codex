//! Observer freshness, loss-ledger, and reconciliation normal forms.
//!
//! Ports `normal_forms/domain/reconciliation.py`. The Python works on decoded
//! JSON (`dict`, `list`, `str`, numbers); this port takes and returns
//! [`serde_json::Value`]. Where the Python would raise `AttributeError` or
//! `TypeError` on a value of the wrong shape, the Rust returns a `TypeError`
//! [`DomainError`]. Account keys are rendered with Python `str()` semantics.

use std::collections::BTreeMap;

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

use super::error::{DomainError, DomainResult};
use super::pyfmt::{self, as_py_number, json_dumps_sorted, str_value, truthy};

/// An observer's freshness budget and authorized scopes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObserverSpec {
    /// Observer name.
    pub observer_id: String,
    /// Maximum tolerated replica lag.
    pub max_lag_seconds: i64,
    /// Scopes the observer may read.
    pub authorized_scopes: Vec<String>,
}

impl ObserverSpec {
    /// Poset order: tighter or equal budget and a subset of the scopes.
    pub fn is_more_stringent_than(&self, other: &ObserverSpec) -> bool {
        self.max_lag_seconds <= other.max_lag_seconds
            && self.authorized_scopes.iter().all(|s| other.authorized_scopes.contains(s))
    }
}

fn as_map<'a>(v: &'a Value, what: &str) -> DomainResult<&'a Map<String, Value>> {
    v.as_object().ok_or_else(|| DomainError::type_error(format!("{what} must be a mapping")))
}

fn get_or<'a>(m: &'a Map<String, Value>, key: &str, default: &'a Value) -> &'a Value {
    m.get(key).unwrap_or(default)
}

fn freshness_result(observer_id: &Value, route: &str, authorized: bool, reason: String) -> Value {
    json!({
        "observer_id": observer_id,
        "terminal_route": route,
        "authorized": authorized,
        "reason": reason,
    })
}

/// Observer-relative freshness under lag budgets and explicit scopes; one result per observer.
///
/// Missing scope refuses; a missing or negative lag conservatively invalidates;
/// an observer without declared scopes refuses. Freshness never grants authority.
pub fn evaluate_freshness(scenario: &Value) -> DomainResult<Vec<Value>> {
    let scenario = as_map(scenario, "scenario")?;
    let empty_obj = Value::Object(Map::new());
    let empty_list = Value::Array(Vec::new());
    let packet = as_map(get_or(scenario, "packet", &empty_obj), "packet")?;
    let observers_value = get_or(scenario, "observers", &empty_list);
    let observers: Vec<&Map<String, Value>> = match observers_value {
        Value::Array(items) => items.iter().map(|o| as_map(o, "observer")).collect::<DomainResult<_>>()?,
        _ => return Err(DomainError::type_error("observers must be a list of mappings")),
    };
    let null = Value::Null;
    let lag = get_or(packet, "replica_lag_seconds", &null);
    let scope = get_or(packet, "packet_scope", &null);
    let unknown = Value::String("unknown".to_string());

    let scope_text = match scope {
        Value::String(s) if !s.trim().is_empty() => s.clone(),
        _ => {
            return Ok(observers
                .iter()
                .map(|o| {
                    freshness_result(
                        get_or(o, "observer_id", &unknown),
                        "Refuse",
                        false,
                        "Packet scope is missing or malformed; freshness evaluation fails closed without explicit scope."
                            .to_string(),
                    )
                })
                .collect())
        }
    };
    let lag_num = match as_py_number(lag) {
        Some(n) if !n.is_negative() => n,
        _ => {
            return Ok(observers
                .iter()
                .map(|o| {
                    freshness_result(
                        get_or(o, "observer_id", &unknown),
                        "ConservativeInvalidate",
                        false,
                        "Replica lag is missing or null or malformed; unable to verify SLA budget.".to_string(),
                    )
                })
                .collect())
        }
    };
    Ok(observers
        .iter()
        .map(|o| {
            let observer_id = get_or(o, "observer_id", &unknown);
            let id_text = str_value(observer_id);
            let max_lag = get_or(o, "max_lag_seconds", &null);
            let scopes = match get_or(o, "authorized_scopes", &null) {
                Value::Array(items) => items,
                _ => {
                    return freshness_result(
                        observer_id,
                        "Refuse",
                        false,
                        format!("Observer '{id_text}' has missing or malformed authorized_scopes."),
                    )
                }
            };
            let max_num = match as_py_number(max_lag) {
                Some(n) if !n.is_negative() => n,
                _ => {
                    return freshness_result(
                        observer_id,
                        "ConservativeInvalidate",
                        false,
                        format!(
                            "Observer '{id_text}' has missing or invalid max_lag_seconds ({}).",
                            str_value(max_lag)
                        ),
                    )
                }
            };
            if !scopes.iter().any(|s| s.as_str() == Some(scope_text.as_str())) {
                return freshness_result(
                    observer_id,
                    "Refuse",
                    false,
                    format!("Observer is not authorized for packet scope: '{scope_text}'."),
                );
            }
            let authorized = lag_num.le(max_num);
            let (route, comparison) =
                if authorized { ("AuthorizedFresh", "is within") } else { ("RefreshRequired", "exceeds") };
            freshness_result(
                observer_id,
                route,
                authorized,
                format!(
                    "Replica lag ({}s) {comparison} the observer's max limit ({}s).",
                    str_value(lag),
                    str_value(max_lag)
                ),
            )
        })
        .collect())
}

/// Is freshness authorization monotone along an observer chain? Returns the violations.
pub fn verify_observer_lattice_monotonicity(poset_chain: &[Value], packet: &Value) -> DomainResult<(bool, Vec<String>)> {
    let scenario = json!({ "packet": packet, "observers": poset_chain });
    let results = evaluate_freshness(&scenario)?;
    let flags: Vec<bool> = results.iter().map(|r| r["authorized"].as_bool().unwrap_or(false)).collect();
    let id_of = |i: usize| -> String {
        poset_chain[i].as_object().and_then(|o| o.get("observer_id")).map(str_value).unwrap_or_else(|| "None".to_string())
    };
    let mut violations = Vec::new();
    for i in 0..flags.len().saturating_sub(1) {
        if flags[i] && !flags[i + 1] {
            violations.push(format!(
                "Monotonicity violation: {} authorized packet but less stringent observer {} refused",
                id_of(i),
                id_of(i + 1)
            ));
        }
    }
    Ok((violations.is_empty(), violations))
}

fn py_len(v: &Value) -> DomainResult<usize> {
    match v {
        Value::Array(a) => Ok(a.len()),
        Value::Object(m) => Ok(m.len()),
        Value::String(s) => Ok(s.chars().count()),
        _ => Err(DomainError::type_error("object has no len()")),
    }
}

fn py_list(v: &Value) -> DomainResult<Value> {
    match v {
        Value::Array(_) => Ok(v.clone()),
        Value::String(s) => Ok(Value::Array(s.chars().map(|c| Value::String(c.to_string())).collect())),
        Value::Object(m) => Ok(Value::Array(m.keys().map(|k| Value::String(k.clone())).collect())),
        _ => Err(DomainError::type_error("object is not iterable")),
    }
}

/// The SHA-256 seal of a loss ledger: `json.dumps` of the canonical preimage, sorted and compact.
pub fn loss_ledger_digest(entries: &Value, erased: &Value, record_count: &Value, trigger: &Value) -> DomainResult<String> {
    let mut pre = Map::new();
    pre.insert("entries".to_string(), entries.clone());
    pre.insert("erased_attributes".to_string(), py_list(erased)?);
    pre.insert("record_count".to_string(), record_count.clone());
    pre.insert("trigger_id".to_string(), Value::String(str_value(trigger)));
    let bytes = json_dumps_sorted(&Value::Object(pre));
    let digest = Sha256::digest(bytes.as_bytes());
    Ok(digest.iter().map(|b| format!("{b:02x}")).collect())
}

/// Is a declared loss ledger sealed and untampered?
pub fn verify_loss_ledger_integrity(loss_ledger: &Value) -> DomainResult<(bool, Option<String>)> {
    let Some(ledger) = loss_ledger.as_object() else {
        return Ok((false, Some("Loss ledger is not a dictionary".to_string())));
    };
    let null = Value::Null;
    let erased = get_or(ledger, "erased_attributes", &null);
    if !truthy(erased) {
        return Ok((false, Some("Loss ledger has no declared erased attributes".to_string())));
    }
    let entries = ledger.get("entries").filter(|e| !e.is_null());
    let sealed = ledger.get("sealed") == Some(&Value::Bool(true)) || ledger.get("is_sealed") == Some(&Value::Bool(true));
    if sealed && entries.is_none() {
        return Ok((false, Some("Declared sealed loss ledger is missing entries".to_string())));
    }
    if let Some(entries) = entries {
        let rec = get_or(ledger, "record_count", &null);
        if rec.is_null() {
            return Ok((false, Some("Loss ledger has entries but missing mandatory record_count".to_string())));
        }
        let n = py_len(entries)?;
        let matches = as_py_number(rec).map(|r| r.equals_count(n)).unwrap_or(false);
        if !matches {
            return Ok((false, Some(format!("Record count mismatch: declared {}, actual {n}", str_value(rec)))));
        }
        let merkle = ledger.get("merkle_digest").filter(|v| truthy(v)).or_else(|| ledger.get("head_digest"));
        let merkle = match merkle {
            Some(m) if truthy(m) => m,
            _ => {
                return Ok((
                    false,
                    Some("Loss ledger is unsealed (mandatory cryptographic digest merkle_digest is missing)".to_string()),
                ))
            }
        };
        let empty = Value::String(String::new());
        let expected = loss_ledger_digest(entries, erased, rec, get_or(ledger, "trigger_id", &empty))?;
        if merkle.as_str() != Some(expected.as_str()) {
            return Ok((
                false,
                Some(format!("Digest mismatch: declared {}, computed {expected}", str_value(merkle))),
            ));
        }
    }
    Ok((true, None))
}

fn account_key(record: &Map<String, Value>) -> String {
    let usd = Value::String("USD".to_string());
    let account = record.get("account_id").map(str_value).unwrap_or_else(|| "None".to_string());
    format!("{account}:{}", str_value(get_or(record, "currency", &usd)))
}

fn amount(record: &Map<String, Value>, field: &str) -> DomainResult<i64> {
    match record.get(field) {
        None => Ok(0),
        Some(v) => match as_py_number(v) {
            Some(pyfmt::PyNumber::Int(i)) => {
                i64::try_from(i).map_err(|_| DomainError::value(format!("{field} is outside the 64-bit range")))
            }
            _ => Err(DomainError::type_error(format!("{field} must be an integer amount"))),
        },
    }
}

fn add_checked(a: i64, b: i64) -> DomainResult<i64> {
    a.checked_add(b).ok_or_else(|| DomainError::value("amount total overflows 64 bits"))
}

fn aggregate_amounts(records: &[Value], field: &str) -> DomainResult<BTreeMap<String, i64>> {
    let mut totals = BTreeMap::new();
    for r in records {
        let r = as_map(r, "record")?;
        let key = account_key(r);
        let prev = totals.get(&key).copied().unwrap_or(0);
        totals.insert(key, add_checked(prev, amount(r, field)?)?);
    }
    Ok(totals)
}

/// Classify a discrepancy cochain: `(terminal route, obstruction class)`.
pub fn classify_defect_cocycle(
    discrepancies: &BTreeMap<String, i64>,
    pending_compensations: &[Value],
) -> DomainResult<(String, String)> {
    if discrepancies.is_empty() {
        return Ok(("Preserve".to_string(), "[0]".to_string()));
    }
    let sums = aggregate_amounts(pending_compensations, "amount_cents")?;
    let exact = discrepancies.iter().all(|(k, d)| sums.get(k).copied().unwrap_or(0) == *d);
    if exact && discrepancies.len() == sums.len() {
        return Ok(("Repair".to_string(), "[0]".to_string()));
    }
    Ok(("Refuse".to_string(), "[NonZero - UnreconciledDiscrepancy]".to_string()))
}

fn not_authorized(case_id: &Value, route: &str, class: &str, certified: bool, reason: String) -> Value {
    json!({
        "case_id": case_id,
        "decision": "NotAuthorized",
        "terminal_route": route,
        "obstruction_class": class,
        "repair": null,
        "certified": certified,
        "authorized": false,
        "reconciled": false,
        "reason": reason,
    })
}

fn target_verifier_failure(case_id: &Value, verifier: &Value) -> DomainResult<Option<Value>> {
    if let Value::String(s) = verifier {
        return Ok(Some(not_authorized(
            case_id,
            "MissingVerifier",
            "[NonZero - UnauthenticatedVerifierString]",
            false,
            format!("Target verifier '{s}' is a bare string claim; authenticated execution record is required."),
        )));
    }
    let outcome = if truthy(verifier) { as_map(verifier, "target_verifier")?.get("outcome") } else { None };
    match outcome.and_then(Value::as_str) {
        Some("pending") => Ok(Some(not_authorized(
            case_id,
            "AuthorityLaundering",
            "[0]",
            true,
            "Morphism has valid structure but active target verifier has not completed verification.".to_string(),
        ))),
        Some("verified") => Ok(None),
        _ => Ok(Some(not_authorized(
            case_id,
            "MissingVerifier",
            "[NonZero - MissingVerifier]",
            false,
            "No policy verifier is associated with target domain state.".to_string(),
        ))),
    }
}

fn loss_ledger_failure(case_id: &Value, morphism: &Map<String, Value>, ledger: &Value) -> DomainResult<Option<Value>> {
    if morphism.get("kind").and_then(Value::as_str) != Some("quotient_projection") {
        return Ok(None);
    }
    let erased_ok = truthy(ledger) && truthy(as_map(ledger, "loss_ledger")?.get("erased_attributes").unwrap_or(&Value::Null));
    if !erased_ok {
        return Ok(Some(not_authorized(
            case_id,
            "LossLedgerMissing",
            "[NonZero - MissingLossLedger]",
            false,
            "Lossy quotient projection erases attributes without a declared, sealed LossLedger.".to_string(),
        )));
    }
    let (ok, error) = verify_loss_ledger_integrity(ledger)?;
    if ok {
        return Ok(None);
    }
    Ok(Some(not_authorized(
        case_id,
        "LossLedgerTampered",
        "[NonZero - TamperedLossLedger]",
        false,
        format!("Loss ledger failed cryptographic seal verification: {}", error.unwrap_or_else(|| "None".to_string())),
    )))
}

fn list_field<'a>(m: &'a Map<String, Value>, key: &str) -> DomainResult<&'a [Value]> {
    match m.get(key) {
        None => Ok(&[]),
        Some(Value::Array(items)) => Ok(items),
        Some(_) => Err(DomainError::type_error(format!("{key} must be a list"))),
    }
}

/// Evaluate a cross-domain reconciliation morphism under the boundary-quotient normal form.
pub fn evaluate_reconciliation(case: &Value) -> DomainResult<Value> {
    let case = as_map(case, "case")?;
    let unknown = Value::String("unknown".to_string());
    let case_id = get_or(case, "case_id", &unknown);
    let null = Value::Null;
    if let Some(f) = target_verifier_failure(case_id, get_or(case, "target_verifier", &null))? {
        return Ok(f);
    }
    let empty = Value::Object(Map::new());
    let morphism = as_map(get_or(case, "morphism", &empty), "morphism")?;
    if let Some(f) = loss_ledger_failure(case_id, morphism, get_or(case, "loss_ledger", &null))? {
        return Ok(f);
    }
    let source = list_field(morphism, "source_records")?;
    let target = list_field(morphism, "target_state")?;
    let pending = list_field(morphism, "pending_compensations")?;
    let projected = aggregate_amounts(source, "amount_cents")?;
    let mut balances: BTreeMap<String, i64> = BTreeMap::new();
    for r in target {
        let r = as_map(r, "record")?;
        balances.insert(account_key(r), amount(r, "balance_cents")?);
    }
    let mut discrepancies: BTreeMap<String, i64> = BTreeMap::new();
    for key in projected.keys().chain(balances.keys()) {
        let t = balances.get(key).copied().unwrap_or(0);
        let p = projected.get(key).copied().unwrap_or(0);
        let d = t.checked_sub(p).ok_or_else(|| DomainError::value("balance difference overflows 64 bits"))?;
        if d != 0 {
            discrepancies.insert(key.clone(), d);
        }
    }
    if discrepancies.is_empty() {
        return Ok(json!({
            "case_id": case_id,
            "decision": "Authorized",
            "terminal_route": "Preserve",
            "obstruction_class": "[0]",
            "repair": null,
            "certified": true,
            "authorized": true,
            "reconciled": true,
            "reason": "Bidirectional reconciliation commute is exact with zero obstruction.",
        }));
    }
    let sums = aggregate_amounts(pending, "amount_cents")?;
    let exact = discrepancies.iter().all(|(k, d)| sums.get(k).copied().unwrap_or(0) == *d);
    if exact && discrepancies.len() == sums.len() {
        return Ok(json!({
            "case_id": case_id,
            "decision": "Authorized",
            "terminal_route": "Repair",
            "obstruction_class": "[0]",
            "repair": {
                "compensating_cochains": pending,
                "reconciled_balances": balances,
            },
            "certified": true,
            "authorized": true,
            "reconciled": true,
            "reason": "Defect cochain is coboundary exact; resolved via verified compensating witness.",
        }));
    }
    let keys: Vec<String> = discrepancies.keys().cloned().collect();
    Ok(json!({
        "case_id": case_id,
        "decision": "NotAuthorized",
        "terminal_route": "Refuse",
        "obstruction_class": "[NonZero - UnreconciledDiscrepancy]",
        "repair": null,
        "certified": false,
        "authorized": false,
        "reconciled": false,
        "discrepancies": discrepancies,
        "reason": format!(
            "Morphism exhibits non-trivial homological obstruction across accounts: {}.",
            pyfmt::list_repr_str(&keys)
        ),
    }))
}
