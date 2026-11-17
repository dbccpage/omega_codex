//! The four demo modules the multi-hop pipeline is built from.
//!
//! Ports:
//! - `normal_forms/paid_revenue_example.py`: [`evaluate_bqnf`] (a thin call of the BQNF validator);
//! - `normal_forms/unverified_certificate_example.py`: [`evaluate_certificate`];
//! - `normal_forms/observer_freshness_example.py`: `evaluate_freshness`,
//!   `ObserverSpec` and `verify_observer_lattice_monotonicity`;
//! - `normal_forms/reconciliation_example.py`: `verify_loss_ledger_integrity`,
//!   `classify_defect_cocycle` and `evaluate_reconciliation`.
//!
//! The freshness and reconciliation functions have the same bodies as
//! `normal_forms/domain/reconciliation.py`, whose port in
//! [`crate::domain::reconciliation`] is re-exported here rather than copied.
//! The `main()` demos (reading `normal_forms/data/*.json` and printing) are not
//! ported; their cases are replayed in the tests instead.

use serde_json::{json, Map, Value};

use crate::cochain::bqnf_validator::BqnfValidator;
use crate::cochain::pyval::{py_eq, py_str, truthy, PyError};

pub use crate::domain::reconciliation::{
    classify_defect_cocycle, evaluate_freshness, evaluate_reconciliation, verify_observer_lattice_monotonicity,
    ObserverSpec,
};

/// `paid_revenue_example.evaluate_bqnf`: evaluate a BQNF case dictionary.
pub fn evaluate_bqnf(case: &Map<String, Value>) -> Result<Map<String, Value>, PyError> {
    BqnfValidator::evaluate_case(case)
}

/// A callable verifier or policy: returns the truth value of the call, or the
/// text of the exception it raised.
pub type CertificateCheck<'a> = &'a dyn Fn(&Map<String, Value>) -> Result<bool, String>;

/// A verifier or policy argument of [`evaluate_certificate`]: a decoded JSON
/// value (a dictionary, a bare string, or anything else) or a callable.
#[derive(Clone, Copy)]
pub enum Authority<'a> {
    Record(&'a Value),
    Callable(CertificateCheck<'a>),
}

fn decision(cert_id: &Value, authorized: bool, route: &str, reason: String, certified: bool) -> Value {
    json!({
        "certificate_id": cert_id,
        "decision": if authorized { "Authorized" } else { "NotAuthorized" },
        "terminal_route": route,
        "reason": reason,
        "certified": certified,
        "authorized": authorized,
    })
}

fn resolve<'a>(given: Option<Authority<'a>>, cert: &'a Map<String, Value>, key: &str) -> Option<Authority<'a>> {
    match given {
        Some(Authority::Record(Value::Null)) | None => cert.get(key).filter(|v| !v.is_null()).map(Authority::Record),
        other => other,
    }
}

/// Certificate well-formedness, independent verifier replay, and policy authorization.
///
/// A stored `verifier_outcome: verified` never creates authority by itself;
/// authorization needs an executed independent verifier with outcome
/// `verified` and a separate accepting policy whose scope matches the target regime.
/// `verifier` and `policy` default to the certificate's `independent_verifier`
/// and `policy_decision` fields.
pub fn evaluate_certificate(
    cert: &Map<String, Value>,
    verifier: Option<Authority<'_>>,
    policy: Option<Authority<'_>>,
) -> Value {
    let unknown = Value::String("unknown".into());
    let cert_id = cert.get("certificate_id").unwrap_or(&unknown);
    let raw_outcome = cert.get("verifier_outcome");
    let active_verifier = resolve(verifier, cert, "independent_verifier");
    let active_policy = resolve(policy, cert, "policy_decision");
    let is_str = |v: Option<&Value>, s: &str| v.and_then(Value::as_str) == Some(s);

    let verifier_pending =
        matches!(active_verifier, Some(Authority::Record(Value::Object(m))) if is_str(m.get("outcome"), "pending"));
    if is_str(raw_outcome, "pending") || verifier_pending {
        let reason = "Certificate row exists but active verifier has not completed verification";
        return decision(cert_id, false, "AuthorityLaundering", reason.into(), true);
    }
    let Some(active_verifier) = active_verifier else {
        if is_str(raw_outcome, "verified") {
            let reason = "Stored verifier_outcome: 'verified' is self-declared; independent verifier execution is required";
            return decision(cert_id, false, "Refuse", reason.into(), false);
        }
        let reason = "No policy verifier is associated with this certificate schema";
        return decision(cert_id, false, "MissingVerifier", reason.into(), false);
    };

    let outcome: Value = match active_verifier {
        Authority::Callable(f) => match f(cert) {
            Ok(true) => "verified".into(),
            Ok(false) => "rejected".into(),
            Err(e) => format!("error: {e}").into(),
        },
        Authority::Record(Value::Object(m)) => {
            if m.get("executed") == Some(&Value::Bool(true)) {
                m.get("outcome").cloned().unwrap_or(Value::Null)
            } else {
                "unexecuted".into()
            }
        }
        Authority::Record(Value::String(_)) => "unverified_string_claim".into(),
        Authority::Record(_) => Value::Null,
    };
    if outcome.as_str() != Some("verified") {
        let route = if outcome.as_str() == Some("pending") { "AuthorityLaundering" } else { "MissingVerifier" };
        let reason = format!("Independent verifier execution did not confirm validity (outcome: {})", py_str(&outcome));
        return decision(cert_id, false, route, reason, false);
    }

    let Some(active_policy) = active_policy else {
        let reason = "Certificate verified by independent verifier, but policy authorization is absent";
        return decision(cert_id, false, "Refuse", reason.into(), true);
    };
    let (accepted, scope) = match active_policy {
        Authority::Record(Value::Object(m)) => {
            (m.get("accepted").is_some_and(truthy), m.get("authorized_scope").filter(|v| !v.is_null()))
        }
        Authority::Callable(f) => (f(cert).unwrap_or(false), None),
        Authority::Record(_) => (false, None),
    };
    if !accepted {
        let reason = "Active authority policy rejected authorization for this certificate";
        return decision(cert_id, false, "Refuse", reason.into(), true);
    }
    if let (Some(scope), Some(target)) = (scope, cert.get("target_regime").filter(|v| !v.is_null())) {
        if !py_eq(scope, target) {
            let reason =
                format!("Verifier scope '{}' does not match target regime '{}'", py_str(scope), py_str(target));
            return decision(cert_id, false, "Reject", reason, true);
        }
    }
    let reason = "Morphism certificate successfully validated by independent verifier and accepted by active policy";
    decision(cert_id, true, "Accept", reason.into(), true)
}
