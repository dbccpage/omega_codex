//! The finite reserve institution used as the Paper 011 baseline: the request,
//! its evaluator, the independent receipt checker and the registered Lean
//! proof check (`witnessed_decisions.institution`, `institution_checker` and
//! `proofs` of the frozen longitudinal publication source).
//!
//! The proof source is the repository's pinned
//! `fm/lean/CognitiveWarfare/Source/Institution.lean`, byte-identical to the
//! `lean4/Institution.lean` that the archived replay copied into place.

use crate::py::{int, py_eq, Object};
use crate::finite_decisions::digest;
use regex::Regex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    thread,
    time::{Duration, Instant},
};

pub const CHECKER: &str = "finite-institution/1";
pub const SCHEMA: &str = "institution-ledger/1";
pub const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";
pub const PROOF_SOURCE: &str = "fm/lean/CognitiveWarfare/Source/Institution.lean";
const EXPECTED_SOURCE_SHA256: &str = "a69a8eb9caa12a5426d9c1c824d352c1d2c5f663d166cb1bd9796c31fe45f291";
const NAMES: [&str; 8] = [
    "witness_states",
    "ambiguity",
    "total_threshold",
    "no_total_readout",
    "bit_suffices",
    "transmission_no_promotion",
    "revision_no_promotion",
    "authorization_requires_both",
];
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
// A cold `lean +leanprover/lean4:v4.35.0` elaboration of Institution.lean exceeds 20s.
const PROOF_TIMEOUT: Duration = Duration::from_secs(180);

fn hash(value: &Value) -> String {
    digest(value).expect("JSON digest")
}

pub fn reserve_request() -> Value {
    json!({
        "schema": SCHEMA,
        "institution": "board",
        "version": 1,
        "model": {
            "id": "reserves/1",
            "states": (0..121).map(|a| [a, 100 - a]).collect::<Vec<_>>(),
            "assumptions": ["synthetic integer reserves", "0 <= a <= 120", "a+b=100"],
        },
        "claim": {
            "id": "individual-reserves",
            "predicate": "both_nonnegative",
            "question": "Are both reserves nonnegative?",
            "intended_use": "simulated release",
        },
        "scope": {
            "snapshot": "synthetic-1",
            "units": "reserve-unit",
            "source": "synthetic-oracle",
            "adapter": "reserves/1",
        },
        "checker": CHECKER,
        "observations": [],
        "proof": {"theorem": "total_threshold", "premises": []},
        "policy": {
            "version": "policy/1",
            "actor": "reviewer",
            "roles": {"reviewer": "releaser"},
            "required_role": "releaser",
            "action": "simulate_release",
            "enabled": true,
        },
        "waivers": [],
        "compute_limit": 1000,
    })
}

type Checked<T> = Result<T, String>;

fn fail<T>(message: &str) -> Checked<T> {
    Err(message.to_owned())
}

fn record<'a>(value: &'a Value, fields: &[&str], label: &str) -> Checked<&'a Object> {
    match value.as_object() {
        Some(object)
            if object.len() == fields.len() && fields.iter().all(|key| object.contains_key(*key)) =>
        {
            Ok(object)
        }
        _ => Err(format!("{label} schema")),
    }
}

fn labels<'a>(values: impl IntoIterator<Item = &'a Value>, label: &str) -> Checked<()> {
    for value in values {
        if !value.as_str().is_some_and(|text| !text.is_empty()) {
            return Err(format!("{label} must be nonempty strings"));
        }
    }
    Ok(())
}

fn validate_scope(scope: &Value) -> Checked<()> {
    let scope = record(scope, &["snapshot", "units", "source", "adapter"], "scope")?;
    labels(scope.values(), "scope")
}

fn small_int(value: &Value) -> Option<i64> {
    int(value).and_then(|number| i64::try_from(number).ok())
}

const REQUEST_FIELDS: [&str; 12] = [
    "schema",
    "institution",
    "version",
    "model",
    "claim",
    "scope",
    "checker",
    "observations",
    "proof",
    "policy",
    "waivers",
    "compute_limit",
];

pub fn validate_request(request: &Value) -> Checked<()> {
    let required: BTreeSet<&str> = REQUEST_FIELDS.iter().copied().collect();
    let Some(r) = request.as_object() else {
        return fail("unsupported request schema");
    };
    if r.keys().map(String::as_str).collect::<BTreeSet<_>>() != required || r["schema"] != SCHEMA {
        return fail("unsupported request schema");
    }
    if small_int(&r["version"]).is_none_or(|version| version < 1) || !r["institution"].is_string() {
        return fail("institution/version");
    }
    labels([&r["institution"], &r["checker"]], "institution/checker")?;
    if r["checker"] != CHECKER {
        return fail("unsupported checker");
    }
    if small_int(&r["compute_limit"]).is_none_or(|limit| !(0..=100_000).contains(&limit)) {
        return fail("compute limit");
    }
    let model = record(&r["model"], &["id", "states", "assumptions"], "model")?;
    labels([&model["id"]], "model id")?;
    match model["assumptions"].as_array() {
        Some(assumptions) if !assumptions.is_empty() => labels(assumptions, "assumptions")?,
        _ => return fail("model assumptions required"),
    }
    let Some(states) = model["states"].as_array().filter(|states| states.len() <= 10_000) else {
        return fail("model cap");
    };
    let mut pairs = BTreeSet::new();
    for state in states {
        let pair = state.as_array().filter(|pair| pair.len() == 2).and_then(|pair| {
            let a = small_int(&pair[0]).filter(|n| n.abs() <= 1_000_000)?;
            let b = small_int(&pair[1]).filter(|n| n.abs() <= 1_000_000)?;
            Some((a, b))
        });
        let Some(pair) = pair else {
            return fail("integer reserve pairs required");
        };
        pairs.insert(pair);
    }
    if pairs.len() != states.len() {
        return fail("duplicate states");
    }
    let claim = record(&r["claim"], &["id", "predicate", "question", "intended_use"], "claim")?;
    labels(claim.values(), "claim")?;
    if !["both_nonnegative", "total_threshold"].contains(&claim["predicate"].as_str().unwrap_or_default()) {
        return fail("unregistered predicate");
    }
    validate_scope(&r["scope"])?;
    if r["scope"]["adapter"] != "reserves/1" {
        return fail("unsupported adapter");
    }
    let policy_fields = ["version", "actor", "roles", "required_role", "action", "enabled"];
    let policy = record(&r["policy"], &policy_fields, "policy")?;
    let Some(roles) = policy["roles"].as_object().filter(|_| policy["enabled"].is_boolean()) else {
        return fail("policy");
    };
    let plain: Vec<&Value> = policy
        .iter()
        .filter(|(key, _)| *key != "enabled" && *key != "roles")
        .map(|(_, value)| value)
        .collect();
    if plain.iter().any(|value| !value.is_string()) || roles.values().any(|value| !value.is_string()) {
        return fail("role labels");
    }
    labels(plain, "policy")?;
    let role_keys: Vec<Value> = roles.keys().map(|key| json!(key)).collect();
    labels(role_keys.iter().chain(roles.values()), "roles")?;
    let Some(observations) = r["observations"].as_array().filter(|items| items.len() <= 100) else {
        return fail("observation cap");
    };
    let mut ids = BTreeSet::new();
    for observation in observations {
        let o = record(observation, &["id", "scope", "field", "value", "sha256"], "observation")?;
        validate_scope(&o["scope"])?;
        let Some(id) = o["id"].as_str().filter(|id| !id.is_empty() && !ids.contains(*id)) else {
            return fail("observation schema/duplicate id");
        };
        ids.insert(id.to_owned());
        let mut body = o.clone();
        body.remove("sha256");
        if o["sha256"] != hash(&Value::Object(body)) {
            return fail("observation integrity");
        }
        let field = o["field"].as_str().unwrap_or_default();
        if !["total", "b", "b_nonnegative"].contains(&field) {
            return fail("unsupported observation field");
        }
        let typed = if field == "b_nonnegative" {
            o["value"].is_boolean()
        } else {
            int(&o["value"]).is_some()
        };
        if !typed {
            return fail("observation value type");
        }
    }
    let Some(waivers) = r["waivers"].as_array() else {
        return fail("waivers");
    };
    for waiver in waivers {
        let w = record(waiver, &["obligation", "actor", "reason", "policy_version"], "waiver")?;
        labels(w.values(), "waiver")?;
        let actor_role = w["actor"].as_str().and_then(|actor| roles.get(actor));
        if w["obligation"] != "evidence"
            || w["policy_version"] != policy["version"]
            || actor_role != Some(&policy["required_role"])
        {
            return fail("invalid waiver");
        }
    }
    Ok(())
}

fn predicate(name: &str, (a, b): (i64, i64)) -> bool {
    if name == "both_nonnegative" {
        a >= 0 && b >= 0
    } else {
        a + b >= 100
    }
}

fn run_lean(root: &Path, source: &Path, timeout: Duration) -> io::Result<Output> {
    let mut child = Command::new("lean")
        .arg(format!("+{TOOLCHAIN}"))
        .arg(source)
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let start = Instant::now();
    loop {
        if child.try_wait()?.is_some() {
            return child.wait_with_output();
        }
        if start.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(io::Error::from(io::ErrorKind::TimedOut));
        }
        thread::sleep(Duration::from_millis(10));
    }
}

/// Checks only the repository-owned Lean declarations; never compiles a supplied packet.
/// Successful audits are cached per source digest, as the archived checker did.
pub struct ProofChecker {
    root: PathBuf,
    cache: BTreeMap<String, BTreeMap<String, Vec<String>>>,
}

impl ProofChecker {
    pub fn new(root: &Path) -> Self {
        Self {
            root: root.to_path_buf(),
            cache: BTreeMap::new(),
        }
    }

    pub fn check_proof(&mut self, packet: &Value) -> Value {
        let registered = packet.as_object().is_some_and(|fields| {
            fields.len() == 2
                && fields.get("theorem").and_then(Value::as_str).is_some_and(|name| NAMES.contains(&name))
                && fields.get("premises") == Some(&json!([]))
        });
        if !registered {
            return json!({
                "status": "rejected",
                "reason": "unregistered theorem or additional premises",
                "packet": packet,
            });
        }
        let source = self.root.join(PROOF_SOURCE);
        let bytes = match fs::read(&source) {
            Ok(bytes) => bytes,
            Err(error) => return json!({"status": "not_evaluated", "reason": format!("{:?}", error.kind())}),
        };
        let sha = format!("{:x}", Sha256::digest(&bytes));
        if sha != EXPECTED_SOURCE_SHA256 {
            return json!({
                "status": "rejected",
                "reason": "registered statement source changed; explicit registry update required",
            });
        }
        if !self.cache.contains_key(&sha) {
            let output = match run_lean(&self.root, &source, PROOF_TIMEOUT) {
                Ok(output) => output,
                Err(error) => return json!({"status": "not_evaluated", "reason": format!("{:?}", error.kind())}),
            };
            let (Ok(stdout), Ok(stderr)) = (std::str::from_utf8(&output.stdout), std::str::from_utf8(&output.stderr)) else {
                return json!({"status": "rejected", "reason": "Lean output is not UTF-8"});
            };
            let pattern = Regex::new(
                r"'Institution\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            )
            .expect("axiom pattern");
            let mut audits = BTreeMap::new();
            for found in pattern.captures_iter(stdout) {
                let mut axioms: Vec<String> = found
                    .get(2)
                    .map_or("", |list| list.as_str())
                    .split(',')
                    .map(str::trim)
                    .filter(|axiom| !axiom.is_empty())
                    .map(str::to_owned)
                    .collect();
                axioms.sort();
                audits.insert(found[1].to_owned(), axioms);
            }
            let names: BTreeSet<&str> = audits.keys().map(String::as_str).collect();
            if !output.status.success()
                || names != NAMES.into_iter().collect::<BTreeSet<_>>()
                || audits
                    .values()
                    .flatten()
                    .any(|axiom| !ALLOWED_AXIOMS.contains(&axiom.as_str()))
            {
                return json!({
                    "status": "rejected",
                    "reason": "Lean build or axiom policy",
                    "output": format!("{stdout}{stderr}"),
                });
            }
            self.cache.insert(sha.clone(), audits);
        }
        let theorem = packet["theorem"].as_str().unwrap_or_default();
        json!({
            "status": "checked",
            "theorem": theorem,
            "source_sha256": sha,
            "toolchain": TOOLCHAIN,
            "axioms": self.cache[&sha][theorem],
            "logical_premises": if ["total_threshold", "bit_suffices"].contains(&theorem) {
                json!(["Institution.Domain a b"])
            } else {
                json!([])
            },
            "scope": "repository declaration only; not evidence for a different predicate",
        })
    }
}

fn pairs(request: &Value) -> Vec<(i64, i64)> {
    request["model"]["states"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|state| Some((state[0].as_i64()?, state[1].as_i64()?)))
        .collect()
}

fn evaluate_inner(request: &Value, checker: &mut ProofChecker, result: &mut Object) -> Checked<()> {
    validate_request(request)?;
    let proof = checker.check_proof(&request["proof"]);
    let unavailable = proof["status"] == "not_evaluated";
    result.insert("proof".to_owned(), proof);
    if unavailable {
        return fail("proof_checker_unavailable");
    }
    let states = pairs(request);
    if states.len() as i64 > request["compute_limit"].as_i64().unwrap_or_default() {
        return fail("compute_exhausted");
    }
    let mut rejected = Vec::new();
    let mut accepted = Vec::new();
    for observation in request["observations"].as_array().into_iter().flatten() {
        if observation["scope"] != request["scope"] {
            rejected.push(observation["id"].clone());
        } else {
            accepted.push(observation);
        }
    }
    let claim = request["claim"]["predicate"].as_str().unwrap_or_default();
    let (mut compatible, mut t, mut f) = (Vec::new(), 0, 0);
    let mut witnesses = Object::new();
    for (a, b) in states {
        let agrees = accepted.iter().all(|o| match o["field"].as_str() {
            Some("total") => py_eq(&json!(a + b), &o["value"]),
            Some("b") => py_eq(&json!(b), &o["value"]),
            _ => py_eq(&json!(b >= 0), &o["value"]),
        });
        if agrees {
            compatible.push(json!([a, b]));
            let key = if predicate(claim, (a, b)) { "true" } else { "false" };
            if key == "true" {
                t += 1;
            } else {
                f += 1;
            }
            witnesses.entry(key).or_insert(json!([a, b]));
        }
    }
    let verdict = match (t, f) {
        (0, 0) => "inconsistent_evidence_or_model",
        (t, f) if t > 0 && f > 0 => "underdetermined",
        (t, _) if t > 0 => "supported",
        _ => "refuted",
    };
    let mut state = if t > 0 && f == 0 {
        "discharged"
    } else if t == 0 {
        "failed"
    } else {
        "open"
    };
    if request["waivers"].as_array().is_some_and(|waivers| !waivers.is_empty()) && state == "open" {
        state = "waived";
    }
    let mut obligations = vec![json!({
        "id": "evidence",
        "claim": request["claim"]["id"],
        "state": state,
        "reason": "establish target within admitted model",
        "evidence_needed": "matching discriminating observation",
        "checker": request["checker"],
        "role": request["policy"]["required_role"],
        "scope": request["scope"],
    })];
    if !rejected.is_empty() {
        obligations.push(json!({"id": "scope", "state": "open", "reason": "rejected observation scope"}));
    }
    let policy = &request["policy"];
    let authorized = verdict == "supported"
        && rejected.is_empty()
        && policy["enabled"] == true
        && policy["actor"].as_str().and_then(|actor| policy["roles"].get(actor)) == Some(&policy["required_role"])
        && policy["action"] == "simulate_release";
    result.insert("verdict".to_owned(), json!(verdict));
    result.insert("compatible".to_owned(), json!(compatible));
    result.insert("counts".to_owned(), json!({"true": t, "false": f}));
    result.insert("witnesses".to_owned(), Value::Object(witnesses));
    result.insert("rejected_observations".to_owned(), json!(rejected));
    result.insert("obligations".to_owned(), json!(obligations));
    if authorized {
        result.insert("authorization".to_owned(), json!("authorized_simulation"));
    }
    Ok(())
}

/// Produce a finite receipt. Input errors retain an unevaluated verdict.
pub fn evaluate(request: &Value, checker: &mut ProofChecker) -> Value {
    let mut result = json!({
        "verdict": "not_evaluated",
        "compatible": [],
        "counts": {"true": 0, "false": 0},
        "witnesses": {},
        "failures": [],
        "rejected_observations": [],
        "proof": {"status": "not_evaluated"},
        "authorization": "denied",
        "obligations": [],
    })
    .as_object()
    .cloned()
    .unwrap_or_default();
    if let Err(error) = evaluate_inner(request, checker, &mut result) {
        result.insert("verdict".to_owned(), json!("not_evaluated"));
        result.insert("authorization".to_owned(), json!("denied"));
        result.insert("failures".to_owned(), json!([error]));
    }
    let mut payload = json!({
        "schema": SCHEMA,
        "request_sha256": hash(request),
        "checker": CHECKER,
        "result": Value::Object(result),
    });
    let sha = hash(&payload);
    payload["sha256"] = json!(sha);
    payload
}

/// Independent receipt replay: shares schema validation and the registered
/// Lean checker, not enumeration or verdict code.
pub fn check(request: &Value, receipt: &Value, checker: &mut ProofChecker) -> bool {
    check_inner(request, receipt, checker).unwrap_or(false)
}

fn check_inner(request: &Value, receipt: &Value, checker: &mut ProofChecker) -> Option<bool> {
    let fields = receipt.as_object()?;
    let expected_keys = ["schema", "request_sha256", "checker", "result", "sha256"];
    if fields.len() != expected_keys.len() || !expected_keys.iter().all(|key| fields.contains_key(*key)) {
        return Some(false);
    }
    let mut body = fields.clone();
    body.remove("sha256");
    if fields["sha256"] != hash(&Value::Object(body))
        || fields["schema"] != SCHEMA
        || fields["checker"] != CHECKER
        || fields["request_sha256"] != hash(request)
    {
        return Some(false);
    }
    let v = fields["result"].as_object()?;
    let result_keys = [
        "verdict",
        "compatible",
        "counts",
        "witnesses",
        "failures",
        "rejected_observations",
        "proof",
        "authorization",
        "obligations",
    ];
    if v.len() != result_keys.len() || !result_keys.iter().all(|key| v.contains_key(*key)) {
        return Some(false);
    }
    if !v["counts"].is_object()
        || !v["witnesses"].is_object()
        || !v["proof"].is_object()
        || ["compatible", "failures", "rejected_observations", "obligations"]
            .iter()
            .any(|key| !v[*key].is_array())
    {
        return Some(false);
    }
    let states_seen = v["compatible"].as_array()?.iter().chain(v["witnesses"].as_object()?.values());
    for state in states_seen {
        if !state.as_array().is_some_and(|pair| pair.len() == 2 && pair.iter().all(|n| int(n).is_some())) {
            return Some(false);
        }
    }
    // An unevaluated or error receipt is diagnostic, never an accepted certificate.
    validate_request(request).ok()?;
    let limit = request["compute_limit"].as_i64()?;
    if !v["failures"].as_array()?.is_empty()
        || v["verdict"] == "not_evaluated"
        || pairs(request).len() as i64 > limit
    {
        return Some(false);
    }
    let mut states = pairs(request);
    let mut rejected = Vec::new();
    for o in request["observations"].as_array()? {
        if o["scope"] != request["scope"] {
            rejected.push(o["id"].clone());
            continue;
        }
        let value = &o["value"];
        states.retain(|&(a, b)| match o["field"].as_str() {
            Some("total") => py_eq(&json!(a + b), value),
            Some("b") => py_eq(&json!(b), value),
            _ => py_eq(&json!(b >= 0), value),
        });
    }
    let both = request["claim"]["predicate"] == "both_nonnegative";
    let positive: Vec<_> = states
        .iter()
        .copied()
        .filter(|&(a, b)| if both { a.min(b) >= 0 } else { a + b >= 100 })
        .collect();
    let negative: Vec<_> = states.iter().copied().filter(|state| !positive.contains(state)).collect();
    let expected = if states.is_empty() {
        "inconsistent_evidence_or_model"
    } else if !positive.is_empty() && !negative.is_empty() {
        "underdetermined"
    } else if !positive.is_empty() {
        "supported"
    } else {
        "refuted"
    };
    let listed: Vec<Value> = states.iter().map(|&(a, b)| json!([a, b])).collect();
    if v["verdict"] != expected || v["compatible"] != json!(listed) {
        return Some(false);
    }
    if v["counts"].as_object()?.values().any(|n| int(n).is_none())
        || v["counts"] != json!({"true": positive.len(), "false": negative.len()})
    {
        return Some(false);
    }
    let mut witnesses = Object::new();
    for (key, list) in [("true", &positive), ("false", &negative)] {
        if let Some(&(a, b)) = list.first() {
            witnesses.insert(key.to_owned(), json!([a, b]));
        }
    }
    if v["witnesses"] != Value::Object(witnesses) || v["rejected_observations"] != json!(rejected) {
        return Some(false);
    }
    let proof = checker.check_proof(&request["proof"]);
    if proof["status"] == "not_evaluated" || v["proof"] != proof {
        return Some(false);
    }
    let policy = &request["policy"];
    let authorized = expected == "supported"
        && rejected.is_empty()
        && policy["enabled"] == true
        && policy["actor"].as_str().and_then(|actor| policy["roles"].get(actor)) == Some(&policy["required_role"])
        && policy["action"] == "simulate_release";
    if v["authorization"] != if authorized { "authorized_simulation" } else { "denied" } {
        return Some(false);
    }
    let waived = request["waivers"].as_array().is_some_and(|waivers| !waivers.is_empty());
    let state = match expected {
        "supported" => "discharged",
        "refuted" | "inconsistent_evidence_or_model" => "failed",
        _ if waived => "waived",
        _ => "open",
    };
    let mut obligations = vec![json!({
        "id": "evidence",
        "claim": request["claim"]["id"],
        "state": state,
        "reason": "establish target within admitted model",
        "evidence_needed": "matching discriminating observation",
        "checker": CHECKER,
        "role": policy["required_role"],
        "scope": request["scope"],
    })];
    if !rejected.is_empty() {
        obligations.push(json!({"id": "scope", "state": "open", "reason": "rejected observation scope"}));
    }
    Some(v["obligations"] == json!(obligations))
}
