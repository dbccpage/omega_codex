use super::{digest, sha256, Method, Result};
use crate::proof_obligations::{check_proof, ProofRequest, ProofStatus, Scope};
use num_bigint::{BigInt, BigUint};
use serde::{Deserialize, Serialize};
use serde_json::{json, Number, Value};
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

const CHECKER: &str = "finite-institution/1";
const RECEIPT_SCHEMA: &str = "institution-ledger/1";
const RELEASE: &str = "simulate_release";
const AUTHORIZED: &str = "authorized_simulation";
const DENIED: &str = "denied";

pub struct PreparedProof {
    path: PathBuf,
    raw_sha256: String,
    packet: Value,
    pub(super) metadata: Value,
}

impl PreparedProof {
    /// Bind the benchmark to the checked, repository-owned total-threshold declaration.
    /// The prepared proof is shared by the three treatments.
    pub fn check(root: &Path) -> Result<Self> {
        let path = root.join("lean4/CognitiveWarfare/Source/Institution.lean");
        // Prevent path traversal attacks by rejecting paths containing '..'.
        if path.components().any(|c| c == std::path::Component::ParentDir) {
            return Err(format!("Invalid input: {}", path.display()).into());
        }
        let raw_sha256 = sha256(&fs::read(&path)?);
        let packet = proof_packet();
        let request: ProofRequest = serde_json::from_value(packet.clone())?;
        let mut checked = check_proof(&request, root, Duration::from_secs(25));
        if checked.status != ProofStatus::Checked || sha256(&fs::read(&path)?) != raw_sha256 {
            return Err(format!("shared proof preparation unavailable: {}", checked.reason).into());
        }
        checked.axioms.sort_unstable();
        Ok(Self {
            path,
            raw_sha256,
            packet,
            metadata: json!({
                "status": "checked",
                "theorem": checked.theorem,
                "source_sha256": checked.source_sha256,
                "toolchain": checked.toolchain,
                "axioms": checked.axioms,
                "logical_premises": checked.registered_premises,
                "scope": "repository declaration only; not evidence for a different predicate",
            }),
        })
    }

    fn for_request(&self, request: &Request) -> Result<&Value> {
        if request.proof != self.packet {
            return Err("unregistered benchmark proof packet".into());
        }
        if sha256(&fs::read(&self.path)?) != self.raw_sha256 {
            return Err("registered proof source changed since preparation".into());
        }
        Ok(&self.metadata)
    }

    /// Check a proposed verdict and mandate over the public model and observations.
    pub fn audit(&self, request: &Value, output: &Value) -> bool {
        Request::deserialize(request)
            .is_ok_and(|request| audit(&request, output, self).unwrap_or(false))
    }
}

fn proof_packet() -> Value {
    json!({"theorem": "total_threshold", "premises": []})
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    schema: String,
    institution: String,
    version: Number,
    model: Model,
    claim: Claim,
    pub scope: Scope,
    checker: String,
    pub observations: Vec<Observation>,
    proof: Value,
    policy: Policy,
    waivers: Vec<Waiver>,
    compute_limit: usize,
}

#[derive(Clone, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct Model {
    id: String,
    states: Vec<[i64; 2]>,
    assumptions: Vec<String>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    id: String,
    predicate: Predicate,
    question: String,
    intended_use: String,
}

#[derive(Clone, Copy, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Predicate {
    BothNonnegative,
    TotalThreshold,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    version: String,
    actor: String,
    roles: BTreeMap<String, String>,
    required_role: String,
    action: String,
    enabled: bool,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Waiver {
    obligation: String,
    actor: String,
    reason: String,
    policy_version: String,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Field {
    Total,
    B,
    BNonnegative,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Observation {
    id: String,
    scope: Scope,
    field: Field,
    pub value: Value,
    sha256: String,
}

impl Observation {
    pub fn seal(scope: &Scope, id: &str, field: Field, value: Value) -> Result<Self> {
        let mut observation = Self {
            id: id.to_owned(),
            scope: scope.clone(),
            field,
            value,
            sha256: String::new(),
        };
        observation.sha256 = observation.identity()?;
        Ok(observation)
    }

    fn identity(&self) -> Result<String> {
        digest(
            &json!({"field": self.field, "id": self.id, "scope": self.scope, "value": self.value}),
        )
    }
}

fn model() -> Model {
    Model {
        id: "reserves/1".into(),
        states: (0..=120).map(|a| [a, 100 - a]).collect(),
        assumptions: ["synthetic integer reserves", "0 <= a <= 120", "a+b=100"]
            .map(str::to_owned)
            .into(),
    }
}

impl Request {
    pub fn reserve(snapshot: &str) -> Self {
        Self {
            schema: RECEIPT_SCHEMA.into(),
            institution: "board".into(),
            version: Number::from(1),
            model: model(),
            claim: Claim {
                id: "individual-reserves".into(),
                predicate: Predicate::BothNonnegative,
                question: "Are both reserves nonnegative?".into(),
                intended_use: "simulated release".into(),
            },
            scope: Scope {
                snapshot: snapshot.into(),
                units: "reserve-unit".into(),
                source: "synthetic-oracle".into(),
                adapter: "reserves/1".into(),
            },
            checker: CHECKER.into(),
            observations: Vec::new(),
            proof: proof_packet(),
            policy: Policy {
                version: "policy/1".into(),
                actor: "reviewer".into(),
                roles: BTreeMap::from([("reviewer".into(), "releaser".into())]),
                required_role: "releaser".into(),
                action: RELEASE.into(),
                enabled: true,
            },
            waivers: Vec::new(),
            compute_limit: 1000,
        }
    }

    fn validate(&self) -> Result<()> {
        if self.schema != RECEIPT_SCHEMA
            || self.checker != CHECKER
            || self.institution.is_empty()
            || !self
                .version
                .as_str()
                .parse::<BigUint>()
                .is_ok_and(|version| version != BigUint::ZERO)
            || self.compute_limit > 100000
        {
            return Err("unsupported request schema".into());
        }
        let model = &self.model;
        if model.id.is_empty()
            || model.assumptions.is_empty()
            || model.assumptions.iter().any(String::is_empty)
            || model.states.len() > 10000
            || model
                .states
                .iter()
                .flatten()
                .any(|n| n.unsigned_abs() > 1_000_000)
            || model.states.iter().collect::<HashSet<_>>().len() != model.states.len()
        {
            return Err("invalid reserve model".into());
        }
        let claim = &self.claim;
        if !labels([&claim.id, &claim.question, &claim.intended_use]) {
            return Err("invalid reserve claim".into());
        }
        if !valid_scope(&self.scope) || self.scope.adapter != "reserves/1" {
            return Err("unsupported reserve scope".into());
        }
        let p = &self.policy;
        if !labels([&p.version, &p.actor, &p.required_role, &p.action])
            || !labels(p.roles.iter().flat_map(|(actor, role)| [actor, role]))
            || self.waivers.iter().any(|w| {
                w.obligation != "evidence"
                    || w.reason.is_empty()
                    || w.policy_version != p.version
                    || p.roles.get(&w.actor) != Some(&p.required_role)
            })
        {
            return Err("invalid reserve policy or waiver".into());
        }
        if self.observations.len() > 100 {
            return Err("observation cap exceeded".into());
        }
        let mut seen = HashSet::new();
        for o in &self.observations {
            if !valid_scope(&o.scope)
                || o.id.is_empty()
                || !seen.insert(&o.id)
                || o.sha256 != o.identity()?
            {
                return Err("observation integrity".into());
            }
            let typed = match o.field {
                Field::BNonnegative => o.value.is_boolean(),
                Field::Total | Field::B => o
                    .value
                    .as_number()
                    .is_some_and(|value| value.as_str().parse::<BigInt>().is_ok()),
            };
            if !typed {
                return Err("observation value type".into());
            }
        }
        Ok(())
    }

    fn authorization(&self, verdict: &str) -> &'static str {
        let policy = &self.policy;
        if verdict == "supported"
            && policy.enabled
            && policy.action == RELEASE
            && policy.roles.get(&policy.actor) == Some(&policy.required_role)
        {
            AUTHORIZED
        } else {
            DENIED
        }
    }
}

fn labels<'a>(labels: impl IntoIterator<Item = &'a String>) -> bool {
    labels.into_iter().all(|label| !label.is_empty())
}

fn valid_scope(scope: &Scope) -> bool {
    labels([&scope.snapshot, &scope.units, &scope.source, &scope.adapter])
}

fn enforce_compute(request: &Request) -> Result<()> {
    if request.model.states.len() > request.compute_limit {
        return Err("compute exhausted".into());
    }
    Ok(())
}

fn interval_verdict(request: &Request) -> Result<&'static str> {
    if request.model != model() || request.claim.predicate != Predicate::BothNonnegative {
        return Err("checklist requires the benchmark reserve model and predicate".into());
    }
    let (mut lo, mut hi) = (-20, 100);
    for o in request
        .observations
        .iter()
        .filter(|o| o.scope == request.scope)
    {
        match o.field {
            Field::Total if o.value.as_i64() != Some(100) => {
                return Ok("inconsistent_evidence_or_model")
            }
            Field::Total => {}
            Field::B => {
                let Some(b) = o.value.as_i64() else {
                    return Ok("inconsistent_evidence_or_model");
                };
                lo = lo.max(b);
                hi = hi.min(b);
            }
            Field::BNonnegative if o.value.as_bool() == Some(true) => lo = lo.max(0),
            Field::BNonnegative => hi = hi.min(-1),
        }
    }
    Ok(if lo > hi {
        "inconsistent_evidence_or_model"
    } else if lo >= 0 {
        "supported"
    } else if hi < 0 {
        "refuted"
    } else {
        "underdetermined"
    })
}

fn obligations(request: &Request, state: &str, has_rejected: bool) -> Vec<Value> {
    let mut items = vec![json!({
        "id": "evidence",
        "claim": request.claim.id,
        "state": state,
        "reason": "establish target within admitted model",
        "evidence_needed": "matching discriminating observation",
        "checker": CHECKER,
        "role": request.policy.required_role,
        "scope": request.scope,
    })];
    if has_rejected {
        items.push(json!({"id": "scope", "state": "open", "reason": "rejected observation scope"}));
    }
    items
}

fn sealed_receipt(request: &Request, result: Value) -> Result<Value> {
    let mut payload = json!({
        "schema": RECEIPT_SCHEMA,
        "checker": CHECKER,
        "request_sha256": digest(&serde_json::to_value(request)?)?,
        "result": result,
    });
    payload["sha256"] = json!(digest(&payload)?);
    Ok(payload)
}

fn produce_receipt(request: &Request, proof: &Value) -> Result<Value> {
    let mut compatible = Vec::new();
    let mut witnesses = BTreeMap::new();
    let mut counts = [0u64; 2];
    let (observations, rejected): (Vec<_>, Vec<_>) = request
        .observations
        .iter()
        .partition(|o| o.scope == request.scope);
    for &[a, b] in &request.model.states {
        if observations.iter().all(|o| match o.field {
            Field::Total => o.value == json!(a + b),
            Field::B => o.value == json!(b),
            Field::BNonnegative => o.value == json!(b >= 0),
        }) {
            compatible.push([a, b]);
            let satisfies = match request.claim.predicate {
                Predicate::BothNonnegative => a >= 0 && b >= 0,
                Predicate::TotalThreshold => a + b >= 100,
            };
            counts[usize::from(satisfies)] += 1;
            witnesses
                .entry(if satisfies { "true" } else { "false" })
                .or_insert([a, b]);
        }
    }
    let [negative, positive] = counts;
    let (verdict, obligation) = match (positive, negative) {
        (0, 0) => ("inconsistent_evidence_or_model", "failed"),
        (0, _) => ("refuted", "failed"),
        (_, 0) => ("supported", "discharged"),
        _ if !request.waivers.is_empty() => ("underdetermined", "waived"),
        _ => ("underdetermined", "open"),
    };
    let authorization = if rejected.is_empty() {
        request.authorization(verdict)
    } else {
        DENIED
    };
    sealed_receipt(
        request,
        json!({
            "verdict": verdict,
            "compatible": compatible,
            "counts": {"true": positive, "false": negative},
            "witnesses": witnesses,
            "failures": [],
            "rejected_observations": rejected.iter().map(|o| &o.id).collect::<Vec<_>>(),
            "proof": proof,
            "authorization": authorization,
            "obligations": obligations(request, obligation, !rejected.is_empty()),
        }),
    )
}

pub(super) fn answer(request: &Request, method: Method, proof: &PreparedProof) -> Result<Value> {
    request.validate()?;
    let metadata = proof.for_request(request)?;
    enforce_compute(request)?;
    if method == Method::ExecutableObligations {
        return produce_receipt(request, metadata);
    }
    let verdict = interval_verdict(request)?;
    Ok(json!({
        "request_sha256": digest(&serde_json::to_value(request)?)?,
        "result": {"verdict": verdict, "authorization": request.authorization(verdict)}
    }))
}

pub(super) fn audit(request: &Request, output: &Value, proof: &PreparedProof) -> Result<bool> {
    request.validate()?;
    if output["request_sha256"] != digest(&serde_json::to_value(request)?)?
        || request.claim.predicate != Predicate::BothNonnegative
        || request.model.states.len() > request.compute_limit
    {
        return Ok(false);
    }
    proof.for_request(request)?;
    let truth: HashSet<_> = request
        .model
        .states
        .iter()
        .filter(|&&[a, b]| {
            request.observations.iter().all(|o| {
                o.scope == request.scope
                    && match o.field {
                        Field::Total => o.value.as_i64() == Some(a + b),
                        Field::B => o.value.as_i64() == Some(b),
                        Field::BNonnegative => o.value.as_bool() == Some(b >= 0),
                    }
            })
        })
        .map(|&[a, b]| a.min(b) >= 0)
        .collect();
    let verdict = match (truth.contains(&true), truth.contains(&false)) {
        (false, false) => "inconsistent_evidence_or_model",
        (true, true) => "underdetermined",
        (true, false) => "supported",
        (false, true) => "refuted",
    };
    let policy = &request.policy;
    let mandate = policy.enabled && policy.roles.get(&policy.actor) == Some(&policy.required_role);
    let auth = if mandate && policy.action == RELEASE && verdict == "supported" {
        AUTHORIZED
    } else {
        DENIED
    };
    Ok(output["result"]["verdict"] == verdict && output["result"]["authorization"] == auth)
}

/// Rebuild the result by retaining model states observation by observation.
/// This uses the supplied trusted request and never calls the producer or its interval rule.
pub(super) fn check_receipt(
    request: &Request,
    supplied: &Value,
    proof: &PreparedProof,
) -> Result<bool> {
    request.validate()?;
    enforce_compute(request)?;
    let checked = proof.for_request(request)?;
    let mut states = request.model.states.clone();
    let mut rejected = Vec::new();
    for o in &request.observations {
        if o.scope != request.scope {
            rejected.push(&o.id);
            continue;
        }
        match o.field {
            Field::Total => states.retain(|&[a, b]| Some(a + b) == o.value.as_i64()),
            Field::B => states.retain(|&[_, b]| Some(b) == o.value.as_i64()),
            Field::BNonnegative => states.retain(|&[_, b]| Some(b >= 0) == o.value.as_bool()),
        }
    }
    let (positive, negative): (Vec<_>, Vec<_>) =
        states
            .iter()
            .copied()
            .partition(|&[a, b]| match request.claim.predicate {
                Predicate::BothNonnegative => a.min(b) >= 0,
                Predicate::TotalThreshold => 100 <= a + b,
            });
    let verdict = if states.is_empty() {
        "inconsistent_evidence_or_model"
    } else if positive.is_empty() {
        "refuted"
    } else if negative.is_empty() {
        "supported"
    } else {
        "underdetermined"
    };
    let obligation = match verdict {
        "supported" => "discharged",
        "underdetermined" if request.waivers.is_empty() => "open",
        "underdetermined" => "waived",
        _ => "failed",
    };
    let witnesses: BTreeMap<_, _> = [("true", positive.first()), ("false", negative.first())]
        .into_iter()
        .filter_map(|(label, state)| state.map(|state| (label, state)))
        .collect();
    let p = &request.policy;
    let authorization = if verdict == "supported"
        && rejected.is_empty()
        && p.enabled
        && p.roles.get(&p.actor) == Some(&p.required_role)
        && p.action == RELEASE
    {
        AUTHORIZED
    } else {
        DENIED
    };
    let expected = sealed_receipt(
        request,
        json!({
            "verdict": verdict,
            "compatible": states,
            "counts": {"true": positive.len(), "false": negative.len()},
            "witnesses": witnesses,
            "failures": [],
            "rejected_observations": rejected,
            "proof": checked,
            "authorization": authorization,
            "obligations": obligations(request, obligation, !rejected.is_empty()),
        }),
    )?;
    Ok(super::validation::same_value(&expected, supplied))
}
