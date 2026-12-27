//! Fixtures for the synthetic reserve ledger. The proof registry, finite
//! evidence evaluator and simulated release policy consume distinct inputs.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs, io,
    path::Path,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

const TOOLCHAIN: &str = "leanprover/lean4:v4.33.0";
const SOURCE_HASH: &str = "a69a8eb9caa12a5426d9c1c824d352c1d2c5f663d166cb1bd9796c31fe45f291";
const REGISTERED: [&str; 8] = [
    "witness_states",
    "ambiguity",
    "total_threshold",
    "no_total_readout",
    "bit_suffices",
    "transmission_no_promotion",
    "revision_no_promotion",
    "authorization_requires_both",
];

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Scope {
    pub source: String,
    pub snapshot: String,
    pub units: String,
    pub adapter: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Field {
    Total,
    ReserveB,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservationBody {
    pub id: String,
    pub scope: Scope,
    pub field: Field,
    pub value: i64,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    pub body: ObservationBody,
    pub sha256: String,
}

impl Observation {
    pub fn seal(body: ObservationBody) -> Self {
        let sha256 = hash(&serde_json::to_vec(&body).expect("observation serialization"));
        Self { body, sha256 }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofRequest {
    pub theorem: String,
    pub premises: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub scope: Scope,
    pub observations: Vec<Observation>,
    pub proof: ProofRequest,
    pub actor: String,
    pub compute_limit: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofStatus {
    Checked,
    Rejected,
    NotEvaluated,
}

#[derive(Debug, Serialize)]
pub struct ProofResult {
    pub status: ProofStatus,
    pub reason: &'static str,
    pub theorem: String,
    pub statement: Option<&'static str>,
    pub source_sha256: Option<String>,
    pub toolchain: &'static str,
    pub axioms: Vec<String>,
    pub submitted_premises: Vec<String>,
    pub registered_premises: Vec<&'static str>,
}

/// Compile only the pinned repository source. The request selects a declaration
/// and never supplies executable Lean code or an accepted status.
pub fn check_proof(request: &ProofRequest, root: &Path, timeout: Duration) -> ProofResult {
    let registered = request.theorem == "total_threshold";
    let mut result = ProofResult {
        status: ProofStatus::Rejected,
        reason: "unregistered theorem or added premise",
        theorem: request.theorem.clone(),
        statement: registered.then_some("Institution.Domain a b → 100 ≤ a + b"),
        source_sha256: None,
        toolchain: TOOLCHAIN,
        axioms: Vec::new(),
        submitted_premises: request.premises.clone(),
        registered_premises: registered
            .then_some("Institution.Domain a b")
            .into_iter()
            .collect(),
    };
    // The CLI's fixture asks only for the total theorem. The audit still checks
    // the entire registered declaration set compiled from the pinned source.
    if !registered || !request.premises.is_empty() {
        return result;
    }
    let source = root.join("fm/lean/CognitiveWarfare/Source/Institution.lean");
    let Ok(bytes) = fs::read(&source) else {
        result.status = ProofStatus::NotEvaluated;
        result.reason = "proof source unavailable";
        return result;
    };
    let digest = hash(&bytes.replace_crlf());
    if digest != SOURCE_HASH {
        result.reason = "registered source changed";
        return result;
    }
    result.source_sha256 = Some(digest);
    let output = run_lean(root, &source, timeout);
    let Ok(output) = output else {
        result.status = ProofStatus::NotEvaluated;
        result.reason = "proof process unavailable or timed out";
        return result;
    };
    if output.status.code().is_none_or(|code| code < 0) {
        result.status = ProofStatus::NotEvaluated;
        result.reason = "proof process terminated abnormally";
        return result;
    }
    result.reason = "Lean build, declaration inventory or axiom audit failed";
    if !output.status.success() || fs::read(&source).ok().as_deref() != Some(bytes.as_slice()) {
        return result;
    }
    let text = String::from_utf8_lossy(&output.stdout);
    let mut names = std::collections::BTreeSet::new();
    let mut checked_axioms = Vec::new();
    for line in text.lines() {
        let Some((name, rest)) = line
            .strip_prefix("'Institution.")
            .and_then(|line| line.split_once("' "))
        else {
            return result;
        };
        if !REGISTERED.contains(&name) || !names.insert(name) {
            return result;
        }
        let axioms: Vec<_> = if rest == "does not depend on any axioms" {
            Vec::new()
        } else if let Some(list) = rest
            .strip_prefix("depends on axioms: [")
            .and_then(|s| s.strip_suffix(']'))
        {
            list.split(", ").collect()
        } else {
            return result;
        };
        if axioms
            .iter()
            .any(|axiom| !["propext", "Quot.sound"].contains(axiom))
        {
            return result;
        }
        if name == request.theorem {
            checked_axioms = axioms.into_iter().map(str::to_owned).collect();
        }
    }
    if names.len() == REGISTERED.len() {
        result.status = ProofStatus::Checked;
        result.reason = "pinned declaration checked";
        result.axioms = checked_axioms;
    }
    result
}

fn run_lean(root: &Path, source: &Path, timeout: Duration) -> io::Result<std::process::Output> {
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

trait CanonicalSource {
    fn replace_crlf(&self) -> Vec<u8>;
}

impl CanonicalSource for [u8] {
    fn replace_crlf(&self) -> Vec<u8> {
        self.iter()
            .copied()
            .enumerate()
            .filter_map(|(i, b)| (b != b'\r' || self.get(i + 1) != Some(&b'\n')).then_some(b))
            .collect()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Supported,
    Refuted,
    Underdetermined,
    Inconsistent,
    NotEvaluated,
}

#[derive(Debug, Serialize)]
pub struct Evaluation {
    pub verdict: Verdict,
    pub compatible: usize,
    pub satisfying: usize,
    pub falsifying: usize,
    pub positive: Option<[i64; 2]>,
    pub negative: Option<[i64; 2]>,
}

#[derive(Debug, Serialize)]
pub struct Obligation {
    pub claim: &'static str,
    pub record: Option<String>,
    pub state: &'static str,
    pub reason: &'static str,
    pub needed: &'static str,
    pub checker: &'static str,
    pub responsible_role: &'static str,
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub claim: &'static str,
    pub predicate: &'static str,
    pub question: &'static str,
    pub model: &'static str,
    pub assumptions: [&'static str; 3],
    pub scope: Scope,
    pub proof: ProofResult,
    pub evaluation: Evaluation,
    pub obligations: Vec<Obligation>,
    pub action: &'static str,
    pub policy: &'static str,
    pub required_role: &'static str,
    pub actor: String,
    pub authorized: bool,
}

fn note(
    record: Option<String>,
    state: &'static str,
    reason: &'static str,
    needed: &'static str,
) -> Obligation {
    Obligation {
        claim: "individual-reserves",
        record,
        state,
        reason,
        needed,
        checker: "reserve-enumerator/1",
        responsible_role: "evidence-reviewer",
    }
}

pub fn evaluate(request: &Request, proof: ProofResult) -> Report {
    let scope = &request.scope;
    let usable = scope.source == "synthetic-oracle"
        && scope.units == "reserve-unit"
        && scope.adapter == "reserves/1"
        && !scope.snapshot.trim().is_empty();
    let mut obligations = Vec::new();
    let mut observations = Vec::new();
    for obs in &request.observations {
        let body = &obs.body;
        let (state, reason, needed) = if Observation::seal(body.clone()).sha256 != obs.sha256 {
            (
                "failed",
                "observation integrity",
                "reseal independently acquired evidence",
            )
        } else if body.id.trim().is_empty()
            || body.scope.source != scope.source
            || body.scope.units != scope.units
            || body.scope.adapter != scope.adapter
        {
            (
                "failed",
                "scope or schema mismatch",
                "matching source, units, and adapter",
            )
        } else if body.scope.snapshot != scope.snapshot {
            (
                "open",
                "observation is from another snapshot",
                "same-snapshot observation",
            )
        } else {
            observations.push(body);
            continue;
        };
        obligations.push(note(Some(body.id.clone()), state, reason, needed));
    }
    if !request.proof.premises.is_empty() {
        obligations.push(note(
            None,
            "open",
            "submitted proof premises are unestablished",
            "independent evidence for each new premise",
        ));
    }
    let mut eval = Evaluation {
        verdict: Verdict::NotEvaluated,
        compatible: 0,
        satisfying: 0,
        falsifying: 0,
        positive: None,
        negative: None,
    };
    if usable && request.compute_limit >= 121 {
        for a in 0..=120 {
            let b = 100 - a;
            if !observations.iter().all(|o| {
                o.value
                    == match o.field {
                        Field::Total => a + b,
                        Field::ReserveB => b,
                    }
            }) {
                continue;
            }
            eval.compatible += 1;
            if b >= 0 {
                eval.satisfying += 1;
                eval.positive.get_or_insert([a, b]);
            } else {
                eval.falsifying += 1;
                eval.negative.get_or_insert([a, b]);
            }
        }
        eval.verdict = match (eval.positive, eval.negative) {
            (Some(_), None) => Verdict::Supported,
            (None, Some(_)) => Verdict::Refuted,
            (Some(_), Some(_)) => Verdict::Underdetermined,
            (None, None) => Verdict::Inconsistent,
        };
    }
    match eval.verdict {
        Verdict::Underdetermined => obligations.push(note(
            None,
            "open",
            "opposite target answers in one observation fibre",
            "same-snapshot sign of reserve B",
        )),
        Verdict::Inconsistent => obligations.push(note(
            None,
            "failed",
            "no compatible state",
            "reconcile conflicting observations or revise the model",
        )),
        Verdict::NotEvaluated => obligations.push(note(
            None,
            "open",
            "unsupported scope or finite checker budget",
            "valid scope and budget for all 121 states",
        )),
        Verdict::Supported | Verdict::Refuted => obligations.push(note(
            None,
            "discharged",
            "all compatible states have one target answer",
            "same-snapshot reserve evidence",
        )),
    };
    let authorized = eval.verdict == Verdict::Supported
        && request.actor == "reviewer"
        && !obligations.iter().any(|o| o.state == "failed");
    Report {
        claim: "individual-reserves",
        predicate: "a >= 0 and b >= 0",
        question: "Are both reserves nonnegative?",
        model: "reserves/1",
        assumptions: ["integer reserves", "0 <= a <= 120", "b = 100 - a"],
        scope: scope.clone(),
        proof,
        evaluation: eval,
        obligations,
        actor: request.actor.clone(),
        action: "simulate_release",
        policy: "local-test-policy/1",
        required_role: "releaser",
        authorized,
    }
}

#[derive(Debug, Serialize)]
pub struct Receipt {
    pub schema: &'static str,
    pub input_sha256: String,
    pub output_sha256: String,
    pub report: Report,
}

impl Receipt {
    pub fn matches_replay(&self, prior: &serde_json::Value) -> Result<bool, serde_json::Error> {
        Ok(&serde_json::to_value(self)? == prior)
    }
}

/// Reproduce the receipt for the supplied request bytes, including the Lean proof check.
pub fn evaluate_request(
    input: &[u8],
    root: &Path,
    timeout: Duration,
) -> Result<Receipt, serde_json::Error> {
    let request: Request = serde_json::from_slice(input)?;
    let proof = check_proof(&request.proof, root, timeout);
    Ok(receipt(input, evaluate(&request, proof)))
}

pub fn receipt(input: &[u8], report: Report) -> Receipt {
    let output_sha256 = hash(&serde_json::to_vec(&report).expect("report serialization"));
    Receipt {
        schema: "reserve-obligations-receipt/1",
        input_sha256: hash(input),
        output_sha256,
        report,
    }
}
