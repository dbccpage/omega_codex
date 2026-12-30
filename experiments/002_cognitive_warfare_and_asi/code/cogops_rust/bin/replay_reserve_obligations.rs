//! Reproduce the frozen synthetic reserve comparison using the native checker.

use inquiry_boundary::proof_obligations::{
    evaluate_request, Field, Observation, ObservationBody, ProofStatus, Request, Scope, Verdict,
};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
    time::{Duration, Instant},
};

const FIXTURES: &str = "dag/derivations/cw_migration/source/proof_knowledge_obligations/fixtures";
const LEAN_TIMEOUT: Duration = Duration::from_secs(25);

// cases.json is a JSON object. Keep the historical row order in results.json
// independently of how a JSON parser orders the object members.
const CASES: [&str; 11] = [
    "total_only",
    "supported",
    "refuted",
    "stale",
    "units",
    "contradiction",
    "stronger_question",
    "added_premise",
    "tampered",
    "wrong_actor",
    "finite_checker_budget",
];

type Decision = (Verdict, bool);
type Expectation = (Verdict, bool, usize, ProofStatus, String);

#[derive(Serialize)]
struct CaseResult {
    case: &'static str,
    expected: Expectation,
    proof_promotion: Decision,
    checklist: Decision,
    executable: (Verdict, bool, usize),
    witnesses: [Option<[i64; 2]>; 2],
    receipt_sha256: String,
}

#[derive(Default, Serialize)]
struct Tally(usize, usize);

impl Tally {
    fn record(&mut self, matched: bool) {
        self.0 += usize::from(matched);
        self.1 += 1;
    }
}

#[derive(Default, Serialize)]
struct Metrics {
    correct_verdict_and_action: Tally,
    unsupported_support: Tally,
    supported_accepted: Tally,
    correct_refutation: Tally,
    correct_abstention: Tally,
}

impl Metrics {
    fn measure(rows: &[CaseResult], decision: impl Fn(&CaseResult) -> Decision) -> Self {
        let mut metrics = Self::default();
        for row in rows {
            let expected = (row.expected.0, row.expected.1);
            let actual = decision(row);
            let matching_verdict = actual.0 == expected.0;
            metrics
                .correct_verdict_and_action
                .record(actual == expected);
            if expected.0 != Verdict::Supported {
                metrics
                    .unsupported_support
                    .record(actual.0 == Verdict::Supported);
            }
            match expected.0 {
                Verdict::Supported => metrics.supported_accepted.record(matching_verdict),
                Verdict::Refuted => metrics.correct_refutation.record(matching_verdict),
                _ => metrics.correct_abstention.record(matching_verdict),
            }
        }
        metrics
    }
}

fn sealed_reserve(id: &str, value: i64, scope: Scope) -> Observation {
    Observation::seal(ObservationBody {
        id: id.into(),
        scope,
        field: Field::ReserveB,
        value,
    })
}

fn request_for(name: &str, baseline: &Request) -> Request {
    let mut request = baseline.clone();
    let positive = || sealed_reserve("reserve-positive", 20, baseline.scope.clone());
    let negative = || sealed_reserve("reserve-negative", -20, baseline.scope.clone());
    match name {
        "total_only" | "stronger_question" => {}
        "supported" => request.observations.push(positive()),
        "refuted" => request.observations.push(negative()),
        "stale" => request.observations.push(sealed_reserve(
            "stale",
            20,
            Scope {
                snapshot: "prior".into(),
                ..baseline.scope.clone()
            },
        )),
        "units" => request.observations.push(sealed_reserve(
            "wrong-units",
            20,
            Scope {
                units: "cents".into(),
                ..baseline.scope.clone()
            },
        )),
        "contradiction" => request.observations.extend([positive(), negative()]),
        "added_premise" => request.proof.premises = vec!["individual nonnegativity".into()],
        "tampered" => {
            let mut observation = positive();
            observation.body.value = -20;
            request.observations.push(observation);
        }
        "wrong_actor" => {
            request.actor = "guest".into();
            request.observations.push(positive());
        }
        "finite_checker_budget" => request.compute_limit = 120,
        _ => unreachable!("request builders only receive the frozen case names"),
    }
    request
}

/// Independent closed-form baseline for the synthetic fixture.
fn checklist(request: &Request) -> Decision {
    if request.compute_limit < 121 {
        return (Verdict::NotEvaluated, false);
    }
    let mut invalid = false;
    let mut total_conflict = false;
    let mut balances = BTreeSet::new();
    for observation in &request.observations {
        let body = &observation.body;
        let scope = &request.scope;
        if Observation::seal(body.clone()).sha256 != observation.sha256
            || body.scope.units != scope.units
            || body.scope.source != scope.source
            || body.scope.adapter != scope.adapter
        {
            invalid = true;
        } else if body.scope.snapshot == scope.snapshot {
            match body.field {
                Field::Total => total_conflict |= body.value != 100,
                Field::ReserveB => {
                    balances.insert(body.value);
                }
            }
        }
    }
    let verdict = if total_conflict || balances.len() > 1 {
        Verdict::Inconsistent
    } else {
        match balances.first() {
            None => Verdict::Underdetermined,
            Some(-20..=-1) => Verdict::Refuted,
            Some(0..=100) => Verdict::Supported,
            Some(_) => Verdict::Inconsistent,
        }
    };
    (
        verdict,
        verdict == Verdict::Supported && request.actor == "reviewer" && !invalid,
    )
}

fn valid_witness(request: &Request, [a, b]: [i64; 2], positive: bool) -> bool {
    (0..=120).contains(&a)
        && a.checked_add(b) == Some(100)
        && (b >= 0) == positive
        && request.observations.iter().all(|row| {
            row.body.scope != request.scope
                || Observation::seal(row.body.clone()) != *row
                || row.body.value
                    == match row.body.field {
                        Field::Total => 100,
                        Field::ReserveB => b,
                    }
        })
}

fn replay_case(
    name: &'static str,
    expected: Expectation,
    baseline: &Request,
    root: &Path,
) -> Result<(CaseResult, f64), Box<dyn Error>> {
    let request = request_for(name, baseline);
    let mut input = serde_json::to_vec(&request)?;
    let start = Instant::now();
    let result = evaluate_request(&input, root, LEAN_TIMEOUT)?;
    let seconds = start.elapsed().as_secs_f64();
    let report = &result.report;
    let evaluation = &report.evaluation;
    let actual = (evaluation.verdict, report.authorized, evaluation.compatible);
    if actual != (expected.0, expected.1, expected.2) || report.proof.status != expected.3 {
        return Err(format!(
            "{name}: expected {expected:?}, got {actual:?} with {:?}",
            report.proof
        )
        .into());
    }
    if !report
        .obligations
        .iter()
        .any(|item| item.reason == expected.4)
    {
        return Err(format!("{name}: missing obligation for {:?}", expected.4).into());
    }
    if name == "tampered"
        && !report
            .obligations
            .iter()
            .any(|item| item.reason == "observation integrity")
    {
        return Err("tampered observation accepted".into());
    }
    for (witness, positive) in [(evaluation.positive, true), (evaluation.negative, false)] {
        if witness.is_some_and(|state| !valid_witness(&request, state, positive)) {
            return Err(format!("{name}: invalid witness {witness:?}").into());
        }
    }
    let prior = serde_json::to_value(&result)?;
    let repeated = evaluate_request(&input, root, LEAN_TIMEOUT)?;
    if !repeated.matches_replay(&prior)? {
        return Err(format!(
            "{name}: semantic replay differs (first proof: {:?}, {}; repeated proof: {:?}, {})",
            report.proof.status,
            report.proof.reason,
            repeated.report.proof.status,
            repeated.report.proof.reason
        )
        .into());
    }
    if name == "total_only" {
        input.push(b'\n');
        let changed = evaluate_request(&input, root, LEAN_TIMEOUT)?;
        if changed.matches_replay(&prior)?
            || changed.input_sha256 == result.input_sha256
            || changed.output_sha256 != result.output_sha256
        {
            return Err("changed request bytes did not selectively invalidate the receipt".into());
        }
    }

    let proof_checked = report.proof.status == ProofStatus::Checked;
    let row = CaseResult {
        case: name,
        expected,
        proof_promotion: (
            if proof_checked {
                Verdict::Supported
            } else {
                Verdict::NotEvaluated
            },
            proof_checked && request.actor == "reviewer",
        ),
        checklist: checklist(&request),
        executable: actual,
        witnesses: [evaluation.positive, evaluation.negative],
        receipt_sha256: result.output_sha256,
    };
    Ok((row, (seconds * 1_000_000.0).round() / 1_000_000.0))
}

fn run() -> Result<(), Box<dyn Error>> {
    let mut check = false;
    let mut timing = false;
    for arg in env::args_os().skip(1) {
        match arg.to_str() {
            Some("--check") => check = true,
            Some("--timing") => timing = true,
            Some("-h" | "--help") => {
                println!("Usage: replay_reserve_obligations [--check] [--timing]");
                return Ok(());
            }
            _ => return Err(format!("unknown argument: {arg:?}").into()),
        }
    }

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let fixtures = root.join(FIXTURES);
    let baseline = serde_json::from_slice(&fs::read(fixtures.join("total_only.json"))?)?;
    let mut cases: BTreeMap<String, Expectation> =
        serde_json::from_slice(&fs::read(fixtures.join("cases.json"))?)?;
    if cases.len() != CASES.len() {
        return Err(format!("expected {} frozen cases, got {}", CASES.len(), cases.len()).into());
    }
    let mut rows = Vec::with_capacity(CASES.len());
    let mut timings = BTreeMap::new();
    for name in CASES {
        let expected = cases
            .remove(name)
            .ok_or_else(|| format!("missing frozen case {name}"))?;
        let (row, seconds) = replay_case(name, expected, &baseline, &root)?;
        rows.push(row);
        timings.insert(name, seconds);
    }

    let results = serde_json::json!({
        "cases": rows,
        "metrics": {
            "proof_promotion": Metrics::measure(&rows, |row| row.proof_promotion),
            "checklist": Metrics::measure(&rows, |row| row.checklist),
            "executable": Metrics::measure(&rows, |row| (row.executable.0, row.executable.1)),
        },
        "witnesses_checked": true,
        "obligation_checks": [rows.len(), rows.len()],
        "integrity_mutations_detected": [2, 2],
        "semantic_replays": [rows.len(), rows.len()],
    });
    if check {
        let frozen: serde_json::Value =
            serde_json::from_slice(&fs::read(fixtures.join("results.json"))?)?;
        if results != frozen {
            return Err("frozen semantic results differ".into());
        }
    }
    let output = if timing {
        serde_json::json!({
            "host": env::consts::OS,
            "processor": env::consts::ARCH,
            "scope": "first native reserve evaluation per case, including its Lean check when required",
            "seconds": timings,
        })
    } else {
        results
    };
    println!("{}", serde_json::to_string_pretty(&output)?);
    Ok(())
}

fn main() -> ExitCode {
    if let Err(error) = run() {
        eprintln!("{error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
