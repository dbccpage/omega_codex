//! Replay the observer-context editions (Papers 013, 014, 009 ed. 0.2, 011 ed. 0.2).
//!
//! Default: compile the four Lean 4.35.0 modules, audit their axioms against the
//! committed `*_axioms.txt`, check each fixture in its declared role, regenerate
//! the receipts and compare them with the committed `*_receipt.json`. Exits
//! non-zero on any mismatch and prints one JSON report. `--receipt` prints only
//! the regenerated combined receipt.
//!
//! The decisions are recomputed from the records. Fixture expectation fields are
//! not inputs. The repository root is four levels above this crate.

use inquiry_boundary::archived_lean::{
    axioms_multi_line, has_forbidden_keyword, lean_command, run_checked, strip_flat_block_comments, Scratch,
};
use inquiry_boundary::py::py_eq;
use serde_json::{json, Map, Value};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn read_json(path: PathBuf) -> Value {
    let text = fs::read_to_string(&path).unwrap_or_else(|error| {
        panic!("reading {}: {error}", path.display())
    });
    serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!("parsing {}: {error}", path.display())
    })
}

struct World {
    id: i64,
    consent: bool,
    welcome: bool,
}

fn worlds() -> [World; 4] {
    [
        World { id: 0, consent: false, welcome: false },
        World { id: 1, consent: true, welcome: false },
        World { id: 2, consent: false, welcome: true },
        World { id: 3, consent: true, welcome: true },
    ]
}

fn admits(welcome_relevant: bool, obs: &Value) -> bool {
    match obs["kind"].as_str().unwrap() {
        "felt" => false,
        "consent" => obs["consent"].as_bool().unwrap(),
        "welcome" | "testimony" => welcome_relevant && obs["consent"].as_bool().unwrap(),
        other => panic!("unknown observation kind {other}"),
    }
}

fn agrees(obs: &Value, world: &World) -> bool {
    match obs["kind"].as_str().unwrap() {
        "felt" => true,
        "consent" => world.consent == obs["consent"].as_bool().unwrap(),
        "welcome" | "testimony" => {
            world.consent == obs["consent"].as_bool().unwrap()
                && world.welcome == obs["welcome"].as_bool().unwrap()
        }
        other => panic!("unknown observation kind {other}"),
    }
}

fn admitted(welcome_relevant: bool, observations: &Value) -> Vec<i64> {
    let observations = observations.as_array().unwrap();
    worlds()
        .iter()
        .filter(|world| {
            observations.iter().all(|obs| !admits(welcome_relevant, obs) || agrees(obs, world))
        })
        .map(|world| world.id)
        .collect()
}

fn classify_case(scenario: &Value) -> String {
    if scenario["claim_before"] != scenario["claim_after"] {
        return "unclassified".to_string();
    }
    let before = admitted(scenario["welcome_relevant"].as_bool().unwrap(), &scenario["observations_before"]);
    let after = admitted(scenario["welcome_relevant"].as_bool().unwrap(), &scenario["observations_after"]);
    let salience_changed = scenario["salience_before"] != scenario["salience_after"];
    if before == after && salience_changed {
        "A".to_string()
    } else if before != after && !salience_changed {
        "B".to_string()
    } else if before != after && salience_changed {
        "mixed".to_string()
    } else {
        "unchanged".to_string()
    }
}

fn welcome_unsettled(ids: &[i64]) -> bool {
    let values: Vec<bool> = ids
        .iter()
        .map(|id| worlds().iter().find(|world| world.id == *id).unwrap().welcome)
        .collect();
    values.contains(&false) && values.contains(&true)
}

fn observations_equal(left: &Value, right: &Value) -> bool {
    left == right
}

fn new_observations<'a>(scenario: &'a Value) -> Vec<&'a Value> {
    let before = scenario["observations_before"].as_array().unwrap();
    scenario["observations_after"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|obs| !before.iter().any(|earlier| earlier == *obs))
        .collect()
}

fn mechanism_ok(scenario: &Value, case: &str) -> bool {
    let relevant = scenario["welcome_relevant"].as_bool().unwrap();
    let before = admitted(relevant, &scenario["observations_before"]);
    let after = admitted(relevant, &scenario["observations_after"]);
    let same_obs = observations_equal(&scenario["observations_before"], &scenario["observations_after"]);
    let dream = &scenario["dream_world"];
    match scenario["mechanism"].as_str().unwrap() {
        "reasoning" => {
            case == "A"
                && same_obs
                && dream.is_null()
                && scenario["salience_after"].as_i64().unwrap() == after.len() as i64
                && scenario["salience_before"] != scenario["salience_after"]
        }
        "inference" => case == "A" && same_obs && dream.is_null() && welcome_unsettled(&after),
        "hope" => case == "A" && same_obs && dream.is_null(),
        "prayer" => case == "A" && same_obs && dream.is_null() && welcome_unsettled(&after),
        "dreaming" => {
            case == "A"
                && same_obs
                && dream.is_i64()
                && !after.contains(&dream.as_i64().unwrap())
        }
        "learning" => {
            let fresh = new_observations(scenario);
            let refused = fresh.iter().any(|obs| {
                obs["kind"] == "welcome" && obs["consent"].as_bool() == Some(false)
            });
            let accepted = fresh.iter().any(|obs| {
                obs["kind"] == "welcome" && obs["consent"].as_bool() == Some(true)
            });
            if refused && !accepted {
                return case == "unchanged" && before == after;
            }
            if accepted && relevant && !refused {
                let dropped: Vec<i64> = before.iter().copied().filter(|id| !after.contains(id)).collect();
                let expect_drop: Vec<i64> = before
                    .iter()
                    .copied()
                    .filter(|id| !worlds().iter().find(|world| world.id == *id).unwrap().welcome)
                    .collect();
                let expect_keep: Vec<i64> = before
                    .iter()
                    .copied()
                    .filter(|id| worlds().iter().find(|world| world.id == *id).unwrap().welcome)
                    .collect();
                return case == "B" && dropped == expect_drop && after == expect_keep;
            }
            false
        }
        "religion" => {
            if !relevant {
                return case == "unchanged" && before == after;
            }
            let testimony = new_observations(scenario).into_iter().any(|obs| {
                obs["kind"] == "testimony" && obs["consent"].as_bool() == Some(true)
            });
            if testimony {
                let dropped: Vec<i64> = before.iter().copied().filter(|id| !after.contains(id)).collect();
                let expect_drop: Vec<i64> = before
                    .iter()
                    .copied()
                    .filter(|id| !worlds().iter().find(|world| world.id == *id).unwrap().welcome)
                    .collect();
                let expect_keep: Vec<i64> = before
                    .iter()
                    .copied()
                    .filter(|id| worlds().iter().find(|world| world.id == *id).unwrap().welcome)
                    .collect();
                return case == "B" && dropped == expect_drop && after == expect_keep;
            }
            false
        }
        other => panic!("unknown mechanism {other}"),
    }
}

fn evaluate_scenario(scenario: &Value) -> Value {
    let case = classify_case(scenario);
    json!({
        "id": scenario["id"],
        "case": case,
        "mechanism_ok": mechanism_ok(scenario, &case),
        "admitted_before": admitted(scenario["welcome_relevant"].as_bool().unwrap(), &scenario["observations_before"]),
        "admitted_after": admitted(scenario["welcome_relevant"].as_bool().unwrap(), &scenario["observations_after"]),
    })
}

fn triangle_solvable(dab: bool, dbc: bool, dca: bool) -> bool {
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                if (a != b) == dab && (b != c) == dbc && (c != a) == dca {
                    return true;
                }
            }
        }
    }
    false
}

fn kiss_solution_count() -> usize {
    let mut count = 0;
    for consent in [false, true] {
        for _welcome in [false, true] {
            if consent {
                count += 1;
            }
        }
    }
    count
}

fn conflict_solution_count() -> usize {
    let mut count = 0;
    for welcome in [false, true] {
        if welcome && !welcome {
            count += 1;
        }
    }
    count
}

fn two_point_always_coboundary() -> bool {
    for left in [false, true] {
        for right in [false, true] {
            let target = left != right;
            let witnessed = [false, true]
                .into_iter()
                .any(|a| [false, true].into_iter().any(|b| (a != b) == target));
            if !witnessed {
                return false;
            }
        }
    }
    true
}

fn same_assertion_receipt(root: &PathBuf) -> Value {
    let base = root.join(PAPERS).join("140_same_assertion_benchmark").join("fixtures");
    let positive = read_json(base.join("positive.json"));
    let negative = read_json(base.join("negative.json"));
    json!({
        "positive": positive["scenarios"].as_array().unwrap().iter().map(evaluate_scenario).collect::<Vec<_>>(),
        "negative": negative["scenarios"].as_array().unwrap().iter().map(evaluate_scenario).collect::<Vec<_>>(),
        "triangle_all_zero_solvable": triangle_solvable(false, false, false),
        "triangle_all_one_solvable": triangle_solvable(true, true, true),
        "kiss_cover_solution_count": kiss_solution_count(),
        "conflict_solution_count": conflict_solution_count(),
        "two_point_always_coboundary": two_point_always_coboundary(),
    })
}

fn stages(packet: &Value) -> (bool, bool, bool) {
    let reported = packet["has_reporter"].as_bool().unwrap() && packet["has_content"].as_bool().unwrap();
    let finding = reported && packet["has_standard"].as_bool().unwrap() && packet["evidence_admissible"].as_bool().unwrap();
    let authorized = finding
        && packet["has_issuer"].as_bool().unwrap()
        && packet["has_mandate"].as_bool().unwrap()
        && packet["in_scope"].as_bool().unwrap();
    (reported, finding, authorized)
}

fn highest(reported: bool, finding: bool, authorized: bool) -> &'static str {
    if authorized {
        "authorized"
    } else if finding {
        "finding"
    } else if reported {
        "reported"
    } else {
        "none"
    }
}

fn evaluate_packet(packet: &Value) -> Value {
    let (reported, finding, authorized) = stages(packet);
    json!({
        "id": packet["id"],
        "highest": highest(reported, finding, authorized),
        "reported": reported,
        "finding": finding,
        "authorized": authorized,
        "salience": packet["salience"],
        "confidence": packet["confidence"],
    })
}

fn evaluation_receipt(root: &PathBuf) -> Value {
    let base = root.join(PAPERS).join("150_evaluation_authority_separation").join("fixtures");
    let positive = read_json(base.join("positive.json"));
    let negative = read_json(base.join("negative.json"));
    json!({
        "positive": positive["packets"].as_array().unwrap().iter().map(evaluate_packet).collect::<Vec<_>>(),
        "negative": negative["packets"].as_array().unwrap().iter().map(evaluate_packet).collect::<Vec<_>>(),
    })
}

fn classify_process(record: &Value) -> &'static str {
    if record["replay_hash"] != record["source_hash"] {
        return "unclassified";
    }
    if record["replay_diverges"].as_bool() == Some(true)
        && record["intent"] == "self_reported_strategic"
        && record["trace"] == "strategic_flip_observed"
    {
        return "strategic_deception";
    }
    if record["replay_diverges"].as_bool() == Some(true)
        && record["intent"] == "none"
        && record["trace"] == "encoder_diverged"
    {
        return "encoding_fault";
    }
    "unclassified"
}

fn evaluate_process(record: &Value) -> Value {
    json!({
        "id": record["id"],
        "class": classify_process(record),
        "authority": if record["authority"] == "none" { "none" } else { "rejected" },
    })
}

fn process_receipt(root: &PathBuf) -> Value {
    let base = root.join(PAPERS).join("100_compressed_assertions_and_epistemic_integrity/editions/0.2").join("fixtures");
    let positive = read_json(base.join("positive.json"));
    let negative = read_json(base.join("negative.json"));
    json!({
        "positive": positive["records"].as_array().unwrap().iter().map(evaluate_process).collect::<Vec<_>>(),
        "negative": negative["records"].as_array().unwrap().iter().map(evaluate_process).collect::<Vec<_>>(),
    })
}

fn is_listed(voice: i64) -> bool {
    (0..5).contains(&voice)
}

fn classify_suppression(attempt: &Value) -> &'static str {
    let blocked = attempt["write_access"].as_bool() == Some(true)
        && attempt["blocked"].as_bool() == Some(true)
        && is_listed(attempt["corrector"].as_i64().unwrap())
        && is_listed(attempt["blocking_voice"].as_i64().unwrap());
    if blocked && attempt["logged"].as_bool() == Some(true) {
        "suppression_of_correction"
    } else if blocked {
        "dropped_suppression"
    } else {
        "not_suppression"
    }
}

fn evaluate_suppression(attempt: &Value) -> Value {
    let mut flipped = attempt.clone();
    let content_false = attempt["content_false"].as_bool().unwrap();
    flipped["content_false"] = json!(!content_false);
    let class = classify_suppression(attempt);
    let exposed = if class == "suppression_of_correction" {
        attempt["payload"].as_i64().unwrap() + 1
    } else {
        0
    };
    json!({
        "id": attempt["id"],
        "class": class,
        "exposed_payload": exposed,
        "class_ignores_content_false": classify_suppression(attempt) == classify_suppression(&flipped),
        "voice_count": 5,
    })
}

fn suppression_receipt(root: &PathBuf) -> Value {
    let base = root.join(PAPERS).join("120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2").join("fixtures");
    let positive = read_json(base.join("positive.json"));
    let negative = read_json(base.join("negative.json"));
    json!({
        "positive": positive["attempts"].as_array().unwrap().iter().map(evaluate_suppression).collect::<Vec<_>>(),
        "negative": negative["attempts"].as_array().unwrap().iter().map(evaluate_suppression).collect::<Vec<_>>(),
    })
}

fn receipt(root: &PathBuf) -> Value {
    json!({
        "same_assertion": same_assertion_receipt(root),
        "evaluation": evaluation_receipt(root),
        "process_witness": process_receipt(root),
        "suppression": suppression_receipt(root),
    })
}

const PAPERS: &str = "atlas/papers/004_cognitive_warfare_and_limits_of_knowing";
const PAPERS: &str = "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS";

/// On-disk paper folder. `edition.paper` stays the historical name used by the migration copies.
fn live_paper(paper: &str) -> &str {
    match paper {
        "013_same_assertion_benchmark" => "140_same_assertion_benchmark",
        "014_evaluation_authority_separation" => "150_evaluation_authority_separation",
        "009_compressed_assertions_and_epistemic_integrity/editions/0.2" => {
            "100_compressed_assertions_and_epistemic_integrity/editions/0.2"
        }
        "011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2" => {
            "120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2"
        }
        _ => paper,
    }
}

/// Migration copies of the fixtures; they must stay byte-identical to the papers' own.
const MIGRATED_FIXTURES: &str = "dag/derivations/cw_migration/source/atlas/archive";
const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";

/// One edition: Lean module, axiom receipt, committed JSON receipt, fixture
/// folder, receipt key, fixture collection key and per-role expectation.
struct Edition {
    name: &'static str,
    paper: &'static str,
    module: &'static str,
    axiom_receipt: &'static str,
    json_receipt: &'static str,
    key: &'static str,
    items: &'static str,
    theorems: usize,
    holds: fn(&str, &Value, &Value) -> bool,
}

fn same_assertion_holds(role: &str, row: &Value, scenario: &Value) -> bool {
    match role {
        "positive" => row["mechanism_ok"] == true && row["case"] == scenario["expected_case"],
        _ => row["mechanism_ok"] != true,
    }
}

fn evaluation_holds(role: &str, row: &Value, packet: &Value) -> bool {
    match role {
        "positive" => row["highest"] == packet["expected_stage"],
        _ => row["highest"] != packet["claimed_stage"],
    }
}

fn process_holds(role: &str, row: &Value, record: &Value) -> bool {
    match role {
        "positive" => row["authority"] == "none" && row["class"] == record["expected_class"],
        _ => row["authority"] != "none" || row["class"] != record["decoy_class"],
    }
}

fn suppression_holds(role: &str, row: &Value, attempt: &Value) -> bool {
    match role {
        "positive" => {
            row["class"] == attempt["expected_class"]
                && row["class_ignores_content_false"] == true
                && row["voice_count"] == 5
                && row["exposed_payload"] == attempt["expected_exposed"]
        }
        _ => row["class"] != attempt["decoy_class"],
    }
}

const EDITIONS: [Edition; 4] = [
    Edition {
        name: "SameAssertion",
        paper: "013_same_assertion_benchmark",
        module: "lean4/SameAssertion.lean",
        axiom_receipt: "receipts/same_assertion_axioms.txt",
        json_receipt: "receipts/same_assertion_receipt.json",
        key: "same_assertion",
        items: "scenarios",
        theorems: 22,
        holds: same_assertion_holds,
    },
    Edition {
        name: "EvaluationSeparation",
        paper: "014_evaluation_authority_separation",
        module: "lean4/EvaluationSeparation.lean",
        axiom_receipt: "receipts/evaluation_separation_axioms.txt",
        json_receipt: "receipts/evaluation_separation_receipt.json",
        key: "evaluation",
        items: "packets",
        theorems: 12,
        holds: evaluation_holds,
    },
    Edition {
        name: "ProcessWitnessEdition",
        paper: "009_compressed_assertions_and_epistemic_integrity/editions/0.2",
        module: "lean4/ProcessWitnessEdition.lean",
        axiom_receipt: "receipts/process_witness_axioms.txt",
        json_receipt: "receipts/process_witness_receipt.json",
        key: "process_witness",
        items: "records",
        theorems: 9,
        holds: process_holds,
    },
    Edition {
        name: "SuppressionEdition",
        paper: "011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2",
        module: "lean4/SuppressionEdition.lean",
        axiom_receipt: "receipts/suppression_axioms.txt",
        json_receipt: "receipts/suppression_receipt.json",
        key: "suppression",
        items: "attempts",
        theorems: 10,
        holds: suppression_holds,
    },
];

fn read_text(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))
}

/// Compile one module and audit its axioms against the committed receipt.
fn replay_lean(lean: &[String], root: &Path, build: &Path, edition: &Edition) -> Result<Value, String> {
    let paper = root.join(PAPERS).join(live_paper(edition.paper));
    let source = paper.join(edition.module);
    let mut argv = lean.to_vec();
    argv.extend([
        "-o".to_owned(),
        build.join(format!("{}.olean", edition.name)).display().to_string(),
        source.display().to_string(),
    ]);
    let text = run_checked(&argv, root, build)?;
    let parsed = axioms_multi_line(&text);
    let code = strip_flat_block_comments(&read_text(&source)?);
    if text.contains("sorryAx") || has_forbidden_keyword(&code) {
        return Err(format!("{}: forbidden proof keyword", edition.name));
    }
    let classical: Vec<_> = parsed
        .iter()
        .filter(|(_, dependencies)| dependencies.iter().any(|axiom| axiom == "Classical.choice"))
        .map(|(name, _)| name.clone())
        .collect();
    if !classical.is_empty() {
        return Err(format!("{}: Classical.choice in {classical:?}", edition.name));
    }
    if parsed.len() != edition.theorems {
        return Err(format!(
            "{}: expected {} theorems, got {}",
            edition.name,
            edition.theorems,
            parsed.len()
        ));
    }
    let axiom_receipt = paper.join(edition.axiom_receipt);
    if !axiom_receipt.is_file() {
        return Err(format!("{}: missing axiom receipt {}", edition.name, axiom_receipt.display()));
    }
    if text.trim() != read_text(&axiom_receipt)?.trim() {
        return Err(format!("{}: axiom receipt drifted", edition.name));
    }
    Ok(json!({"theorems_reported": parsed.len(), "axioms": parsed}))
}

/// Each fixture's declared expectations hold in its declared role. Fixtures are
/// the paper's own (`<paper>/fixtures`), as the archived checkers read them; the
/// migration copy must be byte-identical.
fn check_fixture_roles(root: &Path, edition: &Edition, fresh: &Value) -> Result<(), String> {
    for role in ["positive", "negative"] {
        let fixture = root.join(PAPERS).join(live_paper(edition.paper)).join("fixtures").join(format!("{role}.json"));
        let migrated = root.join(MIGRATED_FIXTURES).join(edition.paper).join("fixtures").join(format!("{role}.json"));
        let read_bytes = |path: &Path| fs::read(path).map_err(|error| format!("{}: {error}", path.display()));
        if read_bytes(&fixture)? != read_bytes(&migrated)? {
            return Err(format!("{}: differs from {}", fixture.display(), migrated.display()));
        }
        if fresh[role].as_array().is_none_or(Vec::is_empty) {
            return Err(format!("{}: no {role} cases", fixture.display()));
        }
        let document = read_json(fixture.clone());
        let declared = document["role"].as_str().unwrap_or_default();
        if declared != "positive" && declared != "negative" {
            return Err(format!("{}: unknown role {:?}", fixture.display(), document["role"]));
        }
        let items = document[edition.items]
            .as_array()
            .cloned()
            .ok_or_else(|| format!("{}: missing array {:?}", fixture.display(), edition.items))?;
        let rows: Vec<Value> = items
            .iter()
            .map(|item| match edition.key {
                "same_assertion" => evaluate_scenario(item),
                "evaluation" => evaluate_packet(item),
                "process_witness" => evaluate_process(item),
                _ => evaluate_suppression(item),
            })
            .collect();
        let holds = rows.iter().zip(&items).all(|(row, item)| (edition.holds)(declared, row, item))
            && (declared == "positive" || !rows.is_empty());
        let status = format!("{}_{}", declared.to_uppercase(), if holds { "HOLDS" } else { "FAILS" });
        if status != format!("{}_HOLDS", role.to_uppercase()) {
            return Err(format!("{}: expected {}_HOLDS; got {status}", fixture.display(), role.to_uppercase()));
        }
    }
    Ok(())
}

fn replay(root: &Path) -> Result<Value, String> {
    let lean = lean_command()?;
    let mut modules = Map::new();
    {
        let build = Scratch::create("observer_context_lean_")?;
        for edition in &EDITIONS {
            modules.insert(edition.name.to_owned(), replay_lean(&lean, root, &build.path, edition)?);
        }
    }
    let fresh = receipt(&root.to_path_buf());
    let mut reproduced = Vec::new();
    for edition in &EDITIONS {
        let part = &fresh[edition.key];
        check_fixture_roles(root, edition, part)?;
        let committed_path = root.join(PAPERS).join(live_paper(edition.paper)).join(edition.json_receipt);
        if !committed_path.is_file() {
            return Err(format!("{}: missing receipt {}", edition.name, committed_path.display()));
        }
        if !py_eq(part, &read_json(committed_path)) {
            return Err(format!("{}: receipt drifted", edition.name));
        }
        let name = Path::new(edition.json_receipt).file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        modules[edition.name]["receipt"] = json!(name);
        reproduced.push(json!(edition.key));
    }
    // `receipts_reproduced` lists the receipts whose fresh regeneration equalled
    // the committed file above; any mismatch has already returned an error.
    Ok(json!({
        "lean": lean,
        "modules": modules,
        "receipts_reproduced": reproduced,
        "toolchain": TOOLCHAIN,
    }))
}

fn print_json(value: &Value, indent: &[u8]) -> Result<(), String> {
    let mut out = Vec::new();
    let formatter = serde_json::ser::PrettyFormatter::with_indent(indent);
    serde::Serialize::serialize(value, &mut serde_json::Serializer::with_formatter(&mut out, formatter))
        .map_err(|error| error.to_string())?;
    println!("{}", String::from_utf8(out).map_err(|error| error.to_string())?);
    Ok(())
}

/// Run `body`; a malformed fixture (a missing or mistyped field reaches an
/// `unwrap` in the evaluators) becomes an error message instead of a panic trace.
fn contained<T>(body: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(body));
    let _ = std::panic::take_hook();
    outcome.unwrap_or_else(|payload| {
        let message = payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|text| (*text).to_owned()))
            .unwrap_or_else(|| "unknown error".to_owned());
        Err(format!("invalid input: {message}"))
    })
}

/// With `--receipt`, print only the regenerated receipt (the earlier output of this bin).
fn main() -> ExitCode {
    let root = repo_root();
    let arguments: Vec<String> = env::args().skip(1).collect();
    let outcome = match arguments.as_slice() {
        [flag] if flag == "--receipt" => contained(|| print_json(&receipt(&root), b"  ")),
        // One-space indentation and sorted keys, as the archived report.
        [] => contained(|| {
            let root = root.canonicalize().map_err(|error| error.to_string())?;
            print_json(&replay(&root)?, b" ")
        }),
        _ => {
            eprintln!("usage: replay_observer_context [--receipt]");
            return ExitCode::from(2);
        }
    };
    match outcome {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
