//! Independent replay of the observer-context fixtures.
//!
//! The decisions are recomputed from the records. Fixture expectation fields are
//! not inputs. The repository root is two levels above this crate.

use serde_json::{json, Value};
use std::{env, fs, path::PathBuf, process::ExitCode};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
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
    let base = root.join("dag/derivations/cw_migration/source/atlas/archive/013_same_assertion_benchmark/fixtures");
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
    let base = root.join("dag/derivations/cw_migration/source/atlas/archive/014_evaluation_authority_separation/fixtures");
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
    let base = root.join("dag/derivations/cw_migration/source/atlas/archive/009_compressed_assertions_and_epistemic_integrity/editions/0.2/fixtures");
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
    let base = root.join("dag/derivations/cw_migration/source/atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/fixtures");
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

fn main() -> ExitCode {
    let root = repo_root();
    println!("{}", serde_json::to_string_pretty(&receipt(&root)).expect("json"));
    ExitCode::SUCCESS
}
