//! Every expected value comes from `lean/HostFixtures.lean`, which runs the Lean
//! model of the host. Set `SG_CASES` to check another file of answered cases.
use serde_json::{json, Value};
use sg::domain::exact::Rat;
use sg::domain::game::{Game, Move, Proposal, PROPOSAL_SCHEMA};
use sg::domain::problem::Problem;
use std::collections::BTreeMap;

fn view(g: &Game) -> Value {
    json!({ "section": g.section(), "defect": g.defect(), "certified_minimum": g.certified_minimum(), "status": g.status() })
}

/// The cases name an event by its number, and leave out the arguments of `assert`.
fn read_move(g: &Game, m: &Value) -> Move {
    let m = match m["op"].as_str().unwrap() {
        "retract" => {
            let number = m["event"].as_u64().unwrap() as usize;
            let id = number.checked_sub(1).and_then(|i| g.events().get(i)).map_or("none", |e| &e.event_id);
            json!({ "op": "retract", "target_event_id": id })
        }
        "assert" => json!({ "op": "assert", "edge_index": 0, "claim": "0" }),
        _ => m.clone(),
    };
    serde_json::from_value(m).unwrap()
}

/// Submit the move whether or not it passes, so the refusal is the host's own.
fn play(g: &mut Game, action: Move) -> Value {
    let post = g.preview(&action).map_or("none".to_owned(), |p| p.0);
    let proposal = Proposal {
        schema: PROPOSAL_SCHEMA.into(),
        proposer_id: "lean".into(),
        problem_digest: g.problem_digest().into(),
        parent_state_digest: g.state_digest().into(),
        action,
        claimed_post_state_digest: post,
        claimed_defect: None,
        rationale: String::new(),
    };
    let refusal = g.submit(&proposal).err().map(|r| r.code);
    let mut out = view(g);
    out["refusal"] = json!(refusal);
    out
}

#[test]
fn rust_gives_the_answers_of_the_lean_model() {
    let text = match std::env::var("SG_CASES") {
        Ok(path) => std::fs::read_to_string(path).unwrap(),
        Err(_) => include_str!("../fixtures/host_cases.jsonl").to_owned(),
    };
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for line in text.lines() {
        let case: Value = serde_json::from_str(line).unwrap();
        let answer = if let Some(text) = case.get("rational") {
            *seen.entry("rational".into()).or_default() += 1;
            json!(Rat::parse(text.as_str().unwrap()).is_ok())
        } else if let Ok(problem) = serde_json::from_value::<Problem>(case["problem"].clone()) {
            let mut g = Game::new(problem);
            let mut out = vec![view(&g)];
            for m in case["moves"].as_array().unwrap() {
                let action = read_move(&g, m);
                let after = play(&mut g, action);
                for key in ["refusal", "status"] {
                    *seen.entry(after[key].as_str().unwrap_or("accepted").into()).or_default() += 1;
                }
                out.push(after);
            }
            json!(out)
        } else {
            *seen.entry("INVALID_PROBLEM".into()).or_default() += 1;
            json!("INVALID_PROBLEM")
        };
        assert_eq!(answer, case["expected"], "{line}");
    }
    // The file must keep reaching every refusal the model has, and every status.
    for kind in [
        "accepted",
        "rational",
        "INVALID_PROBLEM",
        "OPEN",
        "SOLVED",
        "OBSTRUCTED",
        "OBSTRUCTED_AT_MINIMUM",
        "DIMENSION_MISMATCH",
        "STATIONARY_CUT",
        "DEFECT_INCREASE",
        "NONZERO_OBSTRUCTION",
        "DUAL_NOT_CIRCULATION",
        "DUAL_EXCEEDS_WEIGHT",
        "DUALITY_GAP",
        "EVENT_NOT_FOUND",
        "UNLICENSED_PROBLEM_MUTATION",
    ] {
        assert!(seen.get(kind).is_some_and(|n| *n >= 5), "{kind}: {seen:?}");
    }
    println!("{seen:?}");
}
