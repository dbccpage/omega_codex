use checks_g06::{
    acquisition_minimax::{self as codex, Tree},
    pyjson::J,
};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

include!(concat!(env!("OUT_DIR"), "/reference_binding.rs"));

use action_observation::{Certificate, Instrument, Request};

const ANOMALON_REVISION: &str = "a3303b18e23ca76ee95bdb864c8292b19657eda5";
const SOURCE_PATH: &str = "omega_engine/crates_rs/omega_wdp/src/action_observation.rs";

fn request(label: &str, states: &[&str], actions: &[&[&str]]) -> Request {
    Request {
        schema: "institution-witness-decision/v2".into(),
        states: states.iter().copied().map(str::to_owned).collect(),
        permitted_actions: states
            .iter()
            .zip(actions)
            .map(|(&state, allowed)| {
                (
                    state.to_owned(),
                    allowed.iter().copied().map(str::to_owned).collect(),
                )
            })
            .collect(),
        instruments: BTreeMap::new(),
        observation_budget: 4,
        compute_limit: 1000,
        context: BTreeMap::from([("fixture".into(), label.into())]),
    }
}

fn binary_read(states: &[String], column: usize, cost: u64) -> Instrument {
    Instrument {
        cost,
        outcomes: states
            .iter()
            .enumerate()
            .map(|(i, state)| (state.clone(), ((column >> i) & 1).to_string()))
            .collect(),
    }
}

fn codex_input(request: &Request, mask: usize) -> J {
    let states: Vec<&String> = request
        .states
        .iter()
        .enumerate()
        .filter_map(|(i, state)| (mask & (1 << i) != 0).then_some(state))
        .collect();
    let actions = states
        .iter()
        .map(|&state| {
            (
                state.clone(),
                J::from(request.permitted_actions[state].clone()),
            )
        })
        .collect();
    let instruments = request
        .instruments
        .iter()
        .map(|(name, instrument)| {
            let outcomes = states
                .iter()
                .map(|&state| (state.clone(), J::s(&instrument.outcomes[state])))
                .collect();
            (
                name.clone(),
                J::Obj(vec![
                    ("cost".into(), J::from(instrument.cost)),
                    ("outcomes".into(), J::Obj(outcomes)),
                ]),
            )
        })
        .collect();
    J::Obj(vec![
        ("models".into(), J::from(states)),
        ("actions".into(), J::Obj(actions)),
        ("tests".into(), J::Obj(instruments)),
    ])
}

#[derive(Default, Serialize)]
struct Counts {
    requests: usize,
    residual_rows: usize,
    finite_rows: usize,
    impossible_rows: usize,
    certified_roots: usize,
    over_budget_roots: usize,
    impossible_roots: usize,
}

fn compare(request: &Request, counts: &mut Counts) -> Certificate {
    let certificate = action_observation::solve(request).expect("Anomalon accepted shared input");
    action_observation::verify(request, &certificate).expect("Anomalon certificate verifies");
    for (mask, row) in certificate.rows.iter().enumerate().skip(1) {
        let input = codex_input(request, mask);
        let (cost, tree) = codex::solve(&input, "action").expect("Codex accepted shared input");
        let (test, action) = match tree.as_ref() {
            Some(Tree::Leaf { action, .. }) => (None, action.as_deref()),
            Some(Tree::Node { test, .. }) => (Some(test.as_str()), None),
            None => (None, None),
        };
        let cost = cost.map(|n| u64::try_from(n).expect("nonnegative Codex cost"));
        assert_eq!(
            (cost, test, action),
            (row.value, row.test.as_deref(), row.action.as_deref()),
            "mask {mask:#b} of {}",
            serde_json::to_string(request).expect("encode differing request")
        );
        counts.residual_rows += 1;
        if cost.is_some() {
            counts.finite_rows += 1;
        } else {
            counts.impossible_rows += 1;
        }
    }

    counts.requests += 1;
    let full_mask = certificate.rows.len() - 1;
    let input = codex_input(request, full_mask);
    let (codex_cost, tree) = codex::solve(&input, "action").expect("Codex root result");
    let status = match (codex_cost, tree) {
        (Some(cost), Some(tree)) => {
            assert!(codex::replay(&input, &tree, cost, "action").expect("replay Codex plan"));
            if u64::try_from(cost).unwrap() <= request.observation_budget {
                counts.certified_roots += 1;
                "certified_actionable"
            } else {
                counts.over_budget_roots += 1;
                "unresolved_budget"
            }
        }
        (None, None) => {
            let witness = codex::impossible_class(&input, "action").expect("Codex loss witness");
            assert!(witness.is_some());
            assert!(
                codex::check_certificate(&input, witness.as_deref(), "action")
                    .expect("replay Codex loss witness")
            );
            counts.impossible_roots += 1;
            "impossible_witness_family"
        }
        _ => panic!("Codex cost and tree disagree"),
    };
    assert_eq!(certificate.status, status);
    certificate
}

fn triple() -> Request {
    let fixture = codex::institution();
    serde_json::from_value(json!({
        "schema": "institution-witness-decision/v2",
        "states": serde_json::from_str::<Value>(&fixture["models"].dumps(None, false)).unwrap(),
        "permitted_actions": serde_json::from_str::<Value>(&fixture["actions"].dumps(None, false)).unwrap(),
        "instruments": serde_json::from_str::<Value>(&fixture["tests"].dumps(None, false)).unwrap(),
        "observation_budget": 1,
        "compute_limit": 100,
        "context": {"fixture": "DER-117 three-way-v1"}
    }))
    .expect("translate DER-117 fixture")
}

fn named(counts: &mut Counts) -> Value {
    let mut fixture = triple();
    let result = compare(&fixture, counts);
    assert_eq!(result.rows[7].value, Some(1));
    assert_eq!(result.rows[7].test.as_deref(), Some("t1"));
    let three_way = json!({"input": fixture, "certificate": result});
    let (identification_cost, _) = codex::solve(&codex_input(&fixture, 7), "identity").unwrap();
    assert_eq!(identification_cost, Some(11));

    fixture.observation_budget = 0;
    let unaffordable = compare(&fixture, counts);
    assert_eq!(unaffordable.status, "unresolved_budget");
    let over_budget = json!({"input": fixture, "certificate": unaffordable});
    fixture.instruments.clear();
    let impossible = compare(&fixture, counts);
    assert_eq!(impossible.status, "impossible_witness_family");
    let no_instruments = json!({"input": fixture, "certificate": impossible});

    let mut multiway = request(
        "three outcomes",
        &["p", "q", "r"],
        &[&["a"], &["b"], &["c"]],
    );
    multiway.instruments.insert(
        "inspect".into(),
        Instrument {
            cost: 3,
            outcomes: multiway
                .states
                .iter()
                .map(|s| (s.clone(), s.clone()))
                .collect(),
        },
    );
    let three_outcomes = compare(&multiway, counts);
    assert_eq!(three_outcomes.rows[7].value, Some(3));

    json!({
        "three_way": three_way,
        "three_way_identification_codex_only": identification_cost,
        "three_way_over_budget": over_budget,
        "three_way_no_instruments": no_instruments,
        "three_outcomes": {"input": multiway, "certificate": three_outcomes},
    })
}

fn three_world_census() -> Counts {
    let sets: [&[&str]; 4] = [&[], &["a"], &["b"], &["a", "b"]];
    let mut counts = Counts::default();
    for action_code in 0..64 {
        let actions = [0, 1, 2].map(|i| sets[(action_code >> (2 * i)) & 3]);
        let mut input = request("three-world census", &["m1", "m2", "m3"], &actions);
        for first in 0..8 {
            for second in 0..8 {
                for (p1, p2) in codex::PRICE_PAIRS {
                    input.instruments = BTreeMap::from([
                        ("t1".into(), binary_read(&input.states, first, p1 as u64)),
                        ("t2".into(), binary_read(&input.states, second, p2 as u64)),
                    ]);
                    compare(&input, &mut counts);
                }
            }
        }
    }
    assert_eq!((counts.requests, counts.residual_rows), (12288, 86016));
    counts
}

fn four_world_census() -> Counts {
    let mut input = request(
        "four-world census",
        &["00", "01", "10", "11"],
        &[&["00"], &["01"], &["10"], &["11"]],
    );
    let mut counts = Counts::default();
    for columns in 0..4096 {
        input.instruments = (0..3)
            .map(|i| {
                (
                    format!("t{i}"),
                    binary_read(&input.states, (columns >> (4 * i)) & 15, i + 1),
                )
            })
            .collect();
        compare(&input, &mut counts);
    }
    assert_eq!((counts.requests, counts.residual_rows), (4096, 61440));
    counts
}

fn negative_controls() -> Vec<&'static str> {
    let input = triple();
    let certificate = action_observation::solve(&input).unwrap();
    let mut rejected = Vec::new();
    for name in [
        "value",
        "choice",
        "action",
        "empty_row",
        "coverage",
        "request",
        "budget",
        "authority",
    ] {
        let mut corrupt = certificate.clone();
        match name {
            "value" => corrupt.rows[7].value = None,
            "choice" => corrupt.rows[7].test = Some("t2".into()),
            "action" => corrupt.rows[1].action = Some("inadmissible".into()),
            "empty_row" => corrupt.rows[0].value = Some(0),
            "coverage" => {
                corrupt.rows.pop();
            }
            "request" => corrupt.request_sha256.clear(),
            "budget" => corrupt.status = "unresolved_budget".into(),
            "authority" => corrupt.authority_effect = "grant".into(),
            _ => unreachable!(),
        }
        assert!(
            action_observation::verify(&input, &corrupt).is_err(),
            "{name}"
        );
        rejected.push(name);
    }
    rejected
}

fn main() {
    let mut named_counts = Counts::default();
    let named = named(&mut named_counts);
    let report = json!({
        "schema": "omega-codex.der117-bellman-bridge/1",
        "reference": {
            "revision": ANOMALON_REVISION,
            "path": SOURCE_PATH,
            "source_sha256": env!("DER117_REFERENCE_SHA256"),
        },
        "codex_solver_source_sha256": format!("{:x}", Sha256::digest(include_bytes!(
            "../../checks/checks_g06/src/acquisition_minimax.rs"
        ))),
        "three_world_census": three_world_census(),
        "four_world_census": four_world_census(),
        "named_fixtures": named,
        "named_counts": named_counts,
        "rejected_certificate_mutations": negative_controls(),
    });
    println!("{}", serde_json::to_string_pretty(&report).unwrap());
}

#[cfg(test)]
mod tests {
    #[test]
    fn named_shared_tables_and_negative_certificate_controls() {
        let mut counts = super::Counts::default();
        super::named(&mut counts);
        assert_eq!((counts.requests, counts.residual_rows), (4, 28));
        assert_eq!(super::negative_controls().len(), 8);
    }
}
