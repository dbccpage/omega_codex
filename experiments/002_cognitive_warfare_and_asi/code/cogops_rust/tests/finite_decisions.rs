use inquiry_boundary::finite_decisions::{
    check, digest, query_sufficient, replay, sufficient, CheckError, Cost, Decision, Fixture,
    Observation, OracleError, Receipt, Target,
};
use serde_json::{json, Value};

const INSTITUTION: &str =
    include_str!("../../../../../dag/derivations/cw_migration/source/institutional_decisions/fixtures/institution.json");
const FROZEN_DEMO: &str =
    include_str!("../../../../../dag/derivations/cw_migration/source/publication_records/evidence/demo.json");

fn fixture_json() -> Value {
    serde_json::from_str(INSTITUTION).unwrap()
}

fn fixture() -> Fixture {
    serde_json::from_str(INSTITUTION).unwrap()
}

fn worst_cost(receipt: &Receipt) -> Option<&Cost> {
    match &receipt.decision {
        Decision::Certified { worst_cost, .. } | Decision::UnresolvedBudget { worst_cost, .. } => {
            Some(worst_cost)
        }
        Decision::Impossible { .. } => None,
    }
}

fn journal() -> [Observation; 1] {
    [Observation {
        test: "t1".into(),
        outcome: "1".into(),
        source: "synthetic-oracle-v1".into(),
        context: fixture_json()["context"].clone(),
    }]
}

#[test]
fn matches_frozen_demo_results_and_checks_legacy_receipts() {
    let fixture = fixture();
    let frozen: Value = serde_json::from_str(FROZEN_DEMO).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_finite_decisions_demo"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    let mut expected = frozen.clone();
    for name in ["action", "identity"] {
        expected[name]["replay"] = Value::String(
            "cargo run --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --bin finite_decisions_demo"
                .into(),
        );
    }
    assert_eq!(result, expected);
    for (name, budget, target) in [
        ("action", 1, Target::Action),
        ("identity", 11, Target::Identity),
    ] {
        let receipt: Receipt = serde_json::from_value(frozen[name].clone()).unwrap();
        assert_eq!(worst_cost(&receipt), Some(&budget.into()));
        check(&fixture, &receipt, &budget.into(), target).unwrap();
    }
    assert!(query_sufficient([(0, "same"), (0, "same")]));
}

#[test]
fn reverse_countermodels_respond_only_to_the_independent_receipt() {
    let data: Value = serde_json::from_str(include_str!(
        "../../../../../dag/derivations/cw_migration/source/presentation_evaluation/fixtures/presentations.json"
    ))
    .unwrap();
    let models = data["models"].as_object().unwrap();
    assert_eq!(models["M0"]["A_observes_B"], models["M1"]["A_observes_B"]);
    assert_ne!(
        models["M0"]["B_observes_A"]["audit"],
        models["M1"]["B_observes_A"]["audit"]
    );
    for (label, expected) in [("independent", 1), ("irrelevant", 2)] {
        let receipt = &data["receipts"][label];
        let direction = receipt["direction"].as_str().unwrap();
        let context = receipt["context"].as_str().unwrap();
        let accepted = models
            .values()
            .filter(|model| model[direction][context] == receipt["outcome"]);
        assert_eq!(accepted.count(), expected);
    }
}

#[test]
fn fiber_criterion_matches_all_policies_in_585_small_cases() {
    let mut cases = 0;
    for states in 0..=3 {
        for labels in 0..(1 << states) {
            let report = |state| (labels >> state) & 1;
            for allowed in 0..(1 << (2 * states)) {
                let permits = |state, action| allowed & (1 << (2 * state + action)) != 0;
                let rows = (0..states).map(|state| {
                    (
                        report(state),
                        (0..2).filter(move |&action| permits(state, action)),
                    )
                });
                let exists = (0..4).any(|policy| {
                    (0..states).all(|state| permits(state, (policy >> report(state)) & 1))
                });
                assert_eq!(sufficient(rows), exists);
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 585);
}

#[test]
fn pairwise_intersections_miss_the_minimal_triple() {
    let fixture = fixture();
    for pair in [["m1", "m2"], ["m1", "m3"], ["m2", "m3"]] {
        assert!(!fixture.common(&pair).unwrap().is_empty());
    }
    assert_eq!(fixture.conflicts().unwrap(), [vec!["m1", "m2", "m3"]]);
    assert!(fixture.common(&[]).unwrap().is_empty());
    assert_eq!(fixture.common(&["absent"]), Err(OracleError::UnknownModel));
}

#[test]
fn budget_exhaustion_and_signature_impossibility_are_distinct() {
    let fixture = fixture();
    let budget = Cost::default();
    let unresolved = fixture.solve(budget.clone(), Target::Action).unwrap();
    assert!(matches!(
        unresolved.decision,
        Decision::UnresolvedBudget { .. }
    ));
    check(&fixture, &unresolved, &budget, Target::Action).unwrap();
    assert_eq!(
        replay(&fixture, &unresolved, &[], &[], &budget, Target::Action),
        Err(CheckError::NotCertified)
    );

    let mut input = fixture_json();
    input["tests"] = json!({"constant": {"cost": 1, "outcomes": {"m1":"0", "m2":"0", "m3":"0"}}});
    let fixture = Fixture::from_value(&input).unwrap();
    assert_eq!(fixture.fixed_cost(Target::Action).unwrap(), None);
    let mut impossible = fixture.solve(100.into(), Target::Action).unwrap();
    let Decision::Impossible { certificate } = &impossible.decision else {
        panic!("expected obstruction");
    };
    assert_eq!(certificate, &["m1", "m2", "m3"]);
    check(&fixture, &impossible, &100.into(), Target::Action).unwrap();
    impossible.decision = Decision::Impossible {
        certificate: vec!["m1".into(), "m2".into()],
    };
    assert_eq!(
        check(&fixture, &impossible, &100.into(), Target::Action),
        Err(CheckError::InvalidCertificate)
    );

    let mut forged = fixture.solve(100.into(), Target::Identity).unwrap();
    forged.decision = Decision::Impossible {
        certificate: vec!["m1".into(), "m1".into()],
    };
    assert_eq!(
        check(&fixture, &forged, &100.into(), Target::Identity),
        Err(CheckError::InvalidCertificate)
    );
}

#[test]
fn refuses_receipt_tampering_and_checks_mandate_separately() {
    let fixture = fixture();
    let target = Target::Action;
    let budget = 1.into();
    let receipt = fixture.solve(budget, target).unwrap();
    let budget = &1.into();
    let journal = &journal();
    let run = |entries, mandate| replay(&fixture, &receipt, entries, mandate, budget, target);
    assert_eq!(
        serde_json::to_value(run(journal, &[]).unwrap()).unwrap(),
        json!({
            "status": "no_action_mandate", "action": "c", "residual_models": ["m2", "m3"], "spent": 1,
        })
    );
    assert_eq!(
        serde_json::to_value(run(journal, &["c"]).unwrap()).unwrap(),
        json!({
            "status": "action_authorized", "action": "c", "residual_models": ["m2", "m3"], "spent": 1,
        })
    );
    assert_eq!(
        serde_json::to_value(run(&[], &["c"]).unwrap()).unwrap(),
        json!({
            "status": "pending_observation", "spent": 0,
        })
    );

    let mutate: [fn(&mut Value); 8] = [
        |r| r["worst_cost"] = json!(0),
        |r| {
            r["assumptions"]
                .as_array_mut()
                .unwrap()
                .push(json!("invented premise"))
        },
        |r| r["tree"]["children"]["1"]["models"] = json!(["m2"]),
        |r| {
            r["tree"]["children"].as_object_mut().unwrap().remove("0");
        },
        |r| r["tree"]["children"]["1"]["action"] = json!("b"),
        |r| r["budget"] = json!(100),
        |r| r["status"] = json!("unresolved_budget"),
        |r| r["fixture_sha256"] = json!("stale"),
    ];
    for change in mutate {
        let mut receipt = serde_json::to_value(&receipt).unwrap();
        change(&mut receipt);
        let receipt = serde_json::from_value(receipt).unwrap();
        assert!(check(&fixture, &receipt, budget, target).is_err());
    }

    let mut unknown = journal.clone();
    unknown[0].outcome = "unknown".into();
    assert_eq!(run(&unknown, &[]), Err(CheckError::OutcomeOutsideFamily));
    let mut stale = journal.clone();
    stale[0].context = json!("elsewhere");
    assert_eq!(run(&stale, &[]), Err(CheckError::UntrustedObservation));
    let mut forged_source = journal.clone();
    forged_source[0].source = "inferred".into();
    assert_eq!(
        run(&forged_source, &[]),
        Err(CheckError::UntrustedObservation)
    );
    let mut out_of_order = journal.clone();
    out_of_order[0].test = "t2".into();
    assert_eq!(
        run(&out_of_order, &[]),
        Err(CheckError::UnexpectedObservation)
    );
}

#[test]
fn rejects_invalid_costs_and_incomplete_or_duplicate_model_data() {
    for cost in [json!(0), json!(-1), json!(true), json!(1.5), json!("1")] {
        let mut data = fixture_json();
        data["tests"]["t1"]["cost"] = cost;
        assert!(Fixture::from_value(&data).is_err());
    }
    let mutate: [fn(&mut Value); 4] = [
        |f| f["models"][0] = json!("m2"),
        |f| f["actions"]["m1"] = json!(["a", "a"]),
        |f| f["tests"]["t1"]["outcomes"]["m2"] = json!(true),
        |f| f["assumptions"] = json!([]),
    ];
    for change in mutate {
        let mut data = fixture_json();
        change(&mut data);
        assert!(Fixture::from_value(&data).is_err());
    }
    assert!(serde_json::from_str::<Cost>("-1").is_err());
    assert!(serde_json::from_str::<Cost>("1.0").is_err());
    assert!(serde_json::from_str::<Cost>("true").is_err());
}

#[test]
fn adaptive_cost_can_be_smaller_than_fixed_cost() {
    let fixture = Fixture::from_value(&json!({
        "assumptions": ["fixed worlds"],
        "models": ["00", "01", "10", "11"],
        "actions": {"00": ["00"], "01": ["01"], "10": ["10"], "11": ["11"]},
        "tests": {
            "root": {"cost": 1, "outcomes": {"00":"0", "01":"0", "10":"1", "11":"1"}},
            "left": {"cost": 1, "outcomes": {"00":"0", "01":"1", "10":"0", "11":"0"}},
            "right": {"cost": 1, "outcomes": {"00":"0", "01":"0", "10":"0", "11":"1"}},
        },
    }))
    .unwrap();
    let receipt = fixture.solve(2.into(), Target::Action).unwrap();
    assert_eq!(worst_cost(&receipt), Some(&2.into()));
    assert_eq!(fixture.fixed_cost(Target::Action).unwrap(), Some(3.into()));
    check(&fixture, &receipt, &2.into(), Target::Action).unwrap();
}

#[test]
fn two_state_costs_match_the_independent_closed_form() {
    let action_sets = [vec!["a"], vec!["b"], vec!["a", "b"]];
    for x_actions in &action_sets {
        for y_actions in &action_sets {
            for observations in 0..16 {
                let bit = |index| {
                    if observations & (1 << index) == 0 {
                        "0"
                    } else {
                        "1"
                    }
                };
                let fixture = Fixture::from_value(&json!({
                    "assumptions": ["fixed worlds"],
                    "models": ["x", "y"],
                    "actions": {"x": x_actions, "y": y_actions},
                    "tests": {
                        "u": {"cost": 2, "outcomes": {"x": bit(0), "y": bit(1)}},
                        "v": {"cost": 5, "outcomes": {"x": bit(2), "y": bit(3)}},
                    },
                }))
                .unwrap();
                let matching = x_actions.iter().any(|action| y_actions.contains(action));
                let expected = if matching {
                    Some(0.into())
                } else {
                    [(0, 1, 2), (2, 3, 5)]
                        .into_iter()
                        .filter(|&(a, b, _)| bit(a) != bit(b))
                        .map(|(_, _, cost)| Cost::from(cost))
                        .min()
                };
                let receipt = fixture.solve(10.into(), Target::Action).unwrap();
                assert_eq!(worst_cost(&receipt), expected.as_ref());
                assert_eq!(fixture.fixed_cost(Target::Action).unwrap(), expected);
                check(&fixture, &receipt, &10.into(), Target::Action).unwrap();
            }
        }
    }
}

#[test]
fn handles_three_outcomes_and_unbounded_integer_cost_without_rounding() {
    let input: Value = serde_json::from_str(
        r#"{
        "context": {"phase": "\u2705", "weights": [1e-5, 1e20]},
        "models": ["m\ud83d\ude00", "second", "third"],
        "assumptions": ["valid \u03a9"],
        "actions": {"m\ud83d\ude00": ["z"], "second": ["b"], "third": ["a"]},
        "tests": {
            "z-test": {"cost": 100000000000000000000000000000000000000000001,
                       "outcomes": {"m\ud83d\ude00":"yes", "second":"no", "third":"maybe"}},
            "a-test": {"cost": 100000000000000000000000000000000000000000001,
                       "outcomes": {"m\ud83d\ude00":"yes", "second":"no", "third":"maybe"}}
        }
    }"#,
    )
    .unwrap();
    let fixture = Fixture::from_value(&input).unwrap();
    let budget = serde_json::from_value::<Cost>(input["tests"]["a-test"]["cost"].clone()).unwrap();
    let receipt = fixture.solve(budget.clone(), Target::Action).unwrap();
    let raw = serde_json::to_value(&receipt).unwrap();
    assert_eq!(raw["tree"]["test"], "a-test");
    assert_eq!(raw["tree"]["children"].as_object().unwrap().len(), 3);
    assert_eq!(raw["worst_cost"], input["tests"]["a-test"]["cost"]);
    assert_eq!(
        fixture.fixed_cost(Target::Action).unwrap(),
        Some(budget.clone())
    );
    check(
        &fixture,
        &serde_json::from_value(raw).unwrap(),
        &budget,
        Target::Action,
    )
    .unwrap();
}

#[test]
fn legacy_digest_preserves_unicode_and_binary64_ties() {
    let raw = r#"{
        "numbers": [716718213245375.25, -3385859965664.65625, 1e-05, 1e20, -0.0,
                    1234567890123456789012345678901234567890],
        "utf8": {"\u2705":"\u03a9", "\u007f":"\ud83d\ude00"}
    }"#;
    let parsed: Value = serde_json::from_str(raw).unwrap();
    assert_eq!(
        digest(&parsed).unwrap(),
        "22170ec12ec9d7b01589049711bc5be56b9e97de316e617d844855aba750e359"
    );
}

#[test]
fn replay_accepts_the_same_metadata_after_legacy_json_formatting() {
    let context: Value = serde_json::from_str(r#"{"scenario":1.25e+005}"#).unwrap();
    let mut input = fixture_json();
    input["context"] = context.clone();
    input["assumptions"].as_array_mut().unwrap().push(context);
    let fixture = Fixture::from_value(&input).unwrap();
    let budget = 1.into();
    let receipt = fixture.solve(budget, Target::Action).unwrap();
    let mut receipt_json = serde_json::to_value(&receipt).unwrap();
    let legacy_context = json!({"scenario":125000.0});
    let assumptions = receipt_json["assumptions"].as_array_mut().unwrap();
    *assumptions.last_mut().unwrap() = legacy_context.clone();
    let receipt: Receipt = serde_json::from_value(receipt_json).unwrap();
    let mut readings = journal();
    readings[0].context = legacy_context;
    replay(
        &fixture,
        &receipt,
        &readings,
        &[],
        &1.into(),
        Target::Action,
    )
    .unwrap();
}

#[test]
fn receipt_replay_checks_submitted_cost_without_optimizing() {
    let fixture = fixture();
    let mut receipt =
        serde_json::to_value(fixture.solve(1.into(), Target::Action).unwrap()).unwrap();
    receipt["status"] = json!("unresolved_budget");
    receipt["worst_cost"] = json!(10);
    receipt["tree"] = json!({
        "test": "t2",
        "children": {
            "0": {"models": ["m1", "m2"], "action": "b"},
            "1": {"models": ["m3"], "action": "a"}
        }
    });
    let slower: Receipt = serde_json::from_value(receipt).unwrap();
    check(&fixture, &slower, &1.into(), Target::Action).unwrap();
    assert_eq!(
        replay(&fixture, &slower, &[], &[], &1.into(), Target::Action),
        Err(CheckError::NotCertified)
    );
}
