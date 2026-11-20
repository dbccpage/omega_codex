//! Execute retained mathematical cases; DAG node IDs equal Atlas claim IDs.
use lggr_derivations::{
    descent, finite_cases as cases, history, q,
    selectors::{Decision, Space},
    streaming,
};
use serde_json::Value;

#[test]
fn retained_handoff_collision_and_refinement() {
    let rows = cases::handoff_rows(false);
    assert_eq!(
        descent::analyze(&rows),
        descent::Descent::Collision("task-a".into(), "task-b".into())
    );
    let mut monitor = streaming::FiberMonitor::default();
    for row in &rows {
        monitor.observe(&row.state_id, &row.report, &row.query);
    }
    let collision = monitor.collision.clone();
    for row in cases::handoff_rows(true) {
        assert!(monitor.observe(&row.state_id, &row.report, &row.query));
    }
    assert_eq!(monitor.collision, collision);
    let refined = cases::handoff_rows(true);
    let descent::Descent::Decoder(dec) = descent::analyze(&refined) else {
        panic!("expected decoder");
    };
    assert!(descent::decoder_valid(&refined, &dec));
    assert!(cases::boundary_history());
}

#[test]
fn retained_defect_and_guard_composition() {
    assert_eq!(cases::defect_panel(), [-1, 0, 1]);
    assert_eq!(cases::composition_case(), ([true, true], false, -1));
    // Changing the composed verdict changes its classification.
    assert_eq!(descent::evaluator_defect(true, true, true), 0);
}

#[test]
fn retained_prefix_and_threshold_excursions() {
    let m = cases::prefix_case();
    assert_eq!((m.first_alert, m.cumulative, m.steps), (Some(2), 1, 3));
    assert!(history::local_steps_ok(&[0, 1, 2], 1));
    assert!(!history::endpoint_ok(&[0, 1, 2], 1));
    assert!(history::endpoint_ok(&[0, 1, 2, 1], 1));
    assert!(!history::every_prefix_ok(&[0, 1, 2, 1], 1));
    assert_eq!(cases::threshold_excursion(), Some(2));
}

#[test]
fn retained_rational_fiber_ceiling() {
    assert_eq!(cases::coarse_errors(), vec![q(1), q(1) / q(2), q(1)]);
    assert_eq!(cases::refinement_floors(), (1, 0));
    // Independent enumeration of quarter-integer predictors on the same fiber.
    use num_traits::Signed;
    for numerator in -8..=12 {
        let z = q(numerator) / q(4);
        assert!(z.abs().max((q(1) - z).abs()) >= q(1) / q(2));
    }
}

#[test]
fn retained_selector_all_worlds_and_budgets() {
    assert_eq!(
        cases::selection_case(0, 4),
        (vec![3, 4], 4, Decision::Accept)
    );
    for world in 0..4 {
        for budget in 0..=8 {
            let (bought, spent, decision) = cases::selection_case(world, budget);
            assert!(spent <= budget);
            assert_eq!(
                spent,
                bought.iter().map(|c| cases::CHECKS[*c].1).sum::<u64>()
            );
            assert_ne!(decision, Decision::ModelMismatch);
            if decision == Decision::Accept {
                assert_eq!(world, 0);
            }
            if decision == Decision::Reject {
                assert_ne!(world, 0);
            }
            if budget >= 4 {
                assert_eq!(
                    decision,
                    if world == 0 {
                        Decision::Accept
                    } else {
                        Decision::Reject
                    }
                );
            }
        }
    }
}

#[test]
fn retained_selector_exact_ties_and_invalid_inputs() {
    let s = Space {
        predicted: vec![vec![1, 1], vec![0, 0]],
        verdict: vec![true, false],
    };
    // Costs above f64's exact range must not collapse into an alphabetical tie.
    assert_eq!(
        s.select_check(
            &[],
            &[("a", 9_007_199_254_740_993), ("z", 9_007_199_254_740_992)],
            u64::MAX
        ),
        Ok(Some(1))
    );
    assert_eq!(s.select_check(&[], &[("z", 2), ("a", 2)], 2), Ok(Some(1)));
    assert_eq!(s.select_check(&[], &[("a", 2), ("z", 2)], 1), Ok(None));
    assert!(s.select_check(&[], &[("a", 0), ("b", 1)], 3).is_err());
    assert!(s.select_check(&[(2, 1)], &[("a", 1), ("b", 1)], 3).is_err());
    assert!(s
        .select_check(&[(0, 1), (0, 0)], &[("a", 1), ("b", 1)], 3)
        .is_err());
    assert!(s.select_check(&[], &[("a", 1), ("a", 1)], 3).is_err());
    let ragged = Space {
        predicted: vec![vec![1]],
        verdict: vec![true, false],
    };
    assert!(ragged.select_check(&[], &[("a", 1)], 1).is_err());
    let non_bool = Space {
        predicted: vec![vec![2]],
        verdict: vec![true],
    };
    assert!(non_bool.select_check(&[], &[("a", 1)], 1).is_err());
}

#[test]
fn retained_sources_have_dag_and_claim_bindings() {
    let root = lggr_derivations::repo::Root;
    let map: Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("dag/derivations/07_host_and_evidence/component_retirement.json")).unwrap(),
    )
    .unwrap();
    let dag: Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("dag/derivation_dag.json")).unwrap(),
    )
    .unwrap();
    let ledger = std::fs::read_to_string(root.join("atlas/atlas_claim_ledger.md")).unwrap();
    for binding in map["rust_bindings"].as_array().unwrap() {
        let path = binding["path"].as_str().unwrap();
        assert!(path.starts_with("code/rust/src/") && path.ends_with(".rs"));
        assert!(root.join(path).is_file());
        let ids = binding["claim_ids"].as_array().unwrap();
        assert!(!ids.is_empty());
        for id in ids {
            let id = id.as_str().unwrap();
            let node = dag["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["id"] == id)
                .expect("missing DAG node");
            assert!(node["sources"]
                .as_array()
                .unwrap()
                .iter()
                .any(|s| s == path));
            assert!(ledger.lines().any(|l| l.starts_with(&format!("| {id} |"))));
        }
    }
    assert!(!root.join("learn").exists());
    assert!(!root.join("lggr_guard").exists());
}
