use inquiry_boundary::adaptive_queries::CorrectionWindow;
use inquiry_boundary::intervention_planning::{
    AbstractionError, ActionEnclosure, Intervention, InterventionAbstraction,
    InterventionDistinction, InterventionEnclosures, InterventionError, InterventionModel,
    InterventionPlan, InterventionQuotient, InterventionRefusal, InterventionSolution,
    QuotientError, SupportedIntervention, Transition, UnboundedIntervention, UpdatedEnclosureError,
};
use inquiry_boundary::BigInt;

#[test]
fn a_certified_reset_extends_the_window_only_after_safe_completion() {
    let values = [0, 1, 0, 1].map(BigInt::from);
    // The constant-answer preparation changes state and resets the bound.
    let actions = [
        Intervention {
            cost: 2,
            transitions: vec![step(2, false), step(3, false), None, None],
        },
        Intervention {
            cost: 4,
            transitions: vec![None, None, step(2, false), step(3, true)],
        },
    ];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let margin = BigInt::from(10);
    let reset = |bound| {
        [
            ActionEnclosure {
                growth: 1.into(),
                after: [bound, Some(99.into())],
            },
            ActionEnclosure {
                growth: 2.into(),
                after: [None, None],
            },
        ]
    };
    let saves = reset(Some(1.into()));
    let planner = InterventionEnclosures::new(&model, &saves, &margin).unwrap();
    assert_eq!(
        planner.maximum_initial_error(&[0, 1], 2, 6),
        Ok(Some(7.into()))
    );
    assert_eq!(planner.maximum_initial_error(&[0, 1], 2, 5), Ok(None));
    let answer = planner.solve(&[0, 1], &5.into(), 2, 6).unwrap().unwrap();
    assert_eq!(answer.cost, 6);
    assert_eq!(
        planner.verify_earliest(&[0, 1], &5.into(), 2, &answer),
        Ok(true)
    );
    let earliest = planner
        .solve_earliest(&[0, 1], &5.into(), 2, usize::MAX)
        .unwrap();
    assert_eq!(earliest, Some(answer));
    let answer = earliest.unwrap();
    assert_eq!(planner.verify(&[0, 1], &5.into(), 2, 6, &answer), Ok(true));
    assert_eq!(planner.verify(&[0, 1], &4.into(), 2, 7, &answer), Ok(true));
    for (error, horizon) in [(8, 6), (5, 5)] {
        assert_eq!(planner.solve(&[0, 1], &error.into(), 2, horizon), Ok(None));
        assert_eq!(
            planner.verify(&[0, 1], &error.into(), 2, horizon, &answer),
            Ok(false)
        );
    }
    let no_reset = reset(None);
    let planner = InterventionEnclosures::new(&model, &no_reset, &margin).unwrap();
    assert_eq!(planner.maximum_initial_error(&[0, 1], 2, 6), Ok(None));
    assert_eq!(planner.solve(&[0, 1], &5.into(), 2, 6), Ok(None));
    assert_eq!(planner.verify(&[0, 1], &5.into(), 2, 6, &answer), Ok(false));
    assert_eq!(
        planner.solve(&[0, 1], &(-1).into(), 2, 6),
        Err(UpdatedEnclosureError::NegativeBound)
    );
}

#[test]
fn a_reachable_completion_bound_must_also_preserve_the_margin() {
    let values = [0, 1].map(BigInt::from);
    let actions = [Intervention {
        cost: 0,
        transitions: vec![step(0, false), step(1, true)],
    }];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let margin = BigInt::from(10);
    let unsafe_after = [ActionEnclosure {
        growth: BigInt::ZERO,
        after: [Some(0.into()), Some(10.into())],
    }];
    let safe_after = [ActionEnclosure {
        growth: BigInt::ZERO,
        after: [Some(0.into()), Some(9.into())],
    }];
    let unsafe_model = InterventionEnclosures::new(&model, &unsafe_after, &margin).unwrap();
    let safe_model = InterventionEnclosures::new(&model, &safe_after, &margin).unwrap();
    assert_eq!(unsafe_model.maximum_initial_error(&[0, 1], 1, 0), Ok(None));
    assert_eq!(
        safe_model.maximum_initial_error(&[0, 1], 1, 0),
        Ok(Some(9.into()))
    );
    let tree = safe_model
        .solve(&[0, 1], &BigInt::ZERO, 1, 0)
        .unwrap()
        .unwrap();
    assert_eq!(tree.cost, 0);
    assert_eq!(
        safe_model.verify_earliest(&[0, 1], &0.into(), 1, &tree),
        Ok(true)
    );
    let earliest = safe_model.solve_earliest(&[0, 1], &0.into(), 1, 0).unwrap();
    assert_eq!(earliest, Some(tree));
    let tree = earliest.unwrap();
    assert_eq!(unsafe_model.solve(&[0, 1], &BigInt::ZERO, 1, 0), Ok(None));
    assert_eq!(
        unsafe_model.verify(&[0, 1], &BigInt::ZERO, 1, 0, &tree),
        Ok(false)
    );
}

#[test]
fn initial_error_threshold_matches_point_search() {
    let values = [0, 1, 0, 1].map(BigInt::from);
    let actions = [
        SupportedIntervention {
            cost: 2,
            transitions: vec![
                vec![step(2, false).unwrap(), step(0, true).unwrap()],
                vec![step(3, false).unwrap(), step(0, true).unwrap()],
                vec![],
                vec![],
            ],
        },
        SupportedIntervention {
            cost: 3,
            transitions: vec![
                vec![step(0, false).unwrap()],
                vec![step(1, true).unwrap()],
                vec![],
                vec![],
            ],
        },
        SupportedIntervention {
            cost: 1,
            transitions: vec![
                vec![],
                vec![],
                vec![step(2, false).unwrap()],
                vec![step(3, true).unwrap()],
            ],
        },
    ];
    let model = InterventionModel::with_supports(&values, &actions, &BigInt::ZERO).unwrap();
    for reset in [None, Some(0), Some(2), Some(8)] {
        let enclosures = [
            ActionEnclosure {
                growth: 1.into(),
                after: [reset.map(BigInt::from), Some(0.into())],
            },
            ActionEnclosure {
                growth: 2.into(),
                after: [None, None],
            },
            ActionEnclosure {
                growth: 2.into(),
                after: [None, None],
            },
        ];
        for margin in [0, 1, 4, 7, 9] {
            let boundary = margin.into();
            let planner = InterventionEnclosures::new(&model, &enclosures, &boundary).unwrap();
            for initial in [&[0, 1][..], &[0], &[2, 3], &[1, 3]] {
                for fuel in 0..=3 {
                    for horizon in 0..=5 {
                        let limit = planner
                            .maximum_initial_error(initial, fuel, horizon)
                            .unwrap();
                        for err in (0..=margin).map(BigInt::from) {
                            assert_eq!(
                                limit.as_ref().is_some_and(|limit| &err <= limit),
                                planner
                                    .solve(initial, &err, fuel, horizon)
                                    .unwrap()
                                    .is_some(),
                                "initial {initial:?}, margin {margin}, reset {reset:?}, fuel {fuel}, horizon {horizon}, error {err}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn earliest_enclosed_plan_matches_a_linear_scan_of_deadlines() {
    let values = [0, 1].map(BigInt::from);
    let actions = [5, 2].map(|cost| Intervention {
        cost,
        transitions: vec![step(0, false), step(1, true)],
    });
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let margin = 10.into();
    let enclosures = [
        ActionEnclosure {
            growth: 0.into(),
            after: [None, None],
        },
        ActionEnclosure {
            growth: 2.into(),
            after: [Some(0.into()), None],
        },
    ];
    let planner = InterventionEnclosures::new(&model, &enclosures, &margin).unwrap();
    for initial in [&[0, 1][..], &[0]] {
        for err in (0..=10).map(BigInt::from) {
            for fuel in 0..=2 {
                for horizon in 0..=6 {
                    let expected = (0..=horizon)
                        .find(|&time| planner.solve(initial, &err, fuel, time).unwrap().is_some());
                    let found = planner
                        .solve_earliest(initial, &err, fuel, horizon)
                        .unwrap();
                    assert_eq!(found.as_ref().map(|solution| solution.cost), expected);
                    if let Some(solution) = found {
                        assert_eq!(
                            planner.verify_earliest(initial, &err, fuel, &solution),
                            Ok(true)
                        );
                    }
                }
            }
        }
    }

    let err = 5.into();
    let first_fit = planner.solve(&[0, 1], &err, 1, 5).unwrap().unwrap();
    assert_eq!(first_fit.cost, 5);
    assert_eq!(planner.verify(&[0, 1], &err, 1, 5, &first_fit), Ok(true));
    assert_eq!(
        planner.verify_earliest(&[0, 1], &err, 1, &first_fit),
        Ok(false)
    );

    let mut best = planner
        .solve_earliest(&[0, 1], &err, 1, 5)
        .unwrap()
        .unwrap();
    best.cost -= 1;
    assert_eq!(planner.verify_earliest(&[0, 1], &err, 1, &best), Ok(false));
}

#[test]
fn initial_error_threshold_uses_unbounded_integer_arithmetic() {
    let values = [0, 1].map(BigInt::from);
    let actions = [Intervention {
        cost: 2,
        transitions: vec![step(0, false), step(1, true)],
    }];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let growth = BigInt::from(1) << 256_usize;
    let margin = &growth * 3_u8;
    let enclosures = [ActionEnclosure {
        growth: growth.clone(),
        after: [None, None],
    }];
    let planner = InterventionEnclosures::new(&model, &enclosures, &margin).unwrap();
    let largest = planner
        .maximum_initial_error(&[0, 1], 1, 2)
        .unwrap()
        .unwrap();
    assert_eq!(largest, &growth - 1_u8);
    assert!(planner.solve(&[0, 1], &largest, 1, 2).unwrap().is_some());
    assert_eq!(planner.solve(&[0, 1], &growth, 1, 2), Ok(None));
}

#[test]
fn intervention_window_replays_the_longest_supported_branch() {
    use inquiry_boundary::intervention_planning::{
        InterventionWindowError, InterventionWindowPlan,
    };
    let values = [0, 1, 2, 3].map(BigInt::from);
    let actions = [
        SupportedIntervention {
            cost: 2,
            transitions: vec![
                vec![step(0, false).unwrap(), step(2, true).unwrap()],
                vec![step(0, false).unwrap(), step(3, true).unwrap()],
                vec![],
                vec![],
            ],
        },
        SupportedIntervention {
            cost: 4,
            transitions: vec![
                vec![],
                vec![],
                vec![step(2, false).unwrap()],
                vec![step(3, true).unwrap()],
            ],
        },
    ];
    let model = InterventionModel::with_supports(&values, &actions, &BigInt::ZERO).unwrap();
    let initial = [0, 1];
    let window = |margin, horizon| CorrectionWindow {
        initial: &values[1],
        growth: &values[2],
        margin,
        horizon,
    };
    let last = BigInt::from(14);
    let borderline = BigInt::from(13);
    let negative = BigInt::from(-1);
    let plan = model
        .solve_within_window(&initial, 2, window(&last, 100))
        .unwrap();
    let InterventionWindowPlan::Feasible {
        last_tick,
        mut solution,
    } = plan
    else {
        panic!("two actions should fit at six ticks");
    };
    assert_eq!((last_tick, solution.cost), (6, 6));
    assert_eq!(
        model.verify_within_window(&initial, 2, window(&last, 100), &solution),
        Ok(true)
    );
    assert_eq!(
        model.verify_within_window(&initial, 2, window(&borderline, 100), &solution),
        Ok(false)
    );
    assert_eq!(
        model.solve_within_window(&initial, 2, window(&borderline, 100)),
        Ok(InterventionWindowPlan::NoPlanWithinWindow { last_tick: 5 })
    );
    assert_eq!(
        model.solve_within_window(&initial, 2, window(&last, 5)),
        Ok(InterventionWindowPlan::NoPlanWithinWindow { last_tick: 5 })
    );
    assert_eq!(
        model.solve_within_window(&initial, 1, window(&last, 100)),
        Ok(InterventionWindowPlan::NoPlanWithinWindow { last_tick: 6 })
    );
    assert_eq!(
        model.solve_within_window(&initial, 2, window(&values[1], 100)),
        Ok(InterventionWindowPlan::MarginExhaustedAtStart)
    );
    assert_eq!(
        model.solve_within_window(&initial, 2, window(&negative, 100)),
        Err(InterventionWindowError::NegativeEnclosure)
    );
    solution.cost = 2;
    assert_eq!(
        model.verify_within_window(&initial, 2, window(&last, 100), &solution),
        Ok(false)
    );
    if let InterventionPlan::Act { yes, .. } = &mut solution.plan {
        *yes = None;
    } else {
        panic!("the first action must branch");
    }
    assert_eq!(
        model.verify_within_window(&initial, 2, window(&last, 100), &solution),
        Ok(false)
    );
}

fn step(successor: usize, answer: bool) -> Option<Transition> {
    Some(Transition { successor, answer })
}

#[test]
fn constant_observation_can_enable_a_safe_follow_up() {
    let values = [0, 1, 0, 1].map(BigInt::from);
    let actions = [
        Intervention {
            cost: 0,
            transitions: vec![step(2, false), step(3, false), None, None],
        },
        Intervention {
            cost: 2,
            transitions: vec![step(0, false), None, step(2, false), step(3, true)],
        },
        Intervention {
            cost: 0,
            transitions: vec![
                step(0, false),
                step(1, false),
                step(2, false),
                step(3, false),
            ],
        },
    ];
    let tolerance = BigInt::ZERO;
    let model = InterventionModel::new(&values, &actions, &tolerance).unwrap();
    assert_eq!(model.solve(&[0, 1], 1, 2), Ok(None));
    assert_eq!(
        model.unbounded(&[0, 1]),
        Ok(UnboundedIntervention::Reachable { max_actions: 2 }),
    );
    assert_eq!(model.solve(&[0, 1], 2, 1), Ok(None));
    let result = model.solve(&[0, 1], 2, 2).unwrap().unwrap();
    assert_eq!(
        result,
        InterventionSolution {
            cost: 2,
            plan: InterventionPlan::Act {
                action: 0,
                yes: None,
                no: Some(Box::new(InterventionPlan::Act {
                    action: 1,
                    no: Some(Box::new(InterventionPlan::Answer(0.into()))),
                    yes: Some(Box::new(InterventionPlan::Answer(2.into()))),
                })),
            },
        }
    );
    assert_eq!(model.verify(&[0, 1], 2, 2, &result), Ok(true));
    assert_eq!(model.verify(&[0, 1], 1, 2, &result), Ok(false));
    let InterventionPlan::Act { no, .. } = result.plan else {
        unreachable!()
    };
    let forbidden = InterventionSolution {
        cost: 2,
        plan: *no.unwrap(),
    };
    assert_eq!(model.verify(&[0, 1], 2, 2, &forbidden), Ok(false));
    assert_eq!(
        model.solve(&[0, 1], 65, 2),
        Err(InterventionError::HorizonLimit)
    );
}

#[test]
fn converging_successors_change_the_answer_contract() {
    let values = [-2, 4].map(BigInt::from);
    let actions = [Intervention {
        cost: usize::MAX,
        transitions: vec![step(1, false), step(1, false)],
    }];
    let tolerance = BigInt::ZERO;
    let model = InterventionModel::new(&values, &actions, &tolerance).unwrap();
    let result = model.solve(&[0, 1], 1, usize::MAX).unwrap().unwrap();
    assert_eq!(result.cost, usize::MAX);
    assert_eq!(model.verify(&[0, 1], 1, usize::MAX, &result), Ok(true));
    let wrong = InterventionSolution {
        cost: usize::MAX,
        plan: InterventionPlan::Act {
            action: 0,
            no: Some(Box::new(InterventionPlan::Answer((-4).into()))),
            yes: None,
        },
    };
    assert_eq!(model.verify(&[0, 1], 1, usize::MAX, &wrong), Ok(false));
}

fn exhaustive(belief: &[usize], actions: &[Intervention], depth: usize, budget: usize) -> bool {
    belief.iter().all(|state| *state == belief[0])
        || depth > 0
            && actions.iter().any(|action| {
                action.cost <= budget
                    && belief
                        .iter()
                        .all(|&state| action.transitions[state].is_some())
                    && [false, true].into_iter().all(|answer| {
                        let child: Vec<_> = belief
                            .iter()
                            .filter_map(|&state| action.transitions[state])
                            .filter(|transition| transition.answer == answer)
                            .map(|transition| transition.successor)
                            .collect();
                        child.is_empty()
                            || exhaustive(&child, actions, depth - 1, budget - action.cost)
                    })
            })
}

#[test]
fn small_dynamic_beliefs_match_an_independent_exhaustive_search() {
    let options = [
        None,
        step(0, false),
        step(0, true),
        step(1, false),
        step(1, true),
    ];
    let values = [0.into(), 1.into()];
    let tolerance = BigInt::ZERO;
    for a in 0..25 {
        for b in 0..25 {
            let actions = [
                Intervention {
                    cost: 0,
                    transitions: vec![options[a / 5], options[a % 5]],
                },
                Intervention {
                    cost: 1,
                    transitions: vec![options[b / 5], options[b % 5]],
                },
            ];
            let model = InterventionModel::new(&values, &actions, &tolerance).unwrap();
            let certificate = model.minimum_cost_certificate();
            assert!(model.verify_cost_certificate(&certificate));
            let expected = (0..=3).find(|&budget| exhaustive(&[0, 1], &actions, 3, budget));
            assert_eq!(
                model
                    .cost_label(&[0, 1], &certificate)
                    .unwrap()
                    .map(|label| label.cost),
                expected.map(|cost| cost as u128),
            );
            match model.unbounded(&[0, 1]).unwrap() {
                UnboundedIntervention::Reachable { max_actions } => {
                    let exact = (0..=3).find(|&n| exhaustive(&[0, 1], &actions, n, 3));
                    assert_eq!(Some(max_actions), exact);
                }
                UnboundedIntervention::Refused(proof) => {
                    assert!(!exhaustive(&[0, 1], &actions, 3, 3));
                    assert_eq!(model.verify_refusal(&[0, 1], &proof), Ok(true));
                }
            }
            for depth in 0..=2 {
                let exact = (0..=2).find(|&budget| exhaustive(&[0, 1], &actions, depth, budget));
                let result = model.solve(&[0, 1], depth, 2).unwrap();
                assert_eq!(result.as_ref().map(|x| x.cost), exact);
                if let Some(solution) = result {
                    assert_eq!(model.verify(&[0, 1], depth, 2, &solution), Ok(true));
                }
            }
        }
    }
}

#[test]
fn minimum_cost_can_take_more_actions_and_rejects_a_cyclic_witness() {
    let values = [0, 1, 0, 1].map(BigInt::from);
    let actions = [
        Intervention {
            cost: 10,
            transitions: vec![step(0, false), step(1, true), None, None],
        },
        Intervention {
            cost: 1,
            transitions: vec![step(2, false), step(3, false), None, None],
        },
        Intervention {
            cost: 1,
            transitions: vec![None, None, step(2, false), step(3, true)],
        },
        Intervention {
            cost: 0,
            transitions: vec![step(0, false), step(1, false), None, None],
        },
    ];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    assert_eq!(model.solve(&[0, 1], 1, 10).unwrap().unwrap().cost, 10);
    let mut certificate = model.minimum_cost_certificate();
    assert!(model.verify_cost_certificate(&certificate));
    let label = model.cost_label(&[0, 1], &certificate).unwrap().unwrap();
    assert_eq!((label.cost, label.action), (2, Some(1)));
    certificate.beliefs[3].as_mut().unwrap().action = Some(3);
    assert!(!model.verify_cost_certificate(&certificate));
    certificate.beliefs[3] = Some(label);
    certificate.beliefs[3].as_mut().unwrap().cost += 1;
    assert!(!model.verify_cost_certificate(&certificate));
    certificate.beliefs[3] = None;
    assert!(!model.verify_cost_certificate(&certificate));
}

#[test]
fn minimum_cost_can_exceed_the_bounded_solver_machine_budget() {
    let values = [0, 1, 0, 1].map(BigInt::from);
    let actions = [
        Intervention {
            cost: usize::MAX,
            transitions: vec![step(2, false), step(3, false), None, None],
        },
        Intervention {
            cost: usize::MAX,
            transitions: vec![None, None, step(2, false), step(3, true)],
        },
    ];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    assert_eq!(model.solve(&[0, 1], 2, usize::MAX), Ok(None));
    let certificate = model.minimum_cost_certificate();
    assert!(model.verify_cost_certificate(&certificate));
    assert_eq!(
        model
            .cost_label(&[0, 1], &certificate)
            .unwrap()
            .unwrap()
            .cost,
        2 * usize::MAX as u128,
    );
}

#[test]
fn ambiguous_successors_with_the_same_answer_stay_in_the_belief() {
    let values = [0, 1, 2, 3].map(BigInt::from);
    let preparation = |extra| {
        let mut outcomes = vec![step(2, false).unwrap(), step(2, false).unwrap()];
        if extra {
            outcomes.push(step(3, false).unwrap());
        }
        SupportedIntervention {
            cost: 2,
            transitions: vec![outcomes, vec![step(2, false).unwrap()], vec![], vec![]],
        }
    };
    let follow_up = || SupportedIntervention {
        cost: 5,
        transitions: vec![
            vec![],
            vec![],
            vec![step(2, false).unwrap()],
            vec![step(3, true).unwrap()],
        ],
    };
    let narrow = InterventionModel::with_supports(
        &values,
        &[preparation(false), follow_up()],
        &BigInt::ZERO,
    )
    .unwrap();
    let short = narrow.solve(&[0, 1], 1, 2).unwrap().unwrap();
    assert_eq!(short.cost, 2);
    let wide =
        InterventionModel::with_supports(&values, &[preparation(true), follow_up()], &BigInt::ZERO)
            .unwrap();
    assert_eq!(wide.verify(&[0, 1], 2, 7, &short), Ok(false));
    assert_eq!(wide.solve(&[0, 1], 1, 7), Ok(None));
    let answer = wide.solve(&[0, 1], 2, 7).unwrap().unwrap();
    assert_eq!(answer.cost, 7);
    assert_eq!(wide.verify(&[0, 1], 2, 7, &answer), Ok(true));
    let both = wide.minimum_cost_certificate();
    assert!(wide.verify_cost_certificate(&both));
    assert_eq!(wide.cost_label(&[0, 1], &both).unwrap().unwrap().cost, 7);

    let stuck =
        InterventionModel::with_supports(&values, &[preparation(true)], &BigInt::ZERO).unwrap();
    let UnboundedIntervention::Refused(refusal) = stuck.unbounded(&[0, 1]).unwrap() else {
        panic!("the two successors require different answers");
    };
    assert_eq!(stuck.verify_refusal(&[0, 1], &refusal), Ok(true));
}

#[test]
fn support_of_one_state_can_reach_both_answers() {
    let values = [0, 1].map(BigInt::from);
    let actions = [SupportedIntervention {
        cost: 4,
        transitions: vec![
            vec![step(0, false).unwrap(), step(1, true).unwrap()],
            vec![step(1, true).unwrap()],
        ],
    }];
    let model = InterventionModel::with_supports(&values, &actions, &BigInt::ZERO).unwrap();
    let answer = model.solve(&[0, 1], 1, 4).unwrap().unwrap();
    assert_eq!(
        answer,
        InterventionSolution {
            cost: 4,
            plan: InterventionPlan::Act {
                action: 0,
                no: Some(Box::new(InterventionPlan::Answer(0.into()))),
                yes: Some(Box::new(InterventionPlan::Answer(2.into()))),
            },
        }
    );
    assert_eq!(model.verify(&[0, 1], 1, 4, &answer), Ok(true));
    let bad = [SupportedIntervention {
        cost: 0,
        transitions: vec![vec![step(2, false).unwrap()], vec![]],
    }];
    assert!(matches!(
        InterventionModel::with_supports(&values, &bad, &BigInt::ZERO),
        Err(InterventionError::InvalidModel),
    ));
}

#[test]
fn abstraction_lifts_a_plan_prunes_extra_outcomes_and_replays_concrete_cost() {
    let values = [1, 9, 1, 1].map(BigInt::from);
    let representatives = [0, 10, 0].map(BigInt::from);
    let tolerance = BigInt::from(2);
    let detailed = [Intervention {
        cost: 3,
        transitions: vec![step(2, false), step(3, false), None, None],
    }];
    let support = |cost, first, second| {
        [SupportedIntervention {
            cost,
            transitions: vec![first, second, vec![]],
        }]
    };
    let no = step(2, false).unwrap();
    let yes = step(1, true).unwrap();
    let project = [0, 1, 2, 2];
    let concrete = InterventionModel::new(&values, &detailed, &tolerance).unwrap();
    let abstract_model = InterventionModel::with_supports(
        &representatives,
        &support(5, vec![no, yes], vec![no]),
        &BigInt::ZERO,
    )
    .unwrap();
    let lifting = InterventionAbstraction::new(&concrete, &abstract_model, &project).unwrap();
    assert_eq!(lifting.solve(&[0, 1], 1, 4), Ok(None));
    let result = lifting.solve(&[0, 1], 1, 5).unwrap().unwrap();
    assert_eq!(
        result,
        InterventionSolution {
            cost: 3,
            plan: InterventionPlan::Act {
                action: 0,
                no: Some(Box::new(InterventionPlan::Answer(0.into()))),
                yes: None,
            },
        }
    );
    assert_eq!(concrete.verify(&[0, 1], 1, 3, &result), Ok(true));

    let overly_broad = InterventionModel::with_supports(
        &representatives,
        &support(5, vec![no, step(1, false).unwrap()], vec![no]),
        &BigInt::ZERO,
    )
    .unwrap();
    let lifting = InterventionAbstraction::new(&concrete, &overly_broad, &project).unwrap();
    assert_eq!(lifting.solve(&[0, 1], 1, 5), Ok(None));
    assert!(concrete.solve(&[0, 1], 1, 3).unwrap().is_some());

    for (actions, expected) in [
        (
            support(2, vec![no], vec![no]),
            AbstractionError::ActionCost { action: 0 },
        ),
        (
            support(5, vec![yes], vec![no]),
            AbstractionError::MissingOutcome {
                action: 0,
                state: 0,
                answer: false,
            },
        ),
    ] {
        let candidate =
            InterventionModel::with_supports(&representatives, &actions, &BigInt::ZERO).unwrap();
        assert_eq!(
            InterventionAbstraction::new(&concrete, &candidate, &project).err(),
            Some(expected)
        );
    }
    let forbidden = InterventionModel::new(
        &values,
        &[Intervention {
            cost: 3,
            transitions: vec![step(2, false), None, None, None],
        }],
        &tolerance,
    )
    .unwrap();
    assert_eq!(
        InterventionAbstraction::new(&forbidden, &abstract_model, &project).err(),
        Some(AbstractionError::Forbidden {
            action: 0,
            state: 1
        }),
    );
    let tight = InterventionModel::new(&values, &detailed, &BigInt::ZERO).unwrap();
    assert_eq!(
        InterventionAbstraction::new(&tight, &abstract_model, &project).err(),
        Some(AbstractionError::Tolerance { state: 0 }),
    );
}

#[test]
fn computes_the_coarsest_quotient_after_successor_splits_propagate() {
    let values = [0, 0, 0, 0, 1, 0].map(BigInt::from);
    let actions = [Intervention {
        cost: 2,
        transitions: vec![
            step(2, false),
            step(3, false),
            step(4, false),
            None,
            None,
            step(4, false),
        ],
    }];
    let concrete = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let computed = concrete.coarsest_quotient();
    assert_eq!(computed.projection(), &[0, 1, 2, 3, 4, 2]);
    let model = computed.model();
    let exact = InterventionQuotient::new(&concrete, &model, computed.projection()).unwrap();
    assert_eq!(exact.minimum_cost(&[2, 5]), Ok(Some(0)));
    assert_eq!(exact.minimum_cost(&[0, 1]), Ok(Some(0)));
    assert_eq!(exact.minimum_cost(&[0, 4]), Ok(None));
}

#[test]
fn reports_and_replays_the_first_propagated_split() {
    let values = [0, 0, 0, 0, 1].map(BigInt::from);
    let actions = [Intervention {
        cost: 2,
        transitions: vec![step(2, false), step(3, false), step(4, false), None, None],
    }];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let first = InterventionDistinction::Outcome {
        round: 2,
        action: 0,
        answer: false,
        successor_block: 1,
        from_first: true,
    };
    assert_eq!(model.distinguish_states(0, 1), Ok(Some(first)));
    assert_eq!(model.verify_distinction(0, 1, first), Ok(true));
    assert_eq!(model.verify_distinction(1, 0, first), Ok(false));
    for (round, action, answer, block, side) in [
        (1, 0, false, 1, false),
        (3, 0, false, 1, false),
        (2, 1, false, 1, false),
        (2, 0, true, 1, false),
        (2, 0, false, usize::MAX, false),
        (2, 0, false, 1, false),
    ] {
        assert_eq!(
            model.verify_distinction(
                0,
                1,
                InterventionDistinction::Outcome {
                    round,
                    action,
                    answer,
                    successor_block: block,
                    from_first: side,
                }
            ),
            Ok(false)
        );
    }
    assert_eq!(
        model.distinguish_states(0, 4),
        Ok(Some(InterventionDistinction::Value))
    );
    assert_eq!(
        model.verify_distinction(0, 4, InterventionDistinction::Value),
        Ok(true)
    );
    assert_eq!(
        model.verify_distinction(0, 1, InterventionDistinction::Value),
        Ok(false)
    );
    assert_eq!(model.distinguish_states(2, 2), Ok(None));
    assert_eq!(
        model.distinguish_states(2, 5),
        Err(InterventionError::InvalidBelief)
    );
}

#[test]
fn computed_quotient_agrees_with_exhaustive_exact_partitions_on_three_states() {
    let values = [0, 0, 0].map(BigInt::from);
    let options = [
        None,
        step(0, false),
        step(1, false),
        step(2, false),
        step(0, true),
        step(1, true),
        step(2, true),
    ];
    let partitions = [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]];
    for a in options {
        for b in options {
            for c in options {
                let table = [a, b, c];
                let cost = 3;
                let concrete = InterventionModel::new(
                    &values,
                    &[Intervention {
                        cost,
                        transitions: table.to_vec(),
                    }],
                    &BigInt::ZERO,
                )
                .unwrap();
                let computed = concrete.coarsest_quotient();
                let model = computed.model();
                assert!(
                    InterventionQuotient::new(&concrete, &model, computed.projection()).is_ok()
                );
                for s in 0..3 {
                    for t in 0..3 {
                        let evidence = concrete.distinguish_states(s, t).unwrap();
                        assert_eq!(
                            evidence.is_none(),
                            computed.projection()[s] == computed.projection()[t]
                        );
                        if let Some(evidence) = evidence {
                            assert_eq!(concrete.verify_distinction(s, t, evidence), Ok(true));
                        }
                    }
                }
                for candidate in partitions {
                    let project = |entry: Option<Transition>| {
                        entry.map(|step| (candidate[step.successor], step.answer))
                    };
                    let exact = (0..3).all(|s| {
                        (0..3).all(|t| {
                            candidate[s] != candidate[t] || project(table[s]) == project(table[t])
                        })
                    });
                    if exact {
                        for s in 0..3 {
                            for t in 0..3 {
                                if candidate[s] == candidate[t] {
                                    assert_eq!(computed.projection()[s], computed.projection()[t]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn exact_quotient_preserves_cost_and_refusal_for_every_initial_belief() {
    let concrete_values = [0, 0, 1, 2].map(BigInt::from);
    let quotient_values = [0, 1, 2].map(BigInt::from);
    let project = [0, 0, 1, 2];
    let no = step(0, false).unwrap();
    let yes = step(2, true).unwrap();
    let concrete_actions = [SupportedIntervention {
        cost: 3,
        transitions: vec![vec![no], vec![step(1, false).unwrap()], vec![yes], vec![]],
    }];
    let quotient_actions = [SupportedIntervention {
        cost: 3,
        transitions: vec![vec![no], vec![step(1, true).unwrap()], vec![]],
    }];
    for tolerance in [0, 1, 2].map(BigInt::from) {
        let concrete =
            InterventionModel::with_supports(&concrete_values, &concrete_actions, &tolerance)
                .unwrap();
        let quotient =
            InterventionModel::with_supports(&quotient_values, &quotient_actions, &tolerance)
                .unwrap();
        let exact = InterventionQuotient::new(&concrete, &quotient, &project).unwrap();
        let certificate = concrete.minimum_cost_certificate();
        for mask in 1..16 {
            let initial: Vec<_> = (0..4).filter(|state| mask & (1 << state) != 0).collect();
            assert_eq!(
                exact.minimum_cost(&initial).unwrap(),
                concrete
                    .cost_label(&initial, &certificate)
                    .unwrap()
                    .map(|label| label.cost),
            );
            for horizon in 0..=2 {
                for budget in [0, 2, 3, 6] {
                    let lifted = exact.solve(&initial, horizon, budget).unwrap();
                    let detailed = concrete.solve(&initial, horizon, budget).unwrap();
                    assert_eq!(
                        lifted.as_ref().map(|x| x.cost),
                        detailed.as_ref().map(|x| x.cost)
                    );
                    if let Some(plan) = lifted {
                        assert_eq!(concrete.verify(&initial, horizon, budget, &plan), Ok(true));
                    }
                }
            }
        }
        let extra = [SupportedIntervention {
            cost: 3,
            transitions: vec![
                vec![no, step(1, true).unwrap()],
                vec![step(1, true).unwrap()],
                vec![],
            ],
        }];
        let coarse =
            InterventionModel::with_supports(&quotient_values, &extra, &tolerance).unwrap();
        assert!(InterventionAbstraction::new(&concrete, &coarse, &project).is_ok());
        assert_eq!(
            InterventionQuotient::new(&concrete, &coarse, &project).err(),
            Some(QuotientError::DifferentOutcomes {
                action: 0,
                state: 0,
                answer: true
            }),
        );
    }
}

#[test]
fn refusal_requires_reachable_losing_children_and_cannot_include_a_leaf() {
    let values = [0, 1, 0].map(BigInt::from);
    let actions = [
        Intervention {
            cost: 0,
            transitions: vec![step(2, false), step(1, false), step(0, false)],
        },
        Intervention {
            cost: 0,
            transitions: vec![step(0, false), None, step(2, false)],
        },
    ];
    let model = InterventionModel::new(&values, &actions, &BigInt::ZERO).unwrap();
    let UnboundedIntervention::Refused(proof) = model.unbounded(&[0, 1]).unwrap() else {
        panic!("the constant answer only alternates two losing beliefs");
    };
    assert_eq!(model.verify_refusal(&[0, 1], &proof), Ok(true));
    for beliefs in [
        vec![3],
        vec![6],
        vec![3, 6, 1],
        vec![3, 6, 0],
        vec![3, 6, 8],
    ] {
        assert_eq!(
            model.verify_refusal(&[0, 1], &InterventionRefusal { beliefs }),
            Ok(false),
        );
    }
    assert_eq!(
        model.verify_refusal(
            &[0, 1],
            &InterventionRefusal {
                beliefs: vec![3, 6]
            }
        ),
        Ok(true),
    );
    assert_eq!(
        model.unbounded(&[0, 2]),
        Ok(UnboundedIntervention::Reachable { max_actions: 0 })
    );
}
