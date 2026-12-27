use inquiry_boundary::adaptive_queries::{
    optimal_correction_plan, optimal_queries, query_obstruction, CorrectionPlan,
    CorrectionPlanError, CorrectionWindow, Plan, QueryError, QueryObstruction,
};
use inquiry_boundary::BigInt;

fn test_depth(
    plan: &Plan,
    queries: &[Vec<bool>],
    world: usize,
    value: i32,
    tolerance: i32,
) -> usize {
    match plan {
        Plan::Answer(twice_value) => {
            let error = BigInt::from(2 * value) - twice_value;
            assert!(error >= BigInt::from(-tolerance) && error <= BigInt::from(tolerance));
            0
        }
        Plan::Ask { query, no, yes } => {
            let branch = if queries[*query][world] { yes } else { no };
            1 + test_depth(branch, queries, world, value, tolerance)
        }
    }
}

fn possible(
    values: &[i32],
    queries: &[Vec<bool>],
    states: &[usize],
    tolerance: i32,
    depth: usize,
) -> bool {
    if states.iter().all(|&x| {
        states
            .iter()
            .all(|&y| (values[x] - values[y]).abs() <= tolerance)
    }) {
        return true;
    }
    depth > 0
        && queries.iter().any(|row| {
            [false, true].into_iter().all(|answer| {
                let child: Vec<_> = states
                    .iter()
                    .copied()
                    .filter(|&state| row[state] == answer)
                    .collect();
                possible(values, queries, &child, tolerance, depth - 1)
            })
        })
}

#[test]
fn only_a_forbidden_query_can_split_the_obstruction_pair() {
    let values = [5, -1].map(BigInt::from);
    let queries = [vec![false, false], vec![false, true]];
    let permitted = [true, false];
    let witness = query_obstruction(&values, &queries, &5.into(), &permitted)
        .unwrap()
        .unwrap();
    assert_eq!(witness, QueryObstruction { lower: 1, upper: 0 });
    assert_eq!(
        witness.verify(&values, &queries, &5.into(), &permitted),
        Ok(true)
    );
    assert_eq!(
        witness.verify(&values, &queries, &5.into(), &[true, true]),
        Ok(false)
    );
    assert_eq!(
        witness.verify(&values, &queries, &6.into(), &permitted),
        Ok(false)
    );
    assert_eq!(
        query_obstruction(&values, &queries, &6.into(), &permitted),
        Ok(None)
    );
    assert_eq!(
        query_obstruction(&values, &queries, &5.into(), &[true, true]),
        Ok(None)
    );
    let bad = QueryObstruction {
        lower: 10,
        upper: 0,
    };
    assert_eq!(
        bad.verify(&values, &queries, &5.into(), &permitted),
        Ok(false)
    );
}

#[test]
fn absence_of_an_obstruction_matches_full_panel_feasibility() {
    let tables: Vec<Vec<bool>> = (0..8)
        .map(|bits| (0..3).map(|i| bits & (1 << i) != 0).collect())
        .collect();
    let values = [-2, 0, 3].map(BigInt::from);
    for first in &tables {
        for second in &tables {
            let queries = [first.clone(), second.clone()];
            for allowed in [[false, false], [true, false], [false, true], [true, true]] {
                let panel: Vec<_> = queries
                    .iter()
                    .zip(allowed)
                    .filter(|(_, enabled)| *enabled)
                    .map(|(row, _)| row.clone())
                    .collect();
                for tolerance in 0..=5 {
                    let tolerance = BigInt::from(tolerance);
                    let witness =
                        query_obstruction(&values, &queries, &tolerance, &allowed).unwrap();
                    let feasible = possible(
                        &[-2, 0, 3],
                        &panel,
                        &[0, 1, 2],
                        i32::try_from(&tolerance).unwrap(),
                        panel.len(),
                    );
                    assert_eq!(feasible, witness.is_none());
                    if let Some(pair) = witness {
                        assert_eq!(
                            pair.verify(&values, &queries, &tolerance, &allowed),
                            Ok(true)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn adaptive_two_fixed_three() {
    let values = [0, 1, 2, 3];
    let queries = vec![
        vec![false, false, true, true],
        vec![false, true, false, false],
        vec![false, false, false, true],
    ];
    let solution = optimal_queries(&values.map(BigInt::from), &queries, &BigInt::ZERO)
        .unwrap()
        .unwrap();
    assert_eq!(solution.depth, 2);
    for (world, value) in values.into_iter().enumerate() {
        assert_eq!(test_depth(&solution.plan, &queries, world, value, 0), 2);
    }
    let identifies = |skipped: Option<usize>| {
        (0..4).all(|x| {
            (0..x).all(|y| {
                queries
                    .iter()
                    .enumerate()
                    .any(|(q, row)| Some(q) != skipped && row[x] != row[y])
            })
        })
    };
    assert!(identifies(None));
    assert!((0..3).all(|q| !identifies(Some(q))));
}

#[test]
fn timed_plan_preserves_strict_margin_on_every_branch() {
    let values = [0, 1, 2, 3].map(BigInt::from);
    let queries = [
        vec![false, false, true, true],
        vec![false, true, false, false],
        vec![false, false, false, true],
    ];
    let durations = [Some(2), Some(1), Some(4)];
    let solve = |margin: i32, horizon, durations: &[Option<usize>]| {
        optimal_correction_plan(
            &values,
            &queries,
            &BigInt::ZERO,
            durations,
            CorrectionWindow {
                initial: &1.into(),
                growth: &2.into(),
                margin: &margin.into(),
                horizon,
            },
        )
    };
    let CorrectionPlan::Feasible {
        last_tick,
        completion_tick,
        plan,
    } = solve(14, 100, &durations).unwrap()
    else {
        panic!("the four-world plan should fit");
    };
    assert_eq!((last_tick, completion_tick), (6, 6));
    for (world, value) in values.iter().enumerate() {
        let mut branch = &plan;
        let mut elapsed = 0;
        while let Plan::Ask { query, no, yes } = branch {
            elapsed += durations[*query].unwrap();
            branch = if queries[*query][world] { yes } else { no };
        }
        assert_eq!(*branch, Plan::Answer(value * 2_u8));
        assert!(1 + 2 * elapsed < 14 && elapsed <= completion_tick);
    }
    assert_eq!(
        solve(13, 100, &durations),
        Ok(CorrectionPlan::NoPlanWithinWindow { last_tick: 5 })
    );
    assert_eq!(
        solve(14, 5, &durations),
        Ok(CorrectionPlan::NoPlanWithinWindow { last_tick: 5 })
    );
    assert_eq!(
        solve(14, 100, &[None, Some(1), Some(4)]),
        Ok(CorrectionPlan::NoPlanWithinWindow { last_tick: 6 })
    );
    assert_eq!(
        solve(1, 100, &durations),
        Ok(CorrectionPlan::MarginExhaustedAtStart)
    );
}

#[test]
fn correction_window_handles_zero_growth_and_machine_time_limits() {
    let values = [0, 1, 2].map(BigInt::from);
    let queries = [vec![true, false, false], vec![false, true, false]];
    let solve = |durations: &[Option<usize>], horizon| {
        optimal_correction_plan(
            &values,
            &queries,
            &BigInt::ZERO,
            durations,
            CorrectionWindow {
                initial: &BigInt::ZERO,
                growth: &BigInt::ZERO,
                margin: &1.into(),
                horizon,
            },
        )
    };
    assert!(matches!(
        solve(&[Some(0), Some(0)], 0),
        Ok(CorrectionPlan::Feasible {
            completion_tick: 0,
            last_tick: 0,
            ..
        })
    ));
    assert!(matches!(
        solve(&[Some(usize::MAX), Some(0)], usize::MAX),
        Ok(CorrectionPlan::Feasible {
            completion_tick: usize::MAX,
            ..
        })
    ));
    assert_eq!(
        solve(&[Some(usize::MAX), Some(1)], usize::MAX),
        Ok(CorrectionPlan::NoPlanWithinWindow {
            last_tick: usize::MAX
        })
    );
    assert_eq!(
        optimal_correction_plan(
            &values,
            &queries,
            &BigInt::ZERO,
            &[Some(0), Some(0)],
            CorrectionWindow {
                initial: &0.into(),
                growth: &(-1).into(),
                margin: &1.into(),
                horizon: 0
            },
        ),
        Err(CorrectionPlanError::NegativeEnclosure),
    );
}

#[test]
fn timed_search_matches_direct_three_world_costs() {
    let values = [0, 1, 2].map(BigInt::from);
    let queries = [
        vec![true, false, false],
        vec![false, true, false],
        vec![false, false, true],
    ];
    let costs = [None, Some(0), Some(1), Some(3)];
    for a in costs {
        for b in costs {
            for c in costs {
                let durations = [a, b, c];
                // Exact identification takes two different tests on the hardest
                // world. Any two available singleton tests distinguish all worlds.
                let mut allowed: Vec<_> = durations.into_iter().flatten().collect();
                allowed.sort_unstable();
                let best = allowed.get(1).map(|second| allowed[0] + second);
                for horizon in 0..=6 {
                    let result = optimal_correction_plan(
                        &values,
                        &queries,
                        &BigInt::ZERO,
                        &durations,
                        CorrectionWindow {
                            initial: &0.into(),
                            growth: &1.into(),
                            margin: &4.into(),
                            horizon,
                        },
                    )
                    .unwrap();
                    let deadline = horizon.min(3);
                    match (best.filter(|&time| time <= deadline), result) {
                        (
                            Some(best),
                            CorrectionPlan::Feasible {
                                completion_tick,
                                last_tick,
                                ..
                            },
                        ) => {
                            assert_eq!((completion_tick, last_tick), (best, deadline));
                        }
                        (None, CorrectionPlan::NoPlanWithinWindow { last_tick }) => {
                            assert_eq!(last_tick, deadline)
                        }
                        (expected, result) => panic!("expected {expected:?}, received {result:?}"),
                    }
                }
            }
        }
    }
}

#[test]
fn distinguishes_refusal_invalid_input_and_a_half_integer_leaf() {
    let values = [0.into(), 1.into()];
    assert_eq!(optimal_queries(&values, &[], &BigInt::ZERO), Ok(None));
    let solution = optimal_queries(&values, &[], &1.into()).unwrap().unwrap();
    assert_eq!(solution.depth, 0);
    assert_eq!(solution.plan, Plan::Answer(1.into()));
    assert_eq!(
        optimal_queries(&values, &[], &(-1).into()),
        Err(QueryError::NegativeTolerance)
    );
    assert_eq!(
        optimal_queries(&values, &[vec![true]], &1.into()),
        Err(QueryError::InvalidTable)
    );
}

#[test]
fn three_world_models_match_bounded_plan_search() {
    let tables: Vec<Vec<bool>> = (0..8)
        .map(|bits| (0..3).map(|i| bits & (1 << i) != 0).collect())
        .collect();
    for values in &tables {
        let values: Vec<_> = values.iter().map(|&bit| 2 * i32::from(bit)).collect();
        let exact: Vec<_> = values.iter().copied().map(BigInt::from).collect();
        for first in &tables {
            for second in &tables {
                let queries = [first.clone(), second.clone()];
                for tolerance in [0, 1, 2] {
                    let expected = (0..=2)
                        .find(|&depth| possible(&values, &queries, &[0, 1, 2], tolerance, depth));
                    let actual = optimal_queries(&exact, &queries, &tolerance.into()).unwrap();
                    assert_eq!(actual.as_ref().map(|s| s.depth), expected);
                    if let Some(solution) = actual {
                        let observed = values
                            .iter()
                            .enumerate()
                            .map(|(world, &value)| {
                                test_depth(&solution.plan, &queries, world, value, tolerance)
                            })
                            .max();
                        assert_eq!(observed, expected);
                    }
                }
            }
        }
    }
}
