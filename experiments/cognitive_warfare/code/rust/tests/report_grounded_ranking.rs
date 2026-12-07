use inquiry_boundary::report_grounded_ranking::{
    rank_trace, verify_collision, verify_trace_rank, AdmissionFailure, AdmissionStep,
    FailedAdmission, HoldSyncError, HoldSyncRefusal, ReportCollision, ReportOrder,
    ReportOrderError, UnknownReport,
};
use std::collections::HashMap;

#[test]
fn hold_and_sync_attains_the_serial_refusal_deadline() {
    for count in 1..=8 {
        let reports: Vec<_> = (0..count).collect();
        let table: Vec<Vec<_>> = reports
            .iter()
            .map(|a| reports.iter().map(|b| a > b).collect())
            .collect();
        let order = ReportOrder::from_state_table(&reports, &table).unwrap();
        for hold in 0..=6 {
            let windows: Vec<_> = (0..count)
                .map(|attempt| vec![(attempt + 1).min(count - 1); hold + 1])
                .collect();
            let attempts: Vec<_> = windows.iter().map(Vec::as_slice).collect();
            assert_eq!(
                order.first_hold_sync_refusal(&0, hold, &attempts[..count - 1]),
                Ok(None)
            );
            assert_eq!(
                order.first_hold_sync_refusal(&0, hold, &attempts),
                Ok(Some(HoldSyncRefusal {
                    attempt: count - 1,
                    decision_tick: count * (hold + 1),
                    improves: false,
                    stable: true,
                }))
            );
        }
    }
}

#[test]
fn hold_and_sync_checks_interior_samples_and_window_shape() {
    let table = vec![
        vec![false, false, false],
        vec![true, false, false],
        vec![true, true, false],
    ];
    let order = ReportOrder::from_state_table(&[0, 1, 2], &table).unwrap();
    assert_eq!(
        order.first_hold_sync_refusal(&0, 2, &[&[2, 1, 2]]),
        Ok(Some(HoldSyncRefusal {
            attempt: 0,
            decision_tick: 3,
            improves: true,
            stable: false
        }))
    );
    assert_eq!(
        order.first_hold_sync_refusal(&0, 2, &[&[1], &[2, 2]]),
        Ok(None)
    );
    assert_eq!(
        order.first_hold_sync_refusal(&0, 2, &[&[]]),
        Err(HoldSyncError::InvalidWindow { attempt: 0 })
    );
    assert_eq!(
        order.first_hold_sync_refusal(&0, 0, &[&[1, 1]]),
        Err(HoldSyncError::InvalidWindow { attempt: 0 })
    );
    assert_eq!(
        order.first_hold_sync_refusal(&0, 2, &[&[2, 3, 2]]),
        Err(HoldSyncError::UnknownReport { tick: 2 })
    );
}

#[test]
fn mixed_admissions_attain_the_bound_in_all_small_resource_regimes() {
    for count in 1..=6 {
        let reports: Vec<_> = (0..count).collect();
        let table: Vec<Vec<_>> = reports
            .iter()
            .map(|a| reports.iter().map(|b| a > b).collect())
            .collect();
        let order = ReportOrder::from_state_table(&reports, &table).unwrap();
        for budget in 0_usize..=5 {
            for free in 0..=5 {
                let cap = (count - 1).min(budget + free);
                let steps = (0..=cap).map(|i| AdmissionStep {
                    report: &reports[(i + 1).min(cap)],
                    remaining_budget: budget.saturating_sub(i + 1),
                    charged: i < budget,
                });
                assert_eq!(
                    order.first_failed_mixed_admission(
                        (&reports[0], budget),
                        free,
                        steps.clone().take(cap)
                    ),
                    Ok(None)
                );
                let failure = order
                    .first_failed_mixed_admission((&reports[0], budget), free, steps)
                    .unwrap()
                    .unwrap();
                assert_eq!(failure.source_tick, cap);
            }
        }
    }
}

#[test]
fn mixed_admission_allows_interleaving_and_checks_both_allowances() {
    let reports = [0, 1, 2, 3];
    let table: Vec<Vec<_>> = reports
        .iter()
        .map(|a| reports.iter().map(|b| a > b).collect())
        .collect();
    let order = ReportOrder::from_state_table(&reports, &table).unwrap();
    let step = |report, remaining_budget, charged| AdmissionStep {
        report,
        remaining_budget,
        charged,
    };
    let steps = [step(&1, 1, false), step(&2, 0, true), step(&3, 0, false)];
    assert_eq!(
        order.first_failed_mixed_admission((&0, 1), 2, steps),
        Ok(None)
    );
    assert_eq!(
        order.first_failed_mixed_admission((&0, 1), 1, steps),
        Ok(Some(FailedAdmission {
            source_tick: 2,
            reason: AdmissionFailure::Budget,
        }))
    );
    assert_eq!(
        order.first_failed_mixed_admission((&0, 0), 1, [step(&1, 1, false)]),
        Ok(Some(FailedAdmission {
            source_tick: 0,
            reason: AdmissionFailure::Budget,
        }))
    );
    assert_eq!(
        order.first_failed_mixed_admission(
            (&0, usize::MAX),
            usize::MAX,
            [step(&1, usize::MAX, false)]
        ),
        Ok(None)
    );
}

#[test]
fn admission_failure_attains_the_combined_bound_in_both_regimes() {
    for count in 1..=8 {
        let reports: Vec<_> = (0..count).collect();
        let table: Vec<Vec<_>> = reports
            .iter()
            .map(|a| reports.iter().map(|b| a > b).collect())
            .collect();
        let order = ReportOrder::from_state_table(&reports, &table).unwrap();
        for initial in 0..=8 {
            let bound = (count - 1).min(initial);
            let trace: Vec<_> = (0..=bound + 1)
                .map(|tick| {
                    let state = tick.min(bound);
                    (&reports[state], initial - state)
                })
                .collect();
            assert_eq!(order.first_failed_admission(&trace[..=bound]), Ok(None));
            assert_eq!(
                order.first_failed_admission(&trace),
                Ok(Some(FailedAdmission {
                    source_tick: bound,
                    reason: AdmissionFailure::Both
                }))
            );
        }
    }
}

#[test]
fn improvement_and_spending_are_independent_admission_requirements() {
    let order =
        ReportOrder::from_state_table(&[0, 1], &[vec![false, false], vec![true, false]]).unwrap();
    assert_eq!(order.first_failed_step(&[0, 1]), Ok(None));
    for budget_after in [0, 1] {
        assert_eq!(
            order.first_failed_admission(&[(&0, 0), (&1, budget_after)]),
            Ok(Some(FailedAdmission {
                source_tick: 0,
                reason: AdmissionFailure::Budget
            }))
        );
    }
    assert_eq!(
        order.first_failed_admission(&[(&1, 1), (&0, 0)]),
        Ok(Some(FailedAdmission {
            source_tick: 0,
            reason: AdmissionFailure::Comparison
        }))
    );
    assert_eq!(
        order.first_failed_admission(&[(&0, 1), (&2, 0)]),
        Err(UnknownReport { tick: 1 })
    );
}

#[test]
fn factorization_matches_the_direct_state_predicates() {
    let reports = [0, 1, 0];
    for mask in 0..512 {
        let table: Vec<Vec<_>> = (0..3)
            .map(|x| (0..3).map(|y| mask & (1 << (3 * x + y)) != 0).collect())
            .collect();
        let grounded = (0..3).all(|x| {
            (0..3).all(|y| {
                (0..3).all(|a| {
                    (0..3).all(|b| {
                        reports[x] != reports[a]
                            || reports[y] != reports[b]
                            || table[x][y] == table[a][b]
                    })
                })
            })
        });
        let strict = (0..3).all(|x| {
            !table[x][x]
                && (0..3).all(|y| (0..3).all(|z| !table[x][y] || !table[y][z] || table[x][z]))
        });
        let order = ReportOrder::from_state_table(&reports, &table);
        assert_eq!(order.is_ok(), grounded && strict, "mask {mask}");
        let Ok(order) = order else { continue };
        assert_eq!(order.report_count(), 2);
        for x in 0..3 {
            for y in 0..3 {
                assert_eq!(order.dominates(&reports[x], &reports[y]), Some(table[x][y]));
            }
        }
        for trace in [[0, 0, 0], [0, 1, 0], [1, 0, 1], [1, 1, 1]] {
            let states = trace;
            let expected = states.windows(2).position(|p| !table[p[1]][p[0]]);
            assert!(expected.is_some_and(|i| i < 2));
            assert_eq!(order.first_failed_step(&trace), Ok(expected));
        }
    }
}

#[test]
fn a_step_into_a_repeat_can_improve_despite_an_earlier_failure() {
    let order =
        ReportOrder::from_state_table(&["A", "B"], &[vec![false, true], vec![false, false]])
            .unwrap();
    assert_eq!(order.first_failed_step(&["A", "B", "A"]), Ok(Some(0)));
    assert_eq!(order.dominates(&"A", &"B"), Some(true));
    assert_eq!(order.first_failed_step(&["B", "A"]), Ok(None));
    assert_eq!(order.dominates(&"C", &"A"), None);
    assert_eq!(
        order.first_failed_step(&["B", "C"]),
        Err(UnknownReport { tick: 1 })
    );
    assert!(matches!(
        ReportOrder::from_state_table(&["A"], &[]),
        Err(ReportOrderError::MatrixShape)
    ));
}

#[test]
fn rank_or_collision_matches_exhaustive_report_only_scores() {
    for length in 0..=4_u32 {
        for encoded in 0..3_usize.pow(length) {
            let trace: Vec<_> = (0..length).map(|i| encoded / 3_usize.pow(i) % 3).collect();
            let possible = (0..27).any(|scores| {
                let rank = [scores % 3, scores / 3 % 3, scores / 9];
                trace.windows(2).all(|p| rank[p[0]] < rank[p[1]])
            });
            match rank_trace(&trace) {
                Ok(rank) => {
                    assert!(possible);
                    assert!(verify_trace_rank(&trace, &rank));
                    for (i, report) in trace.iter().enumerate() {
                        assert_eq!(rank[report], i);
                    }
                }
                Err(collision) => {
                    assert!(!possible);
                    assert!(verify_collision(&trace, collision));
                }
            }
        }
    }
}

#[test]
fn replay_rejects_nonincreasing_ranks_and_invalid_witnesses() {
    let trace = ["a", "b", "a"];
    assert_eq!(
        rank_trace(&trace),
        Err(ReportCollision {
            earlier: 0,
            later: 2
        })
    );
    assert!(!verify_trace_rank(
        &trace,
        &HashMap::from([(&"a", 0), (&"b", 1)])
    ));
    assert!(!verify_trace_rank(&trace[..2], &HashMap::from([(&"a", 0)])));
    assert!(!verify_trace_rank(
        &trace[..2],
        &HashMap::from([(&"a", 1), (&"b", 1)])
    ));
    for collision in [
        ReportCollision {
            earlier: 2,
            later: 0,
        },
        ReportCollision {
            earlier: 0,
            later: 1,
        },
        ReportCollision {
            earlier: 0,
            later: usize::MAX,
        },
    ] {
        assert!(!verify_collision(&trace, collision));
    }
}
