use inquiry_boundary::deficiency_lp::ProblemError;
use inquiry_boundary::deficiency_lp::{
    CompressionError, DeficiencyLp, FiberRecoveryError, RecoveryWitnessError, ReportCompression,
    SolveError, SolveLimits, SupportErasureError,
};
use inquiry_boundary::BigInt;
use num_rational::BigRational;

#[test]
fn fixed_prior_fibers_match_enumeration_and_replay() {
    let compression = ReportCompression::new(vec![0, 1, 0, 1, 2], 3).unwrap();
    let fine = [[1, 0, 0, 3, 0], [1, 1, 1, 1, 0], [0, 1, 3, 0, 0]]
        .map(|row| row.map(BigInt::from).to_vec());
    let coarse = compression.garble(&fine).unwrap();
    for raw in [[1, 1, 1], [0, 2, 1], [2, 1, 0], [0, 0, 1], [2, 3, 5]] {
        let weights = raw.map(BigInt::from);
        let result = compression.prior_fiber_recovery(&fine, &weights).unwrap();
        let mut best = BigInt::from(4 * 6 * raw.iter().sum::<i32>());
        // Each conditional breakpoint has denominator dividing six in this fixture.
        for left in 0_i32..=6 {
            for right in 0_i32..=6 {
                let numerator: BigInt = fine
                    .iter()
                    .zip(&coarse)
                    .zip(&weights)
                    .map(|((target, reports), weight)| {
                        [
                            (&reports[0] * left - &target[0] * 6_i32).max(BigInt::ZERO),
                            (&reports[1] * right - &target[1] * 6_i32).max(BigInt::ZERO),
                            (&reports[0] * (6_i32 - left) - &target[2] * 6_i32).max(BigInt::ZERO),
                            (&reports[1] * (6_i32 - right) - &target[3] * 6_i32).max(BigInt::ZERO),
                        ]
                        .into_iter()
                        .sum::<BigInt>()
                            * weight
                    })
                    .sum();
                best = best.min(numerator);
            }
        }
        assert_eq!(
            result.error,
            BigRational::new(best, (4 * 6 * raw.iter().sum::<i32>()).into())
        );
        let numerator: BigInt = fine
            .iter()
            .zip(&coarse)
            .zip(&weights)
            .map(|((target, reports), weight)| {
                result
                    .kernel
                    .simulate(reports)
                    .unwrap()
                    .iter()
                    .zip(target)
                    .map(|(actual, p)| (actual - p * result.kernel.denominator()).max(BigInt::ZERO))
                    .sum::<BigInt>()
                    * weight
            })
            .sum();
        let scale = result.kernel.denominator() * 4_i32 * weights.iter().sum::<BigInt>();
        assert_eq!(result.error, BigRational::new(numerator, scale));
        assert_eq!(
            result
                .kernel
                .simulate(&[0.into(), 0.into(), 1.into()])
                .unwrap(),
            vec![
                0.into(),
                0.into(),
                0.into(),
                0.into(),
                result.kernel.denominator().clone()
            ]
        );
    }
}

#[test]
fn fixed_prior_fiber_restriction_can_raise_optimum() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[0, 1, 0, 2], [1, 1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let weights = [1.into(), 1.into()];
    let restricted = compression.prior_fiber_recovery(&fine, &weights).unwrap();
    assert_eq!(restricted.error, BigRational::new(1.into(), 4.into()));
    let coarse = compression.garble(&fine).unwrap();
    let optimum = DeficiencyLp::with_prior(&coarse, &fine, &weights)
        .unwrap()
        .solve(LIMITS)
        .unwrap()
        .optimum;
    assert_eq!(
        BigRational::new(optimum.numerator, optimum.denominator),
        BigRational::new(2.into(), 9.into())
    );
    assert!(matches!(
        compression.prior_fiber_recovery(&fine, &[0.into(), 0.into()]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::ZeroPriorMass
        ))
    ));
}

#[test]
fn minimax_fibers_return_a_matching_prior_and_exact_cross_fiber_gap() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[0, 1, 0, 2], [1, 1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let result = compression.minimax_fiber_recovery(&fine, LIMITS).unwrap();
    assert_eq!(result.recovery.bound, BigRational::new(5.into(), 18.into()));
    let coarse = compression.garble(&fine).unwrap();
    let full = DeficiencyLp::new(&coarse, &fine)
        .unwrap()
        .solve(LIMITS)
        .unwrap()
        .optimum;
    assert_eq!(
        BigRational::new(full.numerator, full.denominator),
        BigRational::new(2.into(), 9.into())
    );
    let kernel = &result.recovery.kernel;
    let den = kernel.denominator();
    let report_a = kernel.simulate(&[1.into(), 0.into()]).unwrap();
    let report_b = kernel.simulate(&[0.into(), 1.into()]).unwrap();
    assert_eq!(report_a[0].clone() * 2, *den);
    assert_eq!(report_b[2].clone() * 6, *den);
    assert!(report_a[2..].iter().all(|p| *p == BigInt::ZERO));
    assert!(report_b[..2].iter().all(|p| *p == BigInt::ZERO));
    let weighted = compression
        .prior_fiber_recovery(&fine, &result.weights)
        .unwrap();
    assert_eq!(weighted.error, result.recovery.bound);
}

#[test]
fn repaired_fiber_prices_bound_general_lp_across_small_families() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let rows = [
        [0, 1, 0, 2],
        [1, 1, 1, 0],
        [1, 2, 0, 0],
        [2, 1, 0, 0],
        [0, 0, 1, 2],
    ]
    .map(|row| row.map(BigInt::from).to_vec());
    let mut positive_exact = 0;
    let mut strict_gap = 0;
    let mut sparse_terminal = 0;
    for mask in 1..(1 << rows.len()) {
        let fine: Vec<_> = rows
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, row)| row.clone())
            .collect();
        let result = compression
            .cross_fiber_recovery_bound(&fine, LIMITS)
            .unwrap();
        let coarse = compression.garble(&fine).unwrap();
        let full = DeficiencyLp::new(&coarse, &fine)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        let optimum = BigRational::new(full.numerator, full.denominator);
        let priced = compression.priced_recovery(&fine, LIMITS).unwrap();
        assert_eq!(priced.recovery.bound, optimum);
        let prior = compression
            .verify_recovery_prior(
                &fine,
                &priced.recovery.kernel,
                &priced.witness.weights,
                &priced.witness.weighted_payoffs,
            )
            .unwrap();
        let weighted = DeficiencyLp::with_prior(&coarse, &fine, &prior.witness.weights)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(
            prior.deficiency,
            BigRational::new(weighted.numerator, weighted.denominator)
        );
        assert_eq!(prior.deficiency, optimum);
        for (weight, error) in prior.witness.weights.iter().zip(&prior.row_errors) {
            if *weight > BigInt::ZERO {
                assert_eq!(*error, optimum);
            }
        }
        assert_eq!(
            BigRational::new(
                &priced.witness.target_score - &priced.witness.source_score,
                priced.witness.score_denominator.clone(),
            ),
            optimum
        );
        assert!(priced.recovery_columns <= 8);
        assert!(priced.master_solves <= 1 + priced.recovery_columns - 4);
        if optimum < result.restricted.recovery.bound {
            assert!(priced.master_solves > 1);
            sparse_terminal += usize::from(priced.recovery_columns < 8);
        }
        let upper = result.restricted.recovery.bound;
        assert!(BigRational::ZERO <= result.lower_bound);
        assert!(result.lower_bound <= optimum && optimum <= upper);
        positive_exact += usize::from(result.lower_bound == upper && upper > BigRational::ZERO);
        strict_gap += usize::from(optimum < upper);
    }
    assert!(positive_exact > 0);
    assert!(strict_gap > 0);
    assert!(sparse_terminal > 0);
}

#[test]
fn least_favorable_recovery_prior_can_exclude_a_strictly_easier_row() {
    let compression = ReportCompression::new(vec![0, 0], 1).unwrap();
    let fine = [[2, 0], [1, 1], [0, 2]].map(|row| row.map(BigInt::from).to_vec());
    let solved = compression.priced_recovery(&fine, LIMITS).unwrap();
    let prior = compression
        .verify_recovery_prior(
            &fine,
            &solved.recovery.kernel,
            &solved.witness.weights,
            &solved.witness.weighted_payoffs,
        )
        .unwrap();
    let half = BigRational::new(1.into(), 2.into());
    assert_eq!(prior.deficiency, half);
    assert_eq!(prior.row_errors, [half.clone(), BigRational::ZERO, half]);
    assert_eq!(prior.witness.weights[1], BigInt::ZERO);
    assert!(prior.witness.weights[0] > BigInt::ZERO);
    assert_eq!(prior.witness.weights[0], prior.witness.weights[2]);
}

#[test]
fn decision_constraints_describe_every_optimal_kernel_on_a_rational_grid() {
    use inquiry_boundary::bounded_loss::StochasticKernel;

    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[2, 0, 2, 0], [0, 4, 0, 0]].map(|row| row.map(BigInt::from).to_vec());
    let weights = [2.into(), 1.into()];
    let payoffs = [vec![2.into(), 0.into()], vec![0.into(), 1.into()]];
    let seed = StochasticKernel::new(
        vec![
            vec![1.into(), 2.into(), 0.into(), 0.into()],
            vec![0.into(), 0.into(), 3.into(), 0.into()],
        ],
        4,
        3.into(),
    )
    .unwrap();
    let optimal = compression
        .recovery_optimality(&fine, &seed, &weights, &payoffs)
        .unwrap();
    assert_eq!(optimal.allows_output(0, 1), Some(true));
    assert_eq!(optimal.allows_output(1, 1), Some(false));
    assert_eq!(optimal.allows_output(1, 3), Some(true));
    assert_eq!(optimal.allows_output(2, 0), None);

    let mut rows = Vec::new();
    for a in 0..=3 {
        for b in 0..=3 - a {
            for c in 0..=3 - a - b {
                rows.push([a, b, c, 3 - a - b - c].map(BigInt::from).to_vec());
            }
        }
    }
    let reported = [[2, 2], [4, 0]].map(|row| row.map(BigInt::from));
    let mut accepted = 0;
    for left in &rows {
        for right in &rows {
            let candidate =
                StochasticKernel::new(vec![left.clone(), right.clone()], 4, 3.into()).unwrap();
            let valid = optimal.contains(&candidate).unwrap();
            assert_eq!(
                valid,
                compression
                    .verify_recovery_prior(&fine, &candidate, &weights, &payoffs)
                    .is_ok()
            );
            let worst = reported
                .iter()
                .zip(&fine)
                .map(|(row, target)| {
                    candidate
                        .simulate(row)
                        .unwrap()
                        .into_iter()
                        .zip(target)
                        .map(|(actual, expected)| (expected * 3_i32 - actual).max(BigInt::ZERO))
                        .sum::<BigInt>()
                })
                .max()
                .unwrap();
            assert_eq!(valid, worst == 4.into());
            accepted += usize::from(valid);
        }
    }
    assert_eq!(accepted, 6);
    let wrong_shape = StochasticKernel::new(vec![rows[0].clone()], 4, 3.into()).unwrap();
    assert_eq!(
        optimal.contains(&wrong_shape),
        Err(RecoveryWitnessError::InvalidKernelShape)
    );
}

#[test]
fn recovery_segment_finds_intervals_and_an_optimal_interior_singleton() {
    use inquiry_boundary::bounded_loss::StochasticKernel;
    use inquiry_boundary::deficiency_lp::RecoverySegment;

    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[2, 0, 2, 0], [0, 4, 0, 0]].map(|row| row.map(BigInt::from).to_vec());
    let kernel = |rows: [[i32; 4]; 2], denominator: i32| {
        StochasticKernel::new(
            rows.map(|row| row.map(BigInt::from).to_vec()).to_vec(),
            4,
            denominator.into(),
        )
        .unwrap()
    };
    let exact = |n: i32, d: i32| BigRational::new(n.into(), d.into());
    let seed = kernel([[1, 2, 0, 0], [0, 0, 3, 0]], 3);
    let optimal = compression
        .recovery_optimality(
            &fine,
            &seed,
            &[2.into(), 1.into()],
            &[vec![2.into(), 0.into()], vec![0.into(), 1.into()]],
        )
        .unwrap();
    let left = kernel([[1, 0, 0, 0], [0, 0, 1, 0]], 1);
    let right = kernel([[0, 2, 0, 0], [0, 0, 2, 0]], 2);
    assert!(!optimal.contains(&left).unwrap());
    assert!(!optimal.contains(&right).unwrap());
    assert_eq!(
        optimal.optimal_segment(&left, &right).unwrap(),
        Some(RecoverySegment {
            first: exact(2, 3),
            last: exact(2, 3)
        })
    );
    let toward = kernel([[1, 2, 0, 0], [3, 0, 0, 0]], 3);
    assert_eq!(
        optimal.optimal_segment(&seed, &toward).unwrap(),
        Some(RecoverySegment {
            first: exact(0, 1),
            last: exact(2, 3)
        })
    );
    assert_eq!(
        optimal.optimal_segment(&toward, &seed).unwrap(),
        Some(RecoverySegment {
            first: exact(1, 3),
            last: exact(1, 1)
        })
    );
    assert_eq!(
        optimal.optimal_segment(&seed, &seed).unwrap(),
        Some(RecoverySegment {
            first: exact(0, 1),
            last: exact(1, 1)
        })
    );
    assert_eq!(
        optimal
            .optimal_segment(&right, &kernel([[0, 1, 0, 0], [1, 0, 0, 0]], 1))
            .unwrap(),
        None
    );
    for step in 0..=24 {
        let mixed = kernel([[8, 16, 0, 0], [step, 0, 24 - step, 0]], 24);
        assert_eq!(optimal.contains(&mixed).unwrap(), step <= 16);
    }
    let wrong = StochasticKernel::new(vec![vec![1.into()]], 1, 1.into()).unwrap();
    assert_eq!(
        optimal.optimal_segment(&seed, &wrong),
        Err(RecoveryWitnessError::InvalidKernelShape)
    );
}

#[test]
fn recovery_perturbation_replays_both_bounds_and_preserves_probability_units() {
    let compression = ReportCompression::new(vec![0, 0, 1], 2).unwrap();
    let original = [[2, 0, 0], [0, 2, 0], [0, 0, 2]].map(|row| row.map(BigInt::from).to_vec());
    let solved = compression.priced_recovery(&original, LIMITS).unwrap();
    let bound = |fine: &[Vec<BigInt>]| {
        compression.recovery_perturbation_bounds(
            &original,
            fine,
            &solved.recovery.kernel,
            &solved.witness.weights,
            &solved.witness.weighted_payoffs,
        )
    };
    let half = BigRational::new(1.into(), 2.into());
    let zero = BigRational::ZERO;
    let scaled = [[4, 0, 0], [0, 4, 0], [0, 0, 4]].map(|row| row.map(BigInt::from).to_vec());
    let unchanged = bound(&scaled).unwrap();
    assert_eq!(unchanged.row_changes, vec![(zero.clone(), zero.clone()); 3]);
    assert_eq!(unchanged.lower, half);
    assert_eq!(unchanged.upper, half);
    assert_eq!(unchanged.transported_lower, half);
    assert_eq!(unchanged.transported_upper, half);
    let dormant = [[4, 0, 0], [0, 4, 0], [4, 0, 0]].map(|row| row.map(BigInt::from).to_vec());
    let changed = bound(&dormant).unwrap();
    assert_eq!(changed.transported_lower, half);
    assert_eq!(changed.lower, half);
    assert_eq!(changed.upper, half);
    assert_eq!(
        changed.transported_upper,
        BigRational::from_integer(1.into())
    );

    for a in 0..=4 {
        for b in 0..=4 {
            let fine =
                [[a, 0, 4 - a], [0, b, 4 - b], [0, 0, 4]].map(|row| row.map(BigInt::from).to_vec());
            let reported = compression.garble(&fine).unwrap();
            let optimum = DeficiencyLp::new(&reported, &fine)
                .unwrap()
                .solve(LIMITS)
                .unwrap()
                .optimum;
            let actual = BigRational::new(optimum.numerator, optimum.denominator);
            let bracket = bound(&fine).unwrap();
            assert!(bracket.transported_lower <= bracket.directional_lower);
            assert!(bracket.directional_lower <= bracket.lower);
            assert!(bracket.lower <= actual && actual <= bracket.upper);
            assert!(bracket.upper <= bracket.transported_upper);
        }
    }
    assert!(matches!(
        bound(&scaled[..2]),
        Err(RecoveryWitnessError::InvalidExperiment(
            CompressionError::InvalidExperiment(ProblemError::ParameterCountMismatch)
        ))
    ));
}

#[test]
fn directional_recovery_bound_preserves_a_decision_with_nonzero_row_variation() {
    use inquiry_boundary::bounded_loss::StochasticKernel;
    let compression = ReportCompression::new(vec![0, 0, 0], 1).unwrap();
    let original = [[1, 0, 0], [0, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let perturbed = [[0, 0, 3], [0, 3, 0]].map(|row| row.map(BigInt::from).to_vec());
    let kernel =
        StochasticKernel::new(vec![vec![1.into(), 1.into(), 0.into()]], 3, 2.into()).unwrap();
    let bounds = compression
        .recovery_perturbation_bounds(
            &original,
            &perturbed,
            &kernel,
            &[1.into(), 1.into()],
            &[vec![1.into(), 0.into()], vec![0.into(), 1.into()]],
        )
        .unwrap();
    let half = BigRational::new(1.into(), 2.into());
    assert_eq!(bounds.row_changes[0].1, BigRational::from_integer(1.into()));
    assert_eq!(bounds.transported_lower, BigRational::ZERO);
    assert_eq!(bounds.directional_lower, half);
    assert_eq!(bounds.lower, half);
}

#[test]
fn priced_witness_replays_and_rejects_changed_payoffs_or_kernel() {
    use inquiry_boundary::bounded_loss::StochasticKernel;

    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[0, 1, 0, 2], [1, 1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let solved = compression.priced_recovery(&fine, LIMITS).unwrap();
    let witness = &solved.witness;
    let kernel = &solved.recovery.kernel;
    let replayed = compression
        .verify_recovery_witness(&fine, kernel, &witness.weights, &witness.weighted_payoffs)
        .unwrap();
    assert_eq!(replayed.source_rule, witness.source_rule);
    assert_eq!(replayed.target_rule, witness.target_rule);
    assert_eq!(replayed.score_denominator, witness.score_denominator);
    let outside = StochasticKernel::new(vec![vec![1.into()], vec![1.into()]], 1, 1.into()).unwrap();
    assert_eq!(
        compression
            .verify_recovery_witness(&fine, &outside, &witness.weights, &witness.weighted_payoffs)
            .err(),
        Some(RecoveryWitnessError::InvalidKernelShape)
    );
    let restricted = compression.minimax_fiber_recovery(&fine, LIMITS).unwrap();
    assert_eq!(
        compression
            .verify_recovery_witness(
                &fine,
                &restricted.recovery.kernel,
                &witness.weights,
                &witness.weighted_payoffs
            )
            .err(),
        Some(RecoveryWitnessError::GapMismatch)
    );
    let zero = vec![vec![BigInt::ZERO]; 2];
    assert_eq!(
        compression
            .verify_recovery_witness(&fine, kernel, &witness.weights, &zero)
            .err(),
        Some(RecoveryWitnessError::GapMismatch)
    );
    let mut invalid = witness.weighted_payoffs.clone();
    invalid[0][0] = &witness.weights[0] + 1;
    assert_eq!(
        compression
            .verify_recovery_witness(&fine, kernel, &witness.weights, &invalid)
            .err(),
        Some(RecoveryWitnessError::InvalidPayoff)
    );
}

#[test]
fn priced_recovery_charges_pivots_across_restarts() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[0, 1, 0, 2], [1, 1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let solved = compression.priced_recovery(&fine, LIMITS).unwrap();
    assert!(solved.master_solves > 1);
    assert_eq!(solved.recovery.bound, BigRational::new(2.into(), 9.into()));
    let exact = SolveLimits {
        pivots: solved.pivots,
        ..LIMITS
    };
    assert_eq!(
        compression.priced_recovery(&fine, exact).unwrap().pivots,
        solved.pivots
    );
    let insufficient = SolveLimits {
        pivots: solved.pivots - 1,
        ..LIMITS
    };
    assert_eq!(
        compression.priced_recovery(&fine, insufficient).err(),
        Some(FiberRecoveryError::Solve(SolveError::PivotLimit))
    );
}

#[test]
fn minimax_fibers_match_exact_small_grid_on_two_active_fibers() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1, 2], 3).unwrap();
    // Each row has equal report masses, so the restricted errors are
    // (|a-u| + |b-v|)/4 for u,v in {0,1,2} in row-mass units.
    let rows = [
        [2, 0, 0, 2, 0],
        [1, 1, 1, 1, 0],
        [0, 2, 2, 0, 0],
        [0, 2, 0, 2, 0],
    ];
    for mask in 1..(1 << rows.len()) {
        let selected: Vec<_> = rows
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, row)| row)
            .collect();
        let fine: Vec<_> = selected
            .iter()
            .map(|r| r.map(BigInt::from).to_vec())
            .collect();
        let result = compression.minimax_fiber_recovery(&fine, LIMITS).unwrap();
        let best = (0_i32..=4)
            .flat_map(|a| (0_i32..=4).map(move |b| (a, b)))
            .map(|(a, b)| {
                selected
                    .iter()
                    .map(|r| (a - 2 * r[0]).abs() + (b - 2 * r[2]).abs())
                    .max()
                    .unwrap()
            })
            .min()
            .unwrap();
        assert_eq!(
            result.recovery.bound,
            BigRational::new(best.into(), 8.into())
        );
        assert!(result.weights.iter().all(|w| *w >= BigInt::ZERO));
        assert!(result.weights.iter().sum::<BigInt>() > BigInt::ZERO);
        let law = result
            .recovery
            .kernel
            .simulate(&[0.into(), 0.into(), 1.into()])
            .unwrap();
        assert_eq!(law[4], *result.recovery.kernel.denominator());
    }
}

#[test]
fn conditional_recovery_matches_the_lp_for_every_small_two_row_experiment() {
    let compression = ReportCompression::new(vec![0, 1, 0], 2).unwrap();
    let rows = (0..=3)
        .flat_map(|a| (0..=3 - a).map(move |b| [a, b, 3 - a - b].map(BigInt::from).to_vec()))
        .collect::<Vec<_>>();
    let mut checked = 0;
    for reference in &rows {
        for candidate in &rows {
            let fine = [reference.clone(), candidate.clone()];
            let coarse = compression.garble(&fine).unwrap();
            let lp = compression
                .recovery_problem(&coarse, &fine)
                .unwrap()
                .solve(LIMITS)
                .unwrap();
            let upper = compression.recovery_upper_bound(&fine).unwrap();
            let strongest = compression.binary_recovery_deficiency(&fine).unwrap();
            let denominator = upper.kernel.denominator();
            let direct = coarse
                .iter()
                .zip(&fine)
                .map(|(reported, original)| {
                    let predicted = upper.kernel.simulate(reported).unwrap();
                    predicted
                        .iter()
                        .zip(original)
                        .map(|(simulated, cell)| {
                            let delta = simulated - cell * denominator;
                            if delta < BigInt::ZERO {
                                -delta
                            } else {
                                delta
                            }
                        })
                        .sum::<BigInt>()
                })
                .collect::<Vec<_>>();
            let maximum = direct.iter().max().unwrap();
            assert_eq!(
                upper.bound,
                BigRational::new(maximum.clone(), denominator * 6)
            );
            assert_eq!(
                upper.worst_parameter,
                direct.iter().position(|x| x == maximum).unwrap()
            );
            let optimum = BigRational::new(lp.optimum.numerator, lp.optimum.denominator);
            assert!(upper.bound >= optimum);
            match compression.exact_recovery(&fine) {
                Ok(kernel) => {
                    assert_eq!(optimum, BigRational::ZERO);
                    assert_eq!(upper.bound, BigRational::ZERO);
                    assert!(strongest.is_none());
                    for (report, fine) in coarse.iter().zip(&fine) {
                        let expected = fine
                            .iter()
                            .map(|mass| mass * kernel.denominator())
                            .collect::<Vec<_>>();
                        assert_eq!(kernel.simulate(report).unwrap(), expected);
                    }
                }
                Err(CompressionError::ConditionalMismatch {
                    report,
                    reference,
                    parameter,
                    observation,
                }) => {
                    assert!(optimum > BigRational::ZERO);
                    assert_ne!(
                        &fine[parameter][observation] * &coarse[reference][report],
                        &fine[reference][observation] * &coarse[parameter][report]
                    );
                    let witness = compression
                        .recovery_lower_bound(&fine, reference, parameter, report)
                        .unwrap();
                    assert!(witness.fine_positive_mass > witness.reported_positive_mass);
                    assert!(witness.bound > num_rational::BigRational::ZERO);
                    assert!(witness.bound <= optimum);
                    let strongest = strongest.unwrap();
                    assert!(witness.bound <= strongest.witness.bound);
                    assert_eq!(strongest.witness.bound, optimum);
                }
                Err(other) => panic!("unexpected recovery error: {other:?}"),
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 100);
}

#[test]
fn binary_deficiency_is_attained_by_a_two_action_test() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[2, 0, 8, 0], [0, 6, 4, 0]].map(|row| row.map(BigInt::from).to_vec());
    let coarse = compression.garble(&fine).unwrap();
    let best = compression
        .binary_recovery_deficiency(&fine)
        .unwrap()
        .unwrap();
    assert_eq!(best.report, 0);
    let first_weight = &coarse[best.second][best.report];
    let second_weight = &coarse[best.first][best.report];
    let correct_classification_mass = |rows: &[Vec<BigInt>]| {
        rows[best.first]
            .iter()
            .zip(&rows[best.second])
            .map(|(p, q)| (first_weight * p).max(second_weight * q))
            .sum::<BigInt>()
    };
    let gap = correct_classification_mass(&fine) - correct_classification_mass(&coarse);
    let scale = (first_weight + second_weight) * fine[0].iter().sum::<BigInt>();
    assert_eq!(best.witness.bound, BigRational::new(gap, scale));
    assert_eq!(best.witness.bound, BigRational::new(3.into(), 20.into()));
    let lp = compression
        .recovery_problem(&coarse, &fine)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(
        best.witness.bound,
        BigRational::new(lp.optimum.numerator, lp.optimum.denominator)
    );
    let swapped = [fine[1].clone(), fine[0].clone()];
    let reversed_best = compression
        .binary_recovery_deficiency(&swapped)
        .unwrap()
        .unwrap();
    assert_eq!(best.witness.bound, reversed_best.witness.bound);
}

#[test]
fn multiclass_classification_can_improve_the_pair_bound() {
    let compression = ReportCompression::new(vec![0, 0, 0], 1).unwrap();
    let fine = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map(|row| row.map(BigInt::from).to_vec());
    let bound = compression
        .classification_recovery_bound(&fine, &[1.into(), 1.into(), 1.into()])
        .unwrap();
    assert_eq!(bound.fine_correct_mass, 3.into());
    assert_eq!(bound.report_correct_mass, 1.into());
    assert_eq!(bound.bound, BigRational::new(2.into(), 3.into()));
    let pair = compression
        .strongest_pair_recovery_bound(&fine)
        .unwrap()
        .unwrap();
    assert_eq!(pair.witness.bound, BigRational::new(1.into(), 2.into()));
    let reports = compression.garble(&fine).unwrap();
    let lp = compression
        .recovery_problem(&reports, &fine)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(
        bound.bound,
        BigRational::new(lp.optimum.numerator, lp.optimum.denominator)
    );
}

#[test]
fn balanced_complete_erasure_agrees_with_both_exact_lps() {
    for width in 1..=4_usize {
        let compression = ReportCompression::new(vec![0; width], 1).unwrap();
        for size in 1..=width {
            let fine = (1..1_usize << width)
                .filter(|mask| mask.count_ones() as usize == size)
                .map(|mask| {
                    (0..width)
                        .map(|i| BigInt::from(if mask & (1 << i) == 0 { 0 } else { 3 }))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let weights = vec![BigInt::from(1); fine.len()];
            let result = compression
                .balanced_erasure_recovery(&fine, &weights)
                .unwrap()
                .unwrap();
            assert_eq!(
                result.bound,
                BigRational::new((width - size).into(), width.into())
            );
            assert_eq!(result.worst_parameter, 0);
            let reports = compression.garble(&fine).unwrap();
            for (report, target) in reports.iter().zip(&fine) {
                let simulated = result.kernel.simulate(report).unwrap();
                let error_mass: BigInt = simulated
                    .iter()
                    .zip(target)
                    .map(|(actual, cell)| {
                        (actual - cell * result.kernel.denominator()).max(BigInt::ZERO)
                    })
                    .sum();
                let scale = result.kernel.denominator() * target.iter().sum::<BigInt>();
                assert_eq!(BigRational::new(error_mass, scale), result.bound);
            }
            for problem in [
                DeficiencyLp::new(&reports, &fine).unwrap(),
                DeficiencyLp::with_prior(&reports, &fine, &weights).unwrap(),
            ] {
                let optimum = problem.solve(LIMITS).unwrap().optimum;
                assert_eq!(
                    BigRational::new(optimum.numerator, optimum.denominator),
                    result.bound
                );
            }
        }
    }
}

#[test]
fn reduced_erasure_solver_improves_uniform_recovery_for_overlapping_supports() {
    let compression = ReportCompression::new(vec![0; 4], 1).unwrap();
    let fine = [[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]].map(|row| row.map(BigInt::from).to_vec());
    let compact = SolveLimits {
        tableau_cells: 189,
        pivots: 1000,
    };
    let result = compression
        .uniform_support_erasure(&fine, compact)
        .unwrap()
        .unwrap();
    assert_eq!(result.bound, BigRational::new(1.into(), 3.into()));
    let law = result.kernel.simulate(&[1.into()]).unwrap();
    assert_eq!(law[0].clone() * 2, *result.kernel.denominator());
    assert!(law[1..]
        .iter()
        .all(|mass| mass * 6 == *result.kernel.denominator()));
    let reports = compression.garble(&fine).unwrap();
    let general = DeficiencyLp::new(&reports, &fine).unwrap();
    assert_eq!(
        general.solve(compact).err(),
        Some(SolveError::TableauSizeLimit)
    );
    let optimum = general.solve(LIMITS).unwrap().optimum;
    assert_eq!(
        result.bound,
        BigRational::new(optimum.numerator, optimum.denominator)
    );
    let too_small = SolveLimits {
        tableau_cells: 188,
        ..compact
    };
    assert_eq!(
        compression.uniform_support_erasure(&fine, too_small).err(),
        Some(SupportErasureError::Solve(SolveError::TableauSizeLimit))
    );
    let no_pivots = SolveLimits {
        pivots: 0,
        ..compact
    };
    assert_eq!(
        compression.uniform_support_erasure(&fine, no_pivots).err(),
        Some(SupportErasureError::Solve(SolveError::PivotLimit))
    );
}

#[test]
fn reduced_erasure_solver_matches_general_lp_on_every_four_point_pair_support_family() {
    let compression = ReportCompression::new(vec![0; 4], 1).unwrap();
    let rows = (1_u32..16)
        .filter(|mask| mask.count_ones() == 2)
        .map(|mask| {
            (0..4)
                .map(|i| BigInt::from((mask >> i) & 1))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    for family in 1..1_usize << rows.len() {
        let fine = rows
            .iter()
            .enumerate()
            .filter(|(i, _)| family & (1 << i) != 0)
            .map(|(_, row)| row.clone())
            .collect::<Vec<_>>();
        let result = compression
            .uniform_support_erasure(&fine, LIMITS)
            .unwrap()
            .unwrap();
        let reports = compression.garble(&fine).unwrap();
        let optimum = DeficiencyLp::new(&reports, &fine)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(
            result.bound,
            BigRational::new(optimum.numerator, optimum.denominator),
            "family {family}"
        );
    }
    let split = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    assert!(split
        .uniform_support_erasure(&rows, LIMITS)
        .unwrap()
        .is_none());
    let uneven = [[1, 2, 0, 0], [0, 1, 2, 0]].map(|row| row.map(BigInt::from).to_vec());
    assert!(compression
        .uniform_support_erasure(&uneven, LIMITS)
        .unwrap()
        .is_none());
}

#[test]
fn prior_erasure_matches_direct_subsets_and_exact_weighted_lp() {
    let report = ReportCompression::new(vec![0; 4], 1).unwrap();
    let fine = [[3, 3, 0, 0], [3, 0, 3, 0], [3, 0, 0, 3]].map(|row| row.map(BigInt::from).to_vec());
    let coarse = report.garble(&fine).unwrap();
    for encoded in 1..27 {
        let raw = [encoded % 3, encoded / 3 % 3, encoded / 9];
        let weights = raw.map(BigInt::from);
        let result = report
            .prior_support_erasure(&fine, &weights)
            .unwrap()
            .unwrap();
        let max_capture = (0_u32..16)
            .filter(|mask| mask.count_ones() == 2)
            .map(|mask| {
                (0..3)
                    .map(|t| raw[t] * (mask & (1 | (2 << t))).count_ones())
                    .sum::<u32>()
            })
            .max()
            .unwrap();
        let scale = raw.iter().sum::<u32>() * 2;
        assert_eq!(
            result.error,
            BigRational::new((scale - max_capture).into(), scale.into())
        );
        let recovered = result.kernel.simulate(&[1.into()]).unwrap();
        let missed: BigInt = fine
            .iter()
            .zip(&weights)
            .map(|(row, w)| {
                let outside = row
                    .iter()
                    .zip(&recovered)
                    .filter(|(p, _)| **p == BigInt::ZERO)
                    .map(|(_, q)| q)
                    .sum::<BigInt>();
                outside * w
            })
            .sum();
        assert_eq!(
            result.error,
            BigRational::new(
                missed,
                weights.iter().sum::<BigInt>() * result.kernel.denominator()
            )
        );
        let lp = DeficiencyLp::with_prior(&coarse, &fine, &weights)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(result.error, BigRational::new(lp.numerator, lp.denominator));
    }
    let result = report
        .prior_support_erasure(&fine, &[1.into(), 1.into(), 1.into()])
        .unwrap()
        .unwrap();
    assert_eq!(result.chosen_points, [0, 1]);
    assert_eq!(result.error, BigRational::new(1.into(), 3.into()));
}

#[test]
fn prior_erasure_handles_balancing_ties_and_invalid_inputs() {
    let report = ReportCompression::new(vec![0; 3], 1).unwrap();
    let fine = [[0, 1, 1], [1, 0, 1], [1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let scale = BigInt::from(1) << 130_usize;
    let weights = [scale.clone(), scale.clone(), scale];
    let result = report
        .prior_support_erasure(&fine, &weights)
        .unwrap()
        .unwrap();
    assert_eq!(result.chosen_points, [0, 1]);
    assert_eq!(result.error, BigRational::new(1.into(), 3.into()));
    let balanced = report
        .balanced_erasure_recovery(&fine, &weights)
        .unwrap()
        .unwrap();
    assert_eq!(result.error, balanced.bound);
    assert!(matches!(
        report.prior_support_erasure(&fine, &[1.into(), (-1).into(), 1.into()]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::NegativePriorWeight { parameter: 1 }
        ))
    ));
    let nonconstant = ReportCompression::new(vec![0, 0, 1], 2).unwrap();
    assert!(nonconstant
        .prior_support_erasure(&fine, &weights)
        .unwrap()
        .is_none());
    let uneven = [[2, 0, 0], [1, 1, 0], [1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    assert!(report
        .prior_support_erasure(&uneven, &weights)
        .unwrap()
        .is_none());
}

#[test]
fn prior_marginals_match_independent_allocations_and_weighted_lp() {
    let compression = ReportCompression::new(vec![0; 3], 1).unwrap();
    let fine = [[4, 1, 0], [0, 3, 2], [1, 0, 4]].map(|row| row.map(BigInt::from).to_vec());
    let coarse = compression.garble(&fine).unwrap();
    let overlap = |law: &[u32], prior: &[u32]| {
        prior[0] * (law[0].min(4) + law[1].min(1))
            + prior[1] * (law[1].min(3) + law[2].min(2))
            + prior[2] * (law[0].min(1) + law[2].min(4))
    };
    for encoded in 1..27 {
        let prior = [encoded % 3, encoded / 3 % 3, encoded / 9];
        let weights = prior.map(BigInt::from);
        let result = compression
            .prior_erasure_recovery(&fine, &weights)
            .unwrap()
            .unwrap();
        let best = (0..=5)
            .flat_map(|a| (0..=5 - a).map(move |b| [a, b, 5 - a - b]))
            .map(|law| overlap(&law, &prior))
            .max()
            .unwrap();
        let scale = 5 * prior.iter().sum::<u32>();
        assert_eq!(
            result.error,
            BigRational::new((scale - best).into(), scale.into())
        );
        let row = result.kernel.simulate(&[1.into()]).unwrap();
        assert_eq!(result.kernel.denominator(), &5.into());
        let captured: BigInt = fine
            .iter()
            .zip(&weights)
            .map(|(target, weight)| {
                target
                    .iter()
                    .zip(&row)
                    .map(|(p, q)| p.min(q))
                    .sum::<BigInt>()
                    * weight
            })
            .sum();
        assert_eq!(captured, best.into());
        let optimum = DeficiencyLp::with_prior(&coarse, &fine, &weights)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(
            result.error,
            BigRational::new(optimum.numerator, optimum.denominator)
        );
    }
}

#[test]
fn minimax_layers_match_full_lp_on_small_arbitrary_experiments() {
    let compression = ReportCompression::new(vec![0; 3], 1).unwrap();
    let rows = [
        [3, 0, 0],
        [0, 3, 0],
        [0, 0, 3],
        [1, 0, 2],
        [2, 1, 0],
        [1, 1, 1],
    ]
    .map(|row| row.map(BigInt::from).to_vec());
    for mask in 1..(1 << rows.len()) {
        let fine: Vec<_> = rows
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, row)| row.clone())
            .collect();
        let certified = compression
            .certified_minimax_erasure_recovery(&fine, LIMITS)
            .unwrap()
            .unwrap();
        let result = certified.recovery;
        assert_eq!(certified.weights.len(), fine.len());
        assert!(certified.weights.iter().all(|w| *w >= BigInt::ZERO));
        let weight_sum = certified.weights.iter().sum::<BigInt>();
        assert!(weight_sum > BigInt::ZERO);
        let coarse = compression.garble(&fine).unwrap();
        let optimum = DeficiencyLp::new(&coarse, &fine)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(
            result.bound,
            BigRational::new(optimum.numerator, optimum.denominator)
        );
        let law = result.kernel.simulate(&[1.into()]).unwrap();
        let scale = result.kernel.denominator() * 3_i32;
        let errors: Vec<_> = fine
            .iter()
            .map(|row| {
                let residual: BigInt = law
                    .iter()
                    .zip(row)
                    .map(|(q, p)| (q * 3_i32 - p * result.kernel.denominator()).max(BigInt::ZERO))
                    .sum();
                BigRational::new(residual, scale.clone())
            })
            .collect();
        assert_eq!(errors.iter().max(), Some(&result.bound));
        let weighted_error = errors
            .iter()
            .zip(&certified.weights)
            .map(|(error, weight)| error * BigRational::from_integer(weight.clone()))
            .sum::<BigRational>()
            / BigRational::from_integer(weight_sum);
        assert_eq!(weighted_error, result.bound);
        assert_eq!(
            errors.iter().position(|e| *e == result.bound),
            Some(result.worst_parameter)
        );
    }
}

#[test]
fn erasure_certificate_prior_replays_in_the_general_weighted_lp() {
    let compression = ReportCompression::new(vec![0; 3], 1).unwrap();
    for (rows, zero_error) in [
        ([[4, 1, 0], [0, 3, 2], [1, 0, 4]], false),
        ([[4, 1, 0]; 3], true),
    ] {
        let fine = rows.map(|row| row.map(BigInt::from).to_vec());
        let certificate = compression
            .certified_minimax_erasure_recovery(&fine, LIMITS)
            .unwrap()
            .unwrap();
        let coarse = compression.garble(&fine).unwrap();
        let weighted = DeficiencyLp::with_prior(&coarse, &fine, &certificate.weights)
            .unwrap()
            .solve(LIMITS)
            .unwrap()
            .optimum;
        assert_eq!(
            certificate.recovery.bound,
            BigRational::new(weighted.numerator, weighted.denominator)
        );
        assert_eq!(certificate.recovery.bound == BigRational::ZERO, zero_error);
    }
}

#[test]
fn minimax_layers_respect_tableau_limits_and_allow_fractional_recovery() {
    let compression = ReportCompression::new(vec![0; 3], 1).unwrap();
    let fine = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map(|r| r.map(BigInt::from).to_vec());
    let compact = SolveLimits {
        tableau_cells: 144,
        ..LIMITS
    };
    let result = compression
        .minimax_erasure_recovery(&fine, compact)
        .unwrap()
        .unwrap();
    assert_eq!(result.bound, BigRational::new(2.into(), 3.into()));
    for cell in result.kernel.simulate(&[1.into()]).unwrap() {
        assert_eq!(cell * 3, *result.kernel.denominator());
    }
    let coarse = compression.garble(&fine).unwrap();
    assert_eq!(
        DeficiencyLp::new(&coarse, &fine)
            .unwrap()
            .solve(compact)
            .err(),
        Some(SolveError::TableauSizeLimit)
    );
    assert_eq!(
        compression
            .minimax_erasure_recovery(
                &fine,
                SolveLimits {
                    tableau_cells: 143,
                    ..compact
                }
            )
            .err(),
        Some(SupportErasureError::Solve(SolveError::TableauSizeLimit))
    );
    let nonconstant = ReportCompression::new(vec![0, 1, 0], 2).unwrap();
    assert!(nonconstant
        .minimax_erasure_recovery(&fine, LIMITS)
        .unwrap()
        .is_none());
}

#[test]
fn prior_marginals_handle_equal_breakpoints_and_partial_final_layer() {
    let compression = ReportCompression::new(vec![0; 3], 1).unwrap();
    let fine = [[2, 3, 0], [2, 0, 3], [0, 0, 5]].map(|row| row.map(BigInt::from).to_vec());
    let scale = BigInt::from(1) << 130_usize;
    let weights = [scale.clone(), scale, BigInt::ZERO];
    let result = compression
        .prior_erasure_recovery(&fine, &weights)
        .unwrap()
        .unwrap();
    assert_eq!(
        result.kernel.simulate(&[1.into()]).unwrap(),
        [2, 3, 0].map(BigInt::from)
    );
    assert_eq!(result.error, BigRational::new(3.into(), 10.into()));
    let partial = [[4, 1, 0], [4, 0, 1], [0, 2, 3]].map(|row| row.map(BigInt::from).to_vec());
    let result = compression
        .prior_erasure_recovery(&partial, &[2.into(), 2.into(), 3.into()])
        .unwrap()
        .unwrap();
    assert_eq!(
        result.kernel.simulate(&[1.into()]).unwrap(),
        [3, 1, 1].map(BigInt::from)
    );
    assert_eq!(result.error, BigRational::new(13.into(), 35.into()));
    let split = ReportCompression::new(vec![0, 1, 0], 2).unwrap();
    assert!(split
        .prior_erasure_recovery(&fine, &weights)
        .unwrap()
        .is_none());
    assert!(matches!(
        compression.prior_erasure_recovery(&fine, &[]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::PriorLengthMismatch
        ))
    ));
}

#[test]
fn balanced_erasure_accepts_nonuniform_balancing_prior_and_rejects_near_misses() {
    let compression = ReportCompression::new(vec![0, 0, 0], 1).unwrap();
    let fine =
        [[0, 1, 1], [1, 0, 1], [1, 1, 0], [0, 1, 1]].map(|row| row.map(BigInt::from).to_vec());
    let weights = [1, 2, 2, 1].map(BigInt::from);
    let result = compression
        .balanced_erasure_recovery(&fine, &weights)
        .unwrap()
        .unwrap();
    assert_eq!(result.bound, BigRational::new(1.into(), 3.into()));
    let reports = compression.garble(&fine).unwrap();
    let optimum = DeficiencyLp::with_prior(&reports, &fine, &weights)
        .unwrap()
        .solve(LIMITS)
        .unwrap()
        .optimum;
    assert_eq!(
        BigRational::new(optimum.numerator, optimum.denominator),
        result.bound
    );
    let sparse = [0, 2, 2, 2].map(BigInt::from);
    assert!(compression
        .balanced_erasure_recovery(&fine, &sparse)
        .unwrap()
        .is_some());
    let uniform = [1, 1, 1, 1].map(BigInt::from);
    assert!(compression
        .balanced_erasure_recovery(&fine, &uniform)
        .unwrap()
        .is_none());
    let mut nonuniform = fine.clone();
    nonuniform[0] = [0, 2, 0].map(BigInt::from).to_vec();
    assert!(compression
        .balanced_erasure_recovery(&nonuniform, &weights)
        .unwrap()
        .is_none());
    let split = ReportCompression::new(vec![0, 0, 1], 2).unwrap();
    assert!(split
        .balanced_erasure_recovery(&fine, &weights)
        .unwrap()
        .is_none());
    assert!(matches!(
        compression.balanced_erasure_recovery(&fine, &[]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::PriorLengthMismatch
        ))
    ));
}

#[test]
fn classification_only_payoffs_can_miss_the_recovery_optimum() {
    let compression = ReportCompression::new(vec![0, 0, 0], 1).unwrap();
    let fine = [[0, 1, 1], [1, 0, 1], [1, 1, 0]].map(|row| row.map(BigInt::from).to_vec());
    let reports = compression.garble(&fine).unwrap();
    let lp = compression.recovery_problem(&reports, &fine).unwrap();
    let solved = lp.solve(LIMITS).unwrap();
    let witness = lp.decision_witness(solved.certificate()).unwrap();
    let optimum = BigRational::new(solved.optimum.numerator, solved.optimum.denominator);
    assert_eq!(optimum, BigRational::new(1.into(), 3.into()));
    assert_eq!(
        BigRational::new(
            &witness.target_score - &witness.source_score,
            witness.score_denominator
        ),
        optimum
    );
    let mut largest = BigRational::ZERO;
    for a in 0..=4 {
        for b in 0..=4 {
            for c in 0..=4 {
                if a + b + c == 0 {
                    continue;
                }
                let weights = [a, b, c].map(BigInt::from);
                let bound = compression
                    .classification_recovery_bound(&fine, &weights)
                    .unwrap();
                assert!(bound.bound >= BigRational::ZERO);
                largest = largest.max(bound.bound);
            }
        }
    }
    assert_eq!(largest, BigRational::new(1.into(), 4.into()));
    assert!(largest < optimum);
}

#[test]
fn classification_uses_supplied_prior_and_handles_unseen_reports() {
    let compression = ReportCompression::new(vec![0, 1, 0, 2], 3).unwrap();
    let fine = [[3, 0, 0, 0], [0, 1, 2, 0], [1, 0, 2, 0]].map(|row| row.map(BigInt::from).to_vec());
    let weights = [1, 2, 0].map(BigInt::from);
    let bound = compression
        .classification_recovery_bound(&fine, &weights)
        .unwrap();
    assert_eq!(bound.fine_correct_mass, 9.into());
    assert_eq!(bound.report_correct_mass, 6.into());
    assert_eq!(bound.bound, BigRational::new(1.into(), 3.into()));
    let reports = compression.garble(&fine).unwrap();
    let prior_lp = DeficiencyLp::with_prior(&reports, &fine, &weights)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert!(
        bound.bound <= BigRational::new(prior_lp.optimum.numerator, prior_lp.optimum.denominator)
    );
    for (weights, error) in [
        (vec![0, 0], ProblemError::PriorLengthMismatch),
        (
            vec![0, -1, 0],
            ProblemError::NegativePriorWeight { parameter: 1 },
        ),
        (vec![0, 0, 0], ProblemError::ZeroPriorMass),
    ] {
        let weights: Vec<_> = weights.into_iter().map(BigInt::from).collect();
        assert_eq!(
            compression.classification_recovery_bound(&fine, &weights),
            Err(CompressionError::InvalidExperiment(error))
        );
    }
}

#[test]
fn strongest_pair_search_finds_a_larger_bound_than_the_first_mismatch() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[2, 0, 8, 0], [1, 1, 8, 0], [0, 2, 0, 8]].map(|row| row.map(BigInt::from).to_vec());
    let initial = compression.recovery_lower_bound(&fine, 0, 1, 0).unwrap();
    let best = compression
        .strongest_pair_recovery_bound(&fine)
        .unwrap()
        .unwrap();
    // The selected example's answer is cross-checked over a finer uniform grid below.
    assert_eq!(initial.bound, BigRational::new(1.into(), 20.into()));
    assert_eq!(best.witness.bound, BigRational::new(1.into(), 2.into()));
    let coarse = compression.garble(&fine).unwrap();
    let mut by_grid = BigRational::ZERO;
    for first in 0..fine.len() {
        for second in first + 1..fine.len() {
            for a in 0..=600_i32 {
                let b = 600 - a;
                let positive = |p: &[BigInt], q: &[BigInt]| {
                    p.iter()
                        .zip(q)
                        .map(|(p, q)| (p * a - q * b).max(BigInt::ZERO))
                        .sum::<BigInt>()
                };
                let gap = positive(&fine[first], &fine[second])
                    - positive(&coarse[first], &coarse[second]);
                by_grid = by_grid.max(BigRational::new(gap, 6000.into()));
            }
        }
    }
    assert_eq!(best.witness.bound, by_grid);
    let checked = compression
        .recovery_lower_bound(&fine, best.first, best.second, best.report)
        .unwrap();
    assert_eq!(best.witness.bound, checked.bound);
    assert!(compression
        .strongest_pair_recovery_bound(&fine[..1])
        .unwrap()
        .is_none());
}

#[test]
fn a_reference_conditional_is_feasible_but_need_not_be_minimax() {
    let compression = ReportCompression::new(vec![0, 0, 1], 2).unwrap();
    let fine = [[5, 0, 0], [0, 5, 0]].map(|row| row.map(BigInt::from).to_vec());
    let upper = compression.recovery_upper_bound(&fine).unwrap();
    assert_eq!(upper.bound, BigRational::from_integer(1.into()));
    assert_eq!(upper.worst_parameter, 1);
    assert_eq!(
        upper.kernel.simulate(&[0.into(), 1.into()]).unwrap(),
        [0, 0, 1].map(BigInt::from)
    );
    let coarse = compression.garble(&fine).unwrap();
    let optimal = compression
        .recovery_problem(&coarse, &fine)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(optimal.optimum.numerator * 2, optimal.optimum.denominator);
    let reversed = [fine[1].clone(), fine[0].clone()];
    let new_reference = compression.recovery_upper_bound(&reversed).unwrap();
    assert_eq!(new_reference.bound, upper.bound);
    assert_eq!(
        new_reference
            .kernel
            .simulate(&[1.into(), 0.into()])
            .unwrap(),
        [0, 1, 0].map(BigInt::from)
    );
}

#[test]
fn pair_bound_can_be_exact_or_strictly_below_the_optimum() {
    let compression = ReportCompression::new(vec![0, 0, 0, 1], 2).unwrap();
    let fine = [[7, 0, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0]].map(|row| row.map(BigInt::from).to_vec());
    for parameter_count in [2, 3] {
        let family = &fine[..parameter_count];
        let coarse = compression.garble(family).unwrap();
        let solved = compression
            .recovery_problem(&coarse, family)
            .unwrap()
            .solve(LIMITS)
            .unwrap();
        let bound = compression.recovery_lower_bound(family, 0, 1, 0).unwrap();
        assert_eq!(bound.fine_positive_mass, 49.into());
        assert_eq!(bound.reported_positive_mass, BigInt::ZERO);
        assert_eq!(bound.bound, BigRational::new(1.into(), 2.into()));
        assert_eq!(
            BigRational::new(solved.optimum.numerator, solved.optimum.denominator),
            BigRational::new((parameter_count - 1).into(), parameter_count.into())
        );
    }
    let unseen = compression.recovery_lower_bound(&fine, 0, 1, 1).unwrap();
    assert_eq!(unseen.bound, BigRational::ZERO);
    for rows in [&fine[..1], &fine[..]] {
        assert!(matches!(
            compression.binary_recovery_deficiency(rows),
            Err(CompressionError::ExpectedTwoParameters)
        ));
    }
    assert!(matches!(
        compression.recovery_lower_bound(&fine, 3, 1, 0),
        Err(CompressionError::InvalidRecoveryWitness)
    ));
    assert!(matches!(
        compression.recovery_lower_bound(&fine, 0, 1, 2),
        Err(CompressionError::InvalidRecoveryWitness)
    ));
}

#[test]
fn conditional_recovery_reduces_scales_and_handles_unseen_reports() {
    let compression = ReportCompression::new(vec![0, 1, 2, 0, 1], 3).unwrap();
    let unit = BigInt::from(1) << 160_usize;
    let fine = [[2, 6, 0, 4, 6], [4, 3, 0, 8, 3], [0, 9, 0, 0, 9]]
        .map(|row| row.iter().map(|amount| &unit * amount).collect::<Vec<_>>());
    let kernel = compression.exact_recovery(&fine).unwrap();
    assert_eq!(kernel.denominator(), &6.into());
    assert_eq!(
        kernel.simulate(&[0, 0, 1].map(BigInt::from)).unwrap(),
        [0, 0, 6, 0, 0].map(BigInt::from)
    );
    let coarse = compression.garble(&fine).unwrap();
    for (reported, original) in coarse.iter().zip(&fine) {
        assert_eq!(
            kernel.simulate(reported).unwrap(),
            original.iter().map(|cell| cell * 6).collect::<Vec<_>>()
        );
    }
}

#[test]
fn conditional_recovery_refuses_invalid_experiments() {
    let compression = ReportCompression::new(vec![0, 0], 1).unwrap();
    assert!(matches!(
        compression.exact_recovery(&[]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::EmptyExperiment
        ))
    ));
    assert!(matches!(
        compression.exact_recovery(&[vec![0.into(), 0.into()]]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::InconsistentMass { parameter: 0 }
        ))
    ));
    assert!(matches!(
        compression.exact_recovery(&[vec![1.into(), 0.into()], vec![1.into(), 1.into()]]),
        Err(CompressionError::InvalidExperiment(
            ProblemError::InconsistentMass { parameter: 1 }
        ))
    ));
    assert!(matches!(
        compression.exact_recovery(&[vec![(-1).into(), 3.into()]]),
        Err(CompressionError::Garbling { parameter: 0, .. })
    ));
}

#[test]
fn modal_fiber_recovery_matches_all_small_prior_lp_optima() {
    let compression = ReportCompression::new(vec![1, 0, 1, 0], 2).unwrap();
    let fine = (0..4)
        .map(|i| {
            (0..4)
                .map(|j| BigInt::from(u8::from(i == j)))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let coarse = compression.garble(&fine).unwrap();
    let mut checked = 0;
    for code in 1..81 {
        let weights = [code % 3, code / 3 % 3, code / 9 % 3, code / 27];
        let prior = weights.map(BigInt::from);
        let result = compression.point_recovery_with_prior(&prior).unwrap();
        let expected = weights[0].min(weights[2]) + weights[1].min(weights[3]);
        assert_eq!(result.error_weight, expected.into());
        assert_eq!(result.prior_weight, weights.iter().sum::<i32>().into());
        let first_point = if weights[1] >= weights[3] { 1 } else { 3 };
        let second_point = if weights[0] >= weights[2] { 0 } else { 2 };
        assert_eq!(result.chosen_points, [first_point, second_point]);
        let mut direct = BigInt::ZERO;
        for (point, row) in coarse.iter().enumerate() {
            let recovered = result.kernel.simulate(row).unwrap();
            assert_eq!(recovered.iter().sum::<BigInt>(), 1.into());
            direct += &prior[point] * (BigInt::from(1) - &recovered[point]);
        }
        assert_eq!(direct, result.error_weight);
        let lp = DeficiencyLp::with_prior(&coarse, &fine, &prior)
            .unwrap()
            .solve(LIMITS)
            .unwrap();
        assert_eq!(
            &result.error_weight * &lp.optimum.denominator,
            &lp.optimum.numerator * &result.prior_weight
        );
        checked += 1;
    }
    assert_eq!(checked, 80);
}

#[test]
fn prior_recovery_checks_the_parameter_weights_and_support() {
    let compression = ReportCompression::new(vec![0, 1, 1, 0, 1], 2).unwrap();
    assert_eq!(
        compression.point_recovery_with_prior(&[]).err(),
        Some(ProblemError::PriorLengthMismatch)
    );
    assert_eq!(
        compression
            .point_recovery_with_prior(&[0, 0, -1, 0, 0].map(BigInt::from))
            .err(),
        Some(ProblemError::NegativePriorWeight { parameter: 2 })
    );
    assert_eq!(
        compression
            .point_recovery_with_prior(&[0, 0, 0, 0, 0].map(BigInt::from))
            .err(),
        Some(ProblemError::ZeroPriorMass)
    );
    let huge = BigInt::from(1) << 150_usize;
    let result = compression
        .point_recovery_with_prior(&[
            BigInt::ZERO,
            BigInt::ZERO,
            BigInt::ZERO,
            huge.clone(),
            BigInt::ZERO,
        ])
        .unwrap();
    assert_eq!(result.prior_weight, huge);
    assert_eq!(result.error_weight, BigInt::ZERO);
    assert_eq!(result.chosen_points, [3, 1]);
    let mixed = compression
        .point_recovery_with_prior(&[3, 5, 6, 2, 7].map(BigInt::from))
        .unwrap();
    assert_eq!(mixed.chosen_points, [0, 4]);
    assert_eq!(mixed.error_weight, 13.into());
    assert_eq!(mixed.prior_weight, 23.into());
}

#[test]
fn largest_fiber_formula_matches_exact_lp_and_every_point_error() {
    for report in [
        vec![0],
        vec![0, 1, 2],
        vec![0, 0, 0],
        vec![0, 1, 0, 1, 1],
        vec![0, 1, 2, 1, 2, 2],
        vec![2, 1, 0, 2, 1, 0],
    ] {
        let fine_count = report.len();
        let reports = 1 + report.iter().copied().max().unwrap();
        let compression = ReportCompression::new(report.clone(), reports).unwrap();
        let result = compression.point_recovery();
        let fiber_size = |label| report.iter().filter(|&&r| r == label).count();
        let largest = (0..reports).map(fiber_size).max().unwrap();
        let denominator = result.kernel.denominator();
        assert_eq!(fiber_size(result.largest_fiber), largest);
        assert_eq!(
            &result.error_numerator * largest,
            denominator * (largest - 1)
        );
        let fine = (0..fine_count)
            .map(|i| {
                (0..fine_count)
                    .map(|j| BigInt::from(u8::from(i == j)))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let coarse = compression.garble(&fine).unwrap();
        for i in 0..fine_count {
            let simulated = result.kernel.simulate(&coarse[i]).unwrap();
            assert_eq!(simulated.iter().sum::<BigInt>(), *denominator);
            assert_eq!(
                (denominator - &simulated[i]) * fiber_size(report[i]),
                denominator * (fiber_size(report[i]) - 1)
            );
            assert!(denominator - &simulated[i] <= result.error_numerator);
        }
        let lp = compression
            .recovery_problem(&coarse, &fine)
            .unwrap()
            .solve(LIMITS)
            .unwrap();
        assert_eq!(
            &result.error_numerator * &lp.optimum.denominator,
            &lp.optimum.numerator * denominator
        );
    }
}

const LIMITS: SolveLimits = SolveLimits {
    tableau_cells: 40_000,
    pivots: 1_000,
};

#[test]
fn recovers_a_nonconstant_task_but_loses_experiment_information() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let task = [false, false, true, true];
    let decode = compression.task_decoder(&task).unwrap();
    assert_eq!(decode[&0], &false);
    assert_eq!(decode[&1], &true);
    assert!(matches!(
        compression.task_decoder(&[false, true, false, true]),
        Err(CompressionError::TaskCollision)
    ));
    let fine = (0..4)
        .map(|i| {
            (0..4)
                .map(|j| BigInt::from(u8::from(i == j)))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let coarse = compression.garble(&fine).unwrap();
    assert_eq!(
        coarse,
        [[1, 0], [1, 0], [0, 1], [0, 1]].map(|r| r.map(BigInt::from).to_vec())
    );
    let forward = DeficiencyLp::new(&fine, &coarse)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(forward.optimum.numerator, BigInt::ZERO);
    let reverse = compression.recovery_problem(&coarse, &fine).unwrap();
    let solved = reverse.solve(LIMITS).unwrap();
    assert_eq!(&solved.optimum.numerator * 2, solved.optimum.denominator);
    let witness = reverse.decision_witness(solved.certificate()).unwrap();
    assert_eq!(
        (&witness.target_score - &witness.source_score) * 2,
        witness.score_denominator
    );
}

#[test]
fn lossy_partition_can_still_preserve_a_restricted_experiment() {
    let compression = ReportCompression::new(vec![0, 0, 1, 1], 2).unwrap();
    let fine = [[1, 1, 0, 0], [0, 0, 1, 1]].map(|row| row.map(BigInt::from).to_vec());
    let compressed = compression.garble(&fine).unwrap();
    let recovery = compression
        .recovery_problem(&compressed, &fine)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(recovery.optimum.numerator, BigInt::ZERO);
}

#[test]
fn rejects_bad_labels_and_changed_experiments() {
    assert!(matches!(
        ReportCompression::new(vec![0, 2], 2),
        Err(CompressionError::InvalidReport { observation: 1 })
    ));
    assert!(matches!(
        ReportCompression::new(vec![0, 0], 2),
        Err(CompressionError::EmptyReport { report: 1 })
    ));
    let compression = ReportCompression::new(vec![0, 1, 0], 2).unwrap();
    assert!(matches!(
        compression.task_decoder(&[0, 0]),
        Err(CompressionError::TaskLengthMismatch)
    ));
    let fine = [[5, 3, 2]].map(|row| row.map(BigInt::from).to_vec());
    assert_eq!(
        compression.garble(&fine).unwrap(),
        vec![vec![7.into(), 3.into()]]
    );
    let changed = [vec![3.into(), 7.into()]];
    assert!(matches!(
        compression.recovery_problem(&changed, &fine),
        Err(CompressionError::CompressionMismatch)
    ));
}
