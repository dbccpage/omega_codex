use inquiry_boundary::deficiency_lp::{DeficiencyLp, ProblemError, SolveLimits};
use inquiry_boundary::BigInt;

const LIMITS: SolveLimits = SolveLimits {
    tableau_cells: 20_000,
    pivots: 500,
};

fn table<const N: usize>(rows: &[[i32; N]]) -> Vec<Vec<BigInt>> {
    rows.iter()
        .map(|row| row.map(BigInt::from).to_vec())
        .collect()
}

#[test]
fn binary_erasure_matches_every_small_prior_and_exhibits_strict_separation() {
    let source = table(&[[7], [7]]);
    let target = table(&[[7, 0], [0, 7]]);
    let uniform = DeficiencyLp::new(&source, &target)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(&uniform.optimum.numerator * 2, uniform.optimum.denominator);
    for a in 0_i32..=5 {
        for b in 0_i32..=5 {
            if a + b == 0 {
                continue;
            }
            let prior = [a, b].map(BigInt::from);
            let problem = DeficiencyLp::with_prior(&source, &target, &prior).unwrap();
            let solved = problem.solve(LIMITS).unwrap();
            assert_eq!(
                &solved.optimum.numerator * (a + b),
                &solved.optimum.denominator * a.min(b)
            );
            let twice = &solved.optimum.numerator * 2_i32;
            assert_eq!(
                twice.cmp(&solved.optimum.denominator),
                if a == b {
                    std::cmp::Ordering::Equal
                } else {
                    std::cmp::Ordering::Less
                }
            );
            let witness = problem.decision_witness(solved.certificate()).unwrap();
            assert_eq!(
                &witness.weights[0] * (a + b),
                &witness.prior_denominator * a
            );
            assert_eq!(
                &witness.weights[1] * (a + b),
                &witness.prior_denominator * b
            );
            assert_eq!(
                (&witness.target_score - &witness.source_score) * (a + b),
                &witness.score_denominator * a.min(b)
            );
        }
    }
}

#[test]
fn weighted_witnesses_replay_against_exhaustive_rules_for_three_parameters() {
    let source = table(&[[5, 0], [2, 3], [0, 5]]);
    let target = table(&[[3, 0, 2], [1, 4, 0], [0, 2, 3]]);
    for prior in [[1, 1, 1], [5, 1, 2], [0, 2, 1], [0, 0, 1]].map(|p| p.map(BigInt::from)) {
        let problem = DeficiencyLp::with_prior(&source, &target, &prior).unwrap();
        let solved = problem.solve(LIMITS).unwrap();
        let witness = problem.decision_witness(solved.certificate()).unwrap();
        assert_eq!(
            witness.weights.iter().sum::<BigInt>(),
            witness.prior_denominator
        );
        for (experiment, score) in [
            (&source, &witness.source_score),
            (&target, &witness.target_score),
        ] {
            let width = experiment[0].len();
            let best = (0..3_usize.pow(width as u32))
                .map(|mut code| {
                    (0..width)
                        .map(|j| {
                            let action = code % 3;
                            code /= 3;
                            (0..prior.len())
                                .map(|t| &experiment[t][j] * &witness.weighted_payoffs[t][action])
                                .sum::<BigInt>()
                        })
                        .sum::<BigInt>()
                })
                .max()
                .unwrap();
            assert_eq!(&best, score);
        }
        assert_eq!(
            (&witness.target_score - &witness.source_score) * &solved.optimum.denominator,
            &solved.optimum.numerator * &witness.score_denominator
        );
    }
}

#[test]
fn validates_prior_and_rejects_replay_with_changed_weights() {
    let source = table(&[[1], [1]]);
    let target = table(&[[1, 0], [0, 1]]);
    assert_eq!(
        DeficiencyLp::with_prior(&source, &target, &[1.into()]).err(),
        Some(ProblemError::PriorLengthMismatch)
    );
    assert_eq!(
        DeficiencyLp::with_prior(&source, &target, &[1.into(), (-1).into()]).err(),
        Some(ProblemError::NegativePriorWeight { parameter: 1 })
    );
    assert_eq!(
        DeficiencyLp::with_prior(&source, &target, &[BigInt::ZERO, BigInt::ZERO]).err(),
        Some(ProblemError::ZeroPriorMass)
    );
    let weights = [3.into(), 1.into()];
    let solved = DeficiencyLp::with_prior(&source, &target, &weights)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert!(
        DeficiencyLp::with_prior(&source, &target, &[1.into(), 3.into()])
            .unwrap()
            .verify(solved.certificate())
            .is_err()
    );
}
