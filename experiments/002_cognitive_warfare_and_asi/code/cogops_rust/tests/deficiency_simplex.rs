use inquiry_boundary::deficiency_lp::{DeficiencyLp, SolveError, SolveLimits};
use inquiry_boundary::BigInt;

const LIMITS: SolveLimits = SolveLimits {
    tableau_cells: 20_000,
    pivots: 500,
};

fn masses<const N: usize>(rows: &[[i32; N]]) -> Vec<Vec<BigInt>> {
    rows.iter()
        .map(|row| row.map(BigInt::from).to_vec())
        .collect()
}

#[test]
fn solves_binary_erasure_and_replays_the_returned_certificate() {
    let source = masses(&[[5], [5]]);
    let target = masses(&[[5, 0], [0, 5]]);
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let solved = problem.solve(LIMITS).unwrap();
    assert_eq!(&solved.optimum.numerator * 2, solved.optimum.denominator);
    let replayed = problem.verify(solved.certificate()).unwrap();
    assert_eq!(replayed.numerator, solved.optimum.numerator);
    assert_eq!(replayed.denominator, solved.optimum.denominator);
    assert_eq!(
        replayed.kernel.simulate(&source[0]).unwrap(),
        vec![replayed.numerator.clone(), replayed.numerator]
    );
    let exact = problem
        .solve(SolveLimits {
            pivots: solved.pivots,
            ..LIMITS
        })
        .unwrap();
    assert_eq!(exact.pivots, solved.pivots);
    assert!(matches!(
        problem.solve(SolveLimits {
            pivots: solved.pivots - 1,
            ..LIMITS
        }),
        Err(SolveError::PivotLimit)
    ));
    let cells = (problem.rows().len() + 1) * (problem.rows().len() + problem.columns() + 1);
    assert!(matches!(
        problem.solve(SolveLimits {
            tableau_cells: cells - 1,
            ..LIMITS
        }),
        Err(SolveError::TableauSizeLimit)
    ));
    assert!(problem
        .solve(SolveLimits {
            tableau_cells: cells,
            ..LIMITS
        })
        .is_ok());
}

#[test]
fn matches_closed_form_for_every_small_binary_target_pair() {
    let source = masses(&[[4], [4], [4]]);
    for left in 0_i32..=4 {
        for right in left..=4 {
            let target = masses(&[[left, 4 - left], [right, 4 - right], [left, 4 - left]]);
            let solved = DeficiencyLp::new(&source, &target)
                .unwrap()
                .solve(LIMITS)
                .unwrap();
            assert_eq!(
                &solved.optimum.numerator * 8,
                &solved.optimum.denominator * (right - left)
            );
        }
    }
}

#[test]
fn distinguishes_exact_garbling_from_the_reverse_noisy_experiment() {
    let clean = masses(&[[4, 0], [0, 4]]);
    let noisy = masses(&[[3, 1], [1, 3]]);
    let identity = DeficiencyLp::new(&clean, &clean)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    let garbled = DeficiencyLp::new(&clean, &noisy)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(identity.optimum.numerator, BigInt::ZERO);
    assert_eq!(garbled.optimum.numerator, BigInt::ZERO);
    // The noisy source separates its two rows by TV 1/2, and a kernel
    // cannot improve that separation. The identity kernel meets the bound.
    let reverse = DeficiencyLp::new(&noisy, &clean)
        .unwrap()
        .solve(LIMITS)
        .unwrap();
    assert_eq!(&reverse.optimum.numerator * 4, reverse.optimum.denominator);
}

#[test]
fn solves_three_distinct_point_targets_with_a_single_source_observation() {
    let source = masses(&[[1], [1], [1]]);
    let target = masses(&[[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let result = problem.solve(LIMITS).unwrap();
    assert_eq!(
        &result.optimum.numerator * 3,
        &result.optimum.denominator * 2
    );
}
