use inquiry_boundary::deficiency_lp::{
    Certificate, DeficiencyLp, PriorCertificateError, SolveLimits,
};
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

fn compare(source: &[Vec<BigInt>], target: &[Vec<BigInt>]) {
    let uniform = DeficiencyLp::new(source, target).unwrap();
    let solved = uniform.solve(LIMITS).unwrap();
    let lifted = uniform.least_favorable_prior(solved.certificate()).unwrap();
    let witness = uniform.decision_witness(solved.certificate()).unwrap();
    assert_eq!(lifted.weights(), witness.weights);
    let weighted = DeficiencyLp::with_prior(source, target, lifted.weights()).unwrap();
    let optimized = weighted.solve(LIMITS).unwrap();
    assert_eq!(
        &lifted.optimum.numerator * &optimized.optimum.denominator,
        &optimized.optimum.numerator * &lifted.optimum.denominator,
    );
    assert_eq!(
        &lifted.optimum.numerator * &solved.optimum.denominator,
        solved.optimum.numerator * &lifted.optimum.denominator,
    );
    let bayes = weighted.decision_witness(lifted.certificate()).unwrap();
    assert_eq!(
        (&bayes.target_score - &bayes.source_score) * &lifted.optimum.denominator,
        &lifted.optimum.numerator * &bayes.score_denominator,
    );
}

#[test]
fn lifted_and_independently_optimized_priors_agree_for_binary_experiments() {
    for a in 0..=2 {
        for b in 0..=2 {
            for c in 0..=2 {
                for d in 0..=2 {
                    compare(
                        &table(&[[a, 2 - a], [b, 2 - b]]),
                        &table(&[[c, 2 - c], [d, 2 - d]]),
                    );
                }
            }
        }
    }
}

#[test]
fn lifted_certificate_handles_rectangular_and_three_target_experiments() {
    compare(
        &table(&[[5, 0], [2, 3], [0, 5]]),
        &table(&[[3, 0, 2], [1, 4, 0], [0, 2, 3]]),
    );
    compare(
        &table(&[[1], [1], [1]]),
        &table(&[[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
    );
}

#[test]
fn padding_a_zero_dual_produces_a_prior_and_invalid_replay_is_rejected() {
    let source = table(&[[1, 0], [0, 1]]);
    let uniform = DeficiencyLp::new(&source, &source).unwrap();
    let solved = uniform.solve(LIMITS).unwrap();
    let cert = solved.certificate();
    let zero = vec![BigInt::ZERO; cert.dual.len()];
    let lifted = uniform
        .least_favorable_prior(Certificate {
            dual: &zero,
            ..cert
        })
        .unwrap();
    assert_eq!(
        lifted.weights(),
        &[cert.dual_denominator.clone(), BigInt::ZERO]
    );
    assert_eq!(lifted.optimum.numerator, BigInt::ZERO);
    assert!(matches!(
        uniform.least_favorable_prior(Certificate { dual: &[], ..cert }),
        Err(PriorCertificateError::InvalidUniformCertificate(_))
    ));
    let weighted = DeficiencyLp::with_prior(&source, &source, lifted.weights()).unwrap();
    assert!(matches!(
        weighted.least_favorable_prior(lifted.certificate()),
        Err(PriorCertificateError::ExpectedUniformProblem)
    ));
}
