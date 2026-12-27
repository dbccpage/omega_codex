use inquiry_boundary::deficiency_lp::{
    Certificate, CertificateError, DecisionWitness, DecisionWitnessError, DeficiencyLp, SolveLimits,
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

fn check_against_all_rules(
    experiment: &[Vec<BigInt>],
    witness: &DecisionWitness,
    rule: &[usize],
    score: &BigInt,
) {
    let actions = witness.weighted_payoffs[0].len();
    let observations = experiment[0].len();
    let value = |rule: &[usize]| {
        experiment
            .iter()
            .zip(&witness.weighted_payoffs)
            .flat_map(|(row, payoffs)| {
                row.iter()
                    .zip(rule)
                    .map(move |(mass, action)| mass * &payoffs[*action])
            })
            .sum::<BigInt>()
    };
    assert_eq!(&value(rule), score);
    for mut code in 0..actions.pow(observations as u32) {
        let candidate = (0..observations)
            .map(|_| {
                let action = code % actions;
                code /= actions;
                action
            })
            .collect::<Vec<_>>();
        assert!(&value(&candidate) <= score);
    }
}

#[test]
fn generated_witness_matches_every_small_binary_comparison() {
    let mut checked = 0;
    for p in 0..=2 {
        for q in 0..=2 {
            let source = table(&[[p, 2 - p], [q, 2 - q]]);
            for r in 0..=2 {
                for s in 0..=2 {
                    let target = table(&[[r, 2 - r], [s, 2 - s]]);
                    let problem = DeficiencyLp::new(&source, &target).unwrap();
                    let solved = problem.solve(LIMITS).unwrap();
                    let w = problem.decision_witness(solved.certificate()).unwrap();
                    assert_eq!(w.weights.iter().sum::<BigInt>(), w.prior_denominator);
                    for (row, weight) in w.weighted_payoffs.iter().zip(&w.weights) {
                        assert!(row
                            .iter()
                            .all(|payoff| payoff >= &BigInt::ZERO && payoff <= weight));
                    }
                    check_against_all_rules(&source, &w, &w.source_rule, &w.source_score);
                    check_against_all_rules(&target, &w, &w.target_rule, &w.target_score);
                    assert_eq!(
                        (&w.target_score - &w.source_score) * &solved.optimum.denominator,
                        &solved.optimum.numerator * &w.score_denominator
                    );
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 81);
}

#[test]
fn three_disjoint_targets_certify_two_thirds_and_reject_a_mutated_dual() {
    let source = table(&[[1], [1], [1]]);
    let target = table(&[[1, 0, 0], [0, 1, 0], [0, 0, 1]]);
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let solved = problem.solve(LIMITS).unwrap();
    let w = problem.decision_witness(solved.certificate()).unwrap();
    assert_eq!(
        (&w.target_score - &w.source_score) * 3,
        &w.score_denominator * 2
    );
    check_against_all_rules(&source, &w, &w.source_rule, &w.source_score);
    check_against_all_rules(&target, &w, &w.target_rule, &w.target_score);
    let cert = solved.certificate();
    let zero = vec![BigInt::ZERO; cert.dual.len()];
    assert!(matches!(
        problem.decision_witness(Certificate {
            dual: &zero,
            ..cert
        }),
        Err(DecisionWitnessError::Certificate(
            CertificateError::DualityGap
        ))
    ));
}

#[test]
fn exact_garbling_can_pad_an_empty_dual_prior() {
    let source = table(&[[4, 0], [0, 4]]);
    let target = table(&[[3, 1], [1, 3]]);
    let problem = DeficiencyLp::new(&source, &target).unwrap();
    let solved = problem.solve(LIMITS).unwrap();
    let cert = solved.certificate();
    let zero = vec![BigInt::ZERO; cert.dual.len()];
    let w = problem
        .decision_witness(Certificate {
            dual: &zero,
            ..cert
        })
        .unwrap();
    assert_eq!(w.weights, vec![w.prior_denominator, BigInt::ZERO]);
    assert_eq!(w.source_score, BigInt::ZERO);
    assert_eq!(w.target_score, BigInt::ZERO);
}
