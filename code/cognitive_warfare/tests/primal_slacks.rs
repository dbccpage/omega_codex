use inquiry_boundary::bounded_loss::{PrimalError, SimulationCase, StochasticKernel};
use inquiry_boundary::BigInt;

#[test]
fn minimal_slacks_agree_with_independent_uniform_variation() {
    let mut checked = 0;
    for first in 0..=3 {
        for second in 0..=3 {
            let kernel = StochasticKernel::new(
                [[first, 3 - first], [second, 3 - second]]
                    .map(|row| row.map(BigInt::from).to_vec())
                    .to_vec(),
                2,
                3.into(),
            )
            .unwrap();
            for p in 0..=5 {
                for q in 0..=5 {
                    let source = [p, 5 - p].map(BigInt::from);
                    let target = [q, 5 - q].map(BigInt::from);
                    let cases = [SimulationCase {
                        source: &source,
                        target: &target,
                    }];
                    let difference: i32 = first * p + second * (5 - p) - 3 * q;
                    let variation = difference.abs();
                    let slacks = kernel.minimal_slacks(&cases).unwrap();
                    assert_eq!(slacks, vec![vec![variation.into(), variation.into()]]);
                    assert_eq!(
                        kernel.verify_primal_slacks(&cases, &slacks, &variation.into()),
                        Ok(())
                    );
                    if variation > 0 {
                        assert_eq!(
                            kernel.verify_primal_slacks(&cases, &slacks, &(variation - 1).into()),
                            Err(PrimalError::ExcessSlack { parameter: 0 })
                        );
                    }
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 576);
}

#[test]
fn replays_supplied_slacks_and_refuses_mutations() {
    let kernel = StochasticKernel::new(vec![vec![2.into(), 1.into()]], 2, 3.into()).unwrap();
    let source = [4.into()];
    let first = [2.into(), 2.into()];
    let second = [0.into(), 4.into()];
    let cases = [
        SimulationCase {
            source: &source,
            target: &first,
        },
        SimulationCase {
            source: &source,
            target: &second,
        },
    ];
    let mut slacks = vec![vec![3.into(), 2.into()], vec![8.into(), 8.into()]];
    assert_eq!(
        kernel.verify_primal_slacks(&cases, &slacks, &8.into()),
        Ok(())
    );
    slacks[1][1] = 7.into();
    assert_eq!(
        kernel.verify_primal_slacks(&cases, &slacks, &8.into()),
        Err(PrimalError::SlackTooSmall {
            parameter: 1,
            index: 1
        })
    );
    slacks[1][1] = 9.into();
    assert_eq!(
        kernel.verify_primal_slacks(&cases, &slacks, &8.into()),
        Err(PrimalError::ExcessSlack { parameter: 1 })
    );
    assert_eq!(
        kernel.verify_primal_slacks(&cases, &slacks[..1], &8.into()),
        Err(PrimalError::SlackParameterCountMismatch)
    );
    slacks[1].pop();
    assert_eq!(
        kernel.verify_primal_slacks(&cases, &slacks, &8.into()),
        Err(PrimalError::SlackLengthMismatch { parameter: 1 })
    );
}

#[test]
fn rejects_invalid_experiments_and_handles_exact_large_slacks() {
    let unit = BigInt::from(1) << 180_usize;
    let kernel =
        StochasticKernel::new(vec![vec![unit.clone(), BigInt::ZERO]], 2, unit.clone()).unwrap();
    let source = std::slice::from_ref(&unit);
    let target = [BigInt::ZERO, unit.clone()];
    let cases = [SimulationCase {
        source,
        target: &target,
    }];
    let gap = &unit * &unit;
    let slacks = kernel.minimal_slacks(&cases).unwrap();
    assert_eq!(slacks, vec![vec![gap.clone(), gap.clone()]]);
    assert_eq!(kernel.verify_primal_slacks(&cases, &slacks, &gap), Ok(()));
    for (target, error) in [
        (
            &target[..1],
            PrimalError::TargetLengthMismatch { parameter: 0 },
        ),
        (
            &[BigInt::ZERO, BigInt::ZERO][..],
            PrimalError::UnequalMass { parameter: 0 },
        ),
        (
            &[BigInt::from(-1), BigInt::ZERO],
            PrimalError::NegativeTargetMass {
                parameter: 0,
                index: 0,
            },
        ),
    ] {
        assert_eq!(
            kernel.minimal_slacks(&[SimulationCase { source, target }]),
            Err(error)
        );
    }
    assert_eq!(
        kernel.verify_primal_slacks(&[], &[], &(-1).into()),
        Err(PrimalError::NegativeTolerance)
    );
}
