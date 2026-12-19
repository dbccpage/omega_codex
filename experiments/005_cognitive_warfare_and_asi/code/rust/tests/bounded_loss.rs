use inquiry_boundary::bounded_loss::{
    bounded_loss, LossError, RiskCase, SimulationError, StochasticKernel,
};
use inquiry_boundary::BigInt;

#[test]
fn finite_signed_differences_match_half_l1_and_attain_bound() {
    let scale = 3;
    let mut cases = 0;
    for a in -3_i32..=3 {
        for b in -3_i32..=3 {
            let differences = [a, b, -a - b];
            let source = differences.map(BigInt::from);
            let target = [0, 0, 0].map(BigInt::from);
            let variation = differences.iter().map(|d| d.abs()).sum::<i32>() / 2;
            for x in 0..=scale {
                for y in 0..=scale {
                    for z in 0..=scale {
                        let loss = [x, y, z];
                        let bound =
                            bounded_loss(&source, &target, &loss.map(BigInt::from), &scale.into())
                                .unwrap();
                        let gap = differences
                            .into_iter()
                            .zip(loss)
                            .map(|(d, l)| d * l)
                            .sum::<i32>();
                        assert_eq!(bound.variation, variation.into());
                        assert_eq!(bound.gap_numerator, gap.into());
                        assert!(gap.abs() <= scale * variation);
                        let event_gap = differences
                            .into_iter()
                            .zip(bound.attaining_event)
                            .filter_map(|(d, selected)| selected.then_some(d * scale))
                            .sum::<i32>();
                        assert_eq!(event_gap, scale * variation);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 3_136);
}

#[test]
fn invalid_inputs_are_distinguished() {
    let zero = BigInt::ZERO;
    let one = BigInt::from(1);
    let one_row = std::slice::from_ref(&one);
    let zero_row = std::slice::from_ref(&zero);
    assert_eq!(
        bounded_loss(one_row, &[], &[], &one),
        Err(LossError::LengthMismatch)
    );
    assert_eq!(
        bounded_loss(&[], &[], &[], &zero),
        Err(LossError::NonpositiveScale)
    );
    assert_eq!(
        bounded_loss(one_row, one_row, &[2.into()], &one),
        Err(LossError::LossOutOfRange { index: 0 })
    );
    assert_eq!(
        bounded_loss(one_row, zero_row, zero_row, &one),
        Err(LossError::UnequalMass)
    );
    assert_eq!(bounded_loss(&[], &[], &[], &one).unwrap().variation, zero);
}

#[test]
fn arbitrary_precision_products_are_exact() {
    let size = BigInt::from(1) << 180_usize;
    let source = [size.clone(), 0.into()];
    let target = [0.into(), size.clone()];
    let result = bounded_loss(&source, &target, &[0.into(), size.clone()], &size).unwrap();
    assert_eq!(result.variation, size);
    assert_eq!(result.gap_numerator, -(&size * &size));
    assert_eq!(result.attaining_event, vec![true, false]);
}

#[test]
fn stochastic_risk_matches_exact_independent_arithmetic() {
    let denominator = 3;
    let loss_scale = 3;
    let mass = 5;
    let mut checked = 0;
    for a in 0..=denominator {
        for b in 0..=denominator {
            let kernel = StochasticKernel::new(
                vec![
                    vec![a.into(), (denominator - a).into()],
                    vec![b.into(), (denominator - b).into()],
                ],
                2,
                denominator.into(),
            )
            .unwrap();
            for p in 0..=mass {
                let source = [p, mass - p].map(BigInt::from);
                let left = a * p + b * (mass - p);
                let right = denominator * mass - left;
                assert_eq!(
                    kernel.simulate(&source).unwrap(),
                    [left, right].map(BigInt::from)
                );
                for q in 0..=mass {
                    let target = [q, mass - q].map(BigInt::from);
                    let delta: i32 = left - denominator * q;
                    let tolerance = delta.abs();
                    for x in 0..=loss_scale {
                        for y in 0..=loss_scale {
                            let loss = [x, y].map(BigInt::from);
                            let case = RiskCase {
                                source: &source,
                                target: &target,
                                loss: &loss,
                            };
                            let reports = kernel
                                .risk_transfer(&[case], &loss_scale.into(), &tolerance.into())
                                .unwrap();
                            let report = &reports[0];
                            assert_eq!(report.variation, tolerance.into());
                            assert_eq!(report.gap_numerator, (delta * (x - y)).into());
                            assert_eq!(report.attaining_event, vec![delta > 0, delta < 0]);
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 9_216);
}

#[test]
fn uniform_tolerance_rejects_a_later_parameter() {
    let kernel = StochasticKernel::new(vec![vec![2.into(), 1.into()]], 2, 3.into()).unwrap();
    let source = [4.into()];
    let target_exact = [0.into(), 4.into()];
    let target_near = [2.into(), 2.into()];
    let loss = [5.into(), 0.into()];
    let cases = [
        RiskCase {
            source: &source,
            target: &target_near,
            loss: &loss,
        },
        RiskCase {
            source: &source,
            target: &target_exact,
            loss: &loss,
        },
    ];
    assert_eq!(
        kernel.risk_transfer(&cases, &5.into(), &2.into()),
        Err(SimulationError::ExcessVariation { parameter: 1 })
    );
    let reports = kernel.risk_transfer(&cases, &5.into(), &8.into()).unwrap();
    assert_eq!(reports[0].gap_numerator, 10.into());
    assert_eq!(reports[1].gap_numerator, 40.into());
}

#[test]
fn rejects_malformed_probability_and_loss_inputs() {
    let one = BigInt::from(1);
    let zero = BigInt::ZERO;
    assert_eq!(
        StochasticKernel::new(vec![], 0, BigInt::ZERO).err(),
        Some(SimulationError::NonpositiveDenominator)
    );
    for row in [vec![1], vec![0, 0], vec![-1, 2]] {
        assert_eq!(
            StochasticKernel::new(
                vec![row.into_iter().map(BigInt::from).collect()],
                2,
                1.into()
            )
            .err(),
            Some(SimulationError::InvalidRow { row: 0 })
        );
    }
    let kernel = StochasticKernel::new(vec![vec![1.into()]], 1, 1.into()).unwrap();
    assert_eq!(
        kernel.simulate(&[]),
        Err(SimulationError::SourceLengthMismatch)
    );
    assert_eq!(
        kernel.simulate(&[(-1).into()]),
        Err(SimulationError::NegativeSourceMass { index: 0 })
    );
    let source = std::slice::from_ref(&one);
    assert_eq!(
        kernel.risk_transfer(
            &[RiskCase {
                source,
                target: &[(-1).into()],
                loss: source
            }],
            &one,
            &zero
        ),
        Err(SimulationError::NegativeTargetMass {
            parameter: 0,
            index: 0
        })
    );
    assert_eq!(
        kernel.risk_transfer(
            &[RiskCase {
                source,
                target: &[2.into()],
                loss: source
            }],
            &one,
            &zero
        ),
        Err(SimulationError::InvalidLoss {
            parameter: 0,
            error: LossError::UnequalMass
        })
    );
    assert_eq!(
        kernel.risk_transfer(
            &[RiskCase {
                source,
                target: source,
                loss: &[2.into()]
            }],
            &one,
            &zero
        ),
        Err(SimulationError::InvalidLoss {
            parameter: 0,
            error: LossError::LossOutOfRange { index: 0 }
        })
    );
    assert_eq!(
        kernel.risk_transfer(&[], &zero, &zero),
        Err(SimulationError::NonpositiveLossScale)
    );
    assert_eq!(
        kernel.risk_transfer(&[], &one, &(-1).into()),
        Err(SimulationError::NegativeTolerance)
    );
}

#[test]
fn handles_zero_inputs_and_large_numerators() {
    let empty = StochasticKernel::new(vec![], 2, 3.into()).unwrap();
    assert_eq!(empty.simulate(&[]).unwrap(), [BigInt::ZERO, BigInt::ZERO]);
    let large = BigInt::from(1) << 180_usize;
    let kernel = StochasticKernel::new(vec![vec![large.clone()]], 1, large.clone()).unwrap();
    assert_eq!(
        kernel.simulate(std::slice::from_ref(&large)).unwrap(),
        [&large * &large]
    );
}
