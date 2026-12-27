use inquiry_boundary::bounded_loss::{
    DeficiencyError, SimulationError, StochasticKernel, WeightedEvent,
};
use inquiry_boundary::BigInt;

#[test]
fn binary_erasure_requires_uniform_error_at_least_one_half() {
    let source = [1.into()];
    let targets = [[1, 0].map(BigInt::from), [0, 1].map(BigInt::from)];
    let weight = 1.into();
    let events = [
        WeightedEvent {
            source: &source,
            target: &targets[0],
            weight: &weight,
            event: &[true, false],
        },
        WeightedEvent {
            source: &source,
            target: &targets[1],
            weight: &weight,
            event: &[false, true],
        },
    ];
    let mut checked = 0;
    for denominator in 1..=32 {
        for left in 0..=denominator {
            let right = denominator - left;
            let kernel =
                StochasticKernel::new(vec![vec![left.into(), right.into()]], 2, denominator.into())
                    .unwrap();
            let worst_error = left.max(right);
            assert!(2 * worst_error >= denominator);
            assert_eq!(
                kernel.verify_deficiency(&events, &worst_error.into()),
                if left == right {
                    Ok(())
                } else {
                    Err(DeficiencyError::BoundsDoNotMatch)
                }
            );
            if left == right {
                assert!(matches!(
                    kernel.verify_deficiency(&events, &(worst_error - 1).into()),
                    Err(DeficiencyError::InvalidSimulation(
                        SimulationError::ExcessVariation { .. }
                    ))
                ));
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 560);
}

#[test]
fn exact_identity_and_noisy_garbling_have_zero_error_certificates() {
    let weight = 1.into();
    let source = [[4, 0].map(BigInt::from), [0, 4].map(BigInt::from)];
    for (rows, denominator, targets) in [
        ([[1, 0], [0, 1]], 1, [[4, 0], [0, 4]]),
        ([[3, 1], [1, 3]], 4, [[3, 1], [1, 3]]),
    ] {
        let kernel = StochasticKernel::new(
            rows.map(|row| row.map(BigInt::from).to_vec()).to_vec(),
            2,
            denominator.into(),
        )
        .unwrap();
        let targets = targets.map(|row| row.map(BigInt::from));
        let witness = [
            WeightedEvent {
                source: &source[0],
                target: &targets[0],
                weight: &weight,
                event: &[false, false],
            },
            WeightedEvent {
                source: &source[1],
                target: &targets[1],
                weight: &weight,
                event: &[false, false],
            },
        ];
        assert_eq!(kernel.verify_deficiency(&witness, &BigInt::ZERO), Ok(()));
        assert_eq!(
            kernel.verify_deficiency(&witness, &1.into()),
            Err(DeficiencyError::BoundsDoNotMatch)
        );
    }
}

#[test]
fn rejects_invalid_or_insufficient_witnesses() {
    let source = [1.into()];
    let target = [1.into(), 0.into()];
    let kernel = StochasticKernel::new(vec![vec![1.into(), 1.into()]], 2, 2.into()).unwrap();
    for (weight, event, error) in [
        (
            -1,
            &[true, false][..],
            DeficiencyError::NegativeWeight { parameter: 0 },
        ),
        (0, &[true, false], DeficiencyError::ZeroWeight),
        (
            1,
            &[true],
            DeficiencyError::EventLengthMismatch { parameter: 0 },
        ),
        (1, &[true, false], DeficiencyError::BoundsDoNotMatch),
    ] {
        let bad = WeightedEvent {
            source: &source,
            target: &target,
            weight: &weight.into(),
            event,
        };
        assert_eq!(kernel.verify_deficiency(&[bad], &1.into()), Err(error));
    }
}
