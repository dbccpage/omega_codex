use inquiry_boundary::bounded_loss::{
    CompositionError, PrimalError, SimulationChain, StochasticKernel,
};
use inquiry_boundary::BigInt;

fn binary_kernel(a: i32, b: i32, denominator: i32) -> StochasticKernel {
    StochasticKernel::new(
        vec![
            vec![a.into(), (denominator - a).into()],
            vec![b.into(), (denominator - b).into()],
        ],
        2,
        denominator.into(),
    )
    .unwrap()
}

#[test]
fn exact_binary_composition_matches_independent_arithmetic() {
    let mut checked = 0;
    for a in 0..=2 {
        for b in 0..=2 {
            let first = binary_kernel(a, b, 2);
            for c in 0..=3 {
                for d in 0..=3 {
                    let second = binary_kernel(c, d, 3);
                    for p in 0..=3 {
                        for q in 0..=3 {
                            for r in 0..=3 {
                                let source = [p, 3 - p].map(BigInt::from);
                                let intermediate = [q, 3 - q].map(BigInt::from);
                                let target = [r, 3 - r].map(BigInt::from);
                                let first_left = a * p + b * (3 - p);
                                let second_left = c * q + d * (3 - q);
                                let composite_left = c * first_left + d * (6 - first_left);
                                let first_delta = first_left - 2 * q;
                                let second_delta = second_left - 3 * r;
                                assert!((first_delta * (c - d)).abs() <= 3 * first_delta.abs());
                                let cases = [SimulationChain {
                                    source: &source,
                                    intermediate: &intermediate,
                                    target: &target,
                                }];
                                let composed = first
                                    .compose_certified(
                                        &second,
                                        &cases,
                                        &first_delta.abs().into(),
                                        &second_delta.abs().into(),
                                    )
                                    .unwrap();
                                assert_eq!(composed.kernel.denominator(), &6.into());
                                let actual = composed.kernel.simulate(&source).unwrap();
                                assert_eq!(
                                    actual,
                                    [composite_left, 18 - composite_left].map(BigInt::from)
                                );
                                assert_eq!(
                                    actual,
                                    second.simulate(&first.simulate(&source).unwrap()).unwrap()
                                );
                                let tolerance = 3 * first_delta.abs() + 2 * second_delta.abs();
                                assert_eq!(composed.tolerance, tolerance.into());
                                assert!((composite_left - 6 * r).abs() <= tolerance);
                                checked += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 9_216);
}

#[test]
fn both_legs_can_attain_the_budget_and_later_bad_rows_are_rejected() {
    let first = binary_kernel(2, 0, 2);
    let second = binary_kernel(3, 0, 3);
    let source = [5, 0].map(BigInt::from);
    let intermediate = [3, 2].map(BigInt::from);
    let target = [0, 5].map(BigInt::from);
    let cases = [
        SimulationChain {
            source: &source,
            intermediate: &source,
            target: &source,
        },
        SimulationChain {
            source: &source,
            intermediate: &intermediate,
            target: &target,
        },
    ];
    let result = first
        .compose_certified(&second, &cases, &4.into(), &9.into())
        .unwrap();
    assert_eq!(result.tolerance, 30.into());
    assert_eq!(
        result.kernel.simulate(&source).unwrap(),
        [30, 0].map(BigInt::from)
    );
    assert_eq!(
        first
            .compose_certified(&second, &cases, &3.into(), &9.into())
            .err(),
        Some(CompositionError::FirstLeg(PrimalError::ExcessSlack {
            parameter: 1
        }))
    );
    assert_eq!(
        first
            .compose_certified(&second, &cases, &4.into(), &8.into())
            .err(),
        Some(CompositionError::SecondLeg(PrimalError::ExcessSlack {
            parameter: 1
        }))
    );
    let wrong = StochasticKernel::new(vec![vec![1.into()]], 1, 1.into()).unwrap();
    assert_eq!(
        first.compose(&wrong).err(),
        Some(CompositionError::IncompatibleAlphabets)
    );
}

#[test]
fn rectangular_composition_preserves_alphabet_order() {
    let first = StochasticKernel::new(vec![vec![1.into(), 2.into()]], 2, 3.into()).unwrap();
    let second = StochasticKernel::new(
        vec![
            vec![1.into(), 0.into(), 1.into()],
            vec![0.into(), 2.into(), 0.into()],
        ],
        3,
        2.into(),
    )
    .unwrap();
    let composed = first.compose(&second).unwrap();
    assert_eq!(composed.denominator(), &6.into());
    assert_eq!(
        composed.simulate(&[2.into()]).unwrap(),
        [2, 8, 2].map(BigInt::from)
    );
}
