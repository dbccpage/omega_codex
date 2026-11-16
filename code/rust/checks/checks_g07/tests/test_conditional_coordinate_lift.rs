use num_bigint::BigInt;
use num_rational::BigRational as Q;

type Pair = (Q, Q);

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

fn multiply(x: &Pair, y: &Pair) -> Pair {
    (&x.0 * &y.0 - &x.1 * &y.1, &x.0 * &y.1 + &x.1 * &y.0)
}

fn squared_mass(x: &Pair) -> Q {
    &x.0 * &x.0 + &x.1 * &x.1
}

fn pair_total(left: &[Pair], right: &[Pair]) -> Pair {
    left.iter()
        .zip(right)
        .fold((q(0, 1), q(0, 1)), |sum, (a, b)| {
            let term = multiply(&(a.0.clone(), -a.1.clone()), b);
            (sum.0 + term.0, sum.1 + term.1)
        })
}

fn lift(weights: &[i64], roots: &[Q], turns: &[Pair]) -> Option<Vec<Pair>> {
    let total: i64 = weights.iter().sum();
    if total <= 0
        || weights.iter().any(|&mass| mass < 0)
        || weights.len() != roots.len()
        || roots.len() != turns.len()
    {
        return None;
    }
    weights
        .iter()
        .zip(roots)
        .zip(turns)
        .map(|((&w, r), u)| {
            if r * r != q(w, total) || squared_mass(u) != q(1, 1) {
                return None;
            }
            Some(multiply(&(r.clone(), q(0, 1)), u))
        })
        .collect()
}

#[test]
fn jointly_attained_weights_have_the_same_two_exact_presentations() {
    let charges = [(13_i64, -4_i64), (13, 3)];
    let weights: Vec<_> = charges
        .iter()
        .map(|&(a, b)| {
            (-20..=20)
                .map(|v| (a - v).abs() + (b + v).abs())
                .min()
                .unwrap()
        })
        .collect();
    assert_eq!(weights, [9, 16]);
    let joint = (-20..=20)
        .flat_map(|x| (-20..=20).map(move |y| (x, y)))
        .map(|(x, y)| {
            charges
                .iter()
                .zip([x, y])
                .map(|(&(a, b), v)| (a - v).abs() + (b + v).abs())
                .sum::<i64>()
        })
        .min();
    assert_eq!(joint, Some(25));
    let turns = [
        (q(1, 1), q(0, 1)),
        (q(0, 1), q(1, 1)),
        (q(-1, 1), q(0, 1)),
        (q(0, 1), q(-1, 1)),
        (q(3, 5), q(4, 5)),
        (q(4, 5), q(-3, 5)),
    ];
    let mut compared = 0;
    for left in &turns {
        for right in &turns {
            let coordinates = lift(
                &weights,
                &[q(3, 5), q(4, 5)],
                &[left.clone(), right.clone()],
            )
            .expect("supplied square roots and unit phases");
            for (i, &weight) in weights.iter().enumerate() {
                let refined = (0..(weight * 25)).fold(q(0, 1), |sum, _| sum + q(1, 625));
                assert_eq!(squared_mass(&coordinates[i]), refined);
                let raw_root = q(if i == 0 { 3 } else { 4 }, 1);
                let raw = multiply(&(raw_root, q(0, 1)), [left, right][i]);
                assert_eq!(squared_mass(&raw) / q(25, 1), refined);
            }
            assert_eq!(coordinates.iter().map(squared_mass).sum::<Q>(), q(1, 1));
            let comparison = [right.clone(), left.clone()];
            let swapped_coordinates = [coordinates[1].clone(), coordinates[0].clone()];
            let swapped_comparison = [comparison[1].clone(), comparison[0].clone()];
            assert_eq!(
                pair_total(&coordinates, &comparison),
                pair_total(&swapped_coordinates, &swapped_comparison)
            );
            compared += 1;
        }
    }
    assert_eq!(compared, 36);
}

#[test]
fn missing_roots_and_mixing_are_separate_obstructions() {
    let one = (q(1, 1), q(0, 1));
    assert!(lift(&[0], &[q(0, 1)], &[one.clone()]).is_none());
    assert!(lift(&[1, 2], &[q(1, 3), q(2, 3)], &[one.clone(), one.clone()]).is_none());

    let minus_one = (q(-1, 1), q(0, 1));
    let before = [one.clone(), one.clone()];
    let rival = [one, minus_one];
    let reports = |x: &[Pair; 2]| x.each_ref().map(squared_mass);
    let mixing = |x: &[Pair; 2]| {
        [
            (&x[0].0 + &x[1].0, &x[0].1 + &x[1].1),
            (&x[0].0 - &x[1].0, &x[0].1 - &x[1].1),
        ]
    };
    assert_eq!(reports(&before), reports(&rival));
    assert_eq!(reports(&mixing(&before)), [q(4, 1), q(0, 1)]);
    assert_eq!(reports(&mixing(&rival)), [q(0, 1), q(4, 1)]);
}
