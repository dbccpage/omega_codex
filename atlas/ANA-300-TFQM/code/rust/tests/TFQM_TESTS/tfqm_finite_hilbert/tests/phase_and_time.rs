//! Finite witnesses for the phase, time and continuum-Hilbert import records.
#[path = "support/gaussian.rs"]
mod gaussian;
use gaussian::Gaussian;
use std::collections::BTreeSet;

const ONE: Gaussian = Gaussian(1, 0);
const ZERO: Gaussian = Gaussian(0, 0);

#[test]
fn signs_gaussian_unit_and_three_cycle() {
    let signs = [1i32, -1];
    assert!(signs.iter().all(|s| s * s == 1));
    let pairs = [[1, 1], [1, -1]];
    assert_ne!(pairs[0], pairs[1]);
    assert!(pairs.into_iter().flatten().all(|v| signs.contains(&v)));
    let i = Gaussian(0, 1);
    assert_eq!(i.norm_squared(), 1);
    assert_eq!(i.times(i), Gaussian(-1, 0));
    assert_ne!(i.times(i), ONE);
    let successor = [1, 2, 0];
    for start in 0..3 {
        let first = successor[start];
        let second = successor[first];
        let orbit = [first, second, successor[second]];
        assert_eq!(orbit[2], start);
        assert_eq!(BTreeSet::from(orbit).len(), 3);
        if start == 0 {
            assert_eq!(orbit, [1, 2, 0]);
        }
    }
}

fn mod7_product(a: Gaussian, b: Gaussian) -> Gaussian {
    let z = a.times(b);
    Gaussian(z.0.rem_euclid(7), z.1.rem_euclid(7))
}

fn padded_product(a: Gaussian, b: Gaussian) -> Gaussian {
    let re = (a.0 * b.0 + 252 - a.1 * b.1).max(0);
    Gaussian(re % 7, (a.0 * b.1 + a.1 * b.0) % 7)
}

#[test]
fn mod_seven_norm_one_elements_and_bounded_subtraction() {
    let residues: Vec<_> = (0..7)
        .flat_map(|a| (0..7).map(move |b| Gaussian(a, b)))
        .collect();
    assert_eq!(residues.len(), 49);
    for &a in &residues {
        for &b in &residues {
            assert_eq!(padded_product(a, b), mod7_product(a, b));
        }
    }
    let group: BTreeSet<_> = residues
        .into_iter()
        .filter(|z| z.norm_squared() % 7 == 1)
        .collect();
    let generator = Gaussian(2, 2);
    let mut point = ONE;
    let powers = std::array::from_fn::<_, 8, _>(|_| {
        let current = point;
        point = mod7_product(point, generator);
        current
    });
    assert_eq!(
        powers,
        [
            ONE,
            generator,
            Gaussian(0, 1),
            Gaussian(5, 2),
            Gaussian(6, 0),
            Gaussian(5, 5),
            Gaussian(0, 6),
            Gaussian(2, 5)
        ]
    );
    assert_eq!(point, ONE);
    assert!(!powers[1..].contains(&ONE));
    assert_eq!(group.len(), 8);
    assert_eq!(BTreeSet::from(powers), group);
    assert!(generator.0 != 0 && generator.1 != 0);
    for &a in &group {
        let inverse = Gaussian(a.0, (-a.1).rem_euclid(7));
        assert_eq!((mod7_product(a, ONE), mod7_product(ONE, a)), (a, a));
        assert_eq!(
            (mod7_product(a, inverse), mod7_product(inverse, a)),
            (ONE, ONE)
        );
        for &b in &group {
            assert!(group.contains(&mod7_product(a, b)));
            for &c in &group {
                assert_eq!(
                    mod7_product(mod7_product(a, b), c),
                    mod7_product(a, mod7_product(b, c))
                );
            }
        }
    }
    let outside = Gaussian(0, 20);
    assert_ne!(
        padded_product(outside, outside),
        mod7_product(outside, outside)
    );
    assert_ne!(powers[..7].iter().copied().collect::<BTreeSet<_>>(), group);
    assert_ne!(
        group
            .union(&BTreeSet::from([ZERO]))
            .copied()
            .collect::<BTreeSet<_>>(),
        group
    );
    let wrong_real = Gaussian(
        generator.norm_squared() % 7,
        (2 * generator.0 * generator.1) % 7,
    );
    assert_ne!(wrong_real, mod7_product(generator, generator));
}

fn interpolate([x, y]: [Gaussian; 2], sign: i32) -> [Gaussian; 2] {
    let a = Gaussian(sign, sign);
    let b = Gaussian(sign, -sign);
    [a.times(x).add(b.times(y)), b.times(x).add(a.times(y))]
}

#[test]
fn toggle_has_no_boolean_half_step_and_two_scaled_gaussian_interpolants() {
    let toggle = [1usize, 0];
    for a in 0..2 {
        for b in 0..2 {
            let f = [a, b];
            assert_ne!([f[f[0]], f[f[1]]], toggle);
        }
    }
    let i = Gaussian(0, 1);
    // Both maps are integer-linear on four coordinates. These columns specify the composite.
    for [x, y] in [[ONE, ZERO], [i, ZERO], [ZERO, ONE], [ZERO, i]] {
        for sign in [-1, 1] {
            assert_eq!(
                interpolate(interpolate([x, y], sign), sign),
                [Gaussian(4, 0).times(y), Gaussian(4, 0).times(x)]
            );
        }
    }
    assert_eq!(
        interpolate([ONE, ZERO], 1),
        [Gaussian(1, 1), Gaussian(1, -1)]
    );
    assert_eq!(
        interpolate([ONE, ZERO], -1),
        [Gaussian(-1, -1), Gaussian(-1, 1)]
    );
}

#[test]
fn dyadic_windows_and_the_geometric_remainder() {
    let pow4 = |n| 4u128.pow(n);
    let partial = |n| (0..n).map(pow4).sum::<u128>();
    for n in 0..=40 {
        let sum = partial(n);
        assert_eq!(3 * sum + 1, pow4(n));
        assert_eq!(pow4(n) - 3 * sum, 1);
        assert_eq!(partial(n + 1) - sum, pow4(n));
        assert_eq!(
            (0..n).map(|k| 2u128.pow(n - 1 - k).pow(2)).sum::<u128>(),
            sum
        );
    }
    let window = [8u128, 4, 2, 1];
    let squares = window.map(|x| x * x);
    assert_eq!(squares, [64, 16, 4, 1]);
    assert_eq!(squares.iter().sum::<u128>(), 85);
    assert_eq!(partial(4), 85);
    assert_eq!(3 * partial(4) + 1, 256);
    for k in 1..4 {
        assert_eq!(window[k - 1], 2 * window[k]);
        assert_eq!(squares[k - 1] - squares[k], 3 * squares[k]);
    }
    assert!(!(0..8).any(|z| z > 0 && z + z == 1));
    for n in 1..=20 {
        let numerator = pow4(n) - 1;
        let denominator = 3 * pow4(n - 1);
        assert_eq!(numerator % 3, 0);
        assert_eq!(
            num_rational::Ratio::new(numerator, denominator),
            (0..n)
                .map(|k| num_rational::Ratio::new(1u128, pow4(k)))
                .sum()
        );
    }
}
