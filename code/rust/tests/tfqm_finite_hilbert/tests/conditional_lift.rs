//! Independent finite examples from the pinned TFQ-0006 checker.
use num_rational::Ratio;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Gaussian(i32, i32);

impl Gaussian {
    fn add(self, other: Self) -> Self {
        Self(self.0 + other.0, self.1 + other.1)
    }

    fn times(self, other: Self) -> Self {
        Self(
            self.0 * other.0 - self.1 * other.1,
            self.1 * other.0 + self.0 * other.1,
        )
    }

    fn norm_squared(self) -> i32 {
        self.0 * self.0 + self.1 * self.1
    }
}

type Matrix = [[Gaussian; 2]; 2];
const ZERO: Gaussian = Gaussian(0, 0);
const ONE: Gaussian = Gaussian(1, 0);
const I: Gaussian = Gaussian(0, 1);
const IDENTITY: Matrix = [[ONE, ZERO], [ZERO, ONE]];

fn scale(scalar: Gaussian, m: Matrix) -> Matrix {
    m.map(|row| row.map(|z| scalar.times(z)))
}

fn product(a: Matrix, b: Matrix) -> Matrix {
    std::array::from_fn(|r| {
        std::array::from_fn(|c| a[r][0].times(b[0][c]).add(a[r][1].times(b[1][c])))
    })
}

#[test]
fn gaussian_products_pauli_matrices_and_oriented_cycles() {
    let mut checks = 0;
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -1..=1 {
                for d in -1..=1 {
                    let (z, w) = (Gaussian(a, b), Gaussian(c, d));
                    assert_eq!(
                        z.times(w).norm_squared(),
                        z.norm_squared() * w.norm_squared()
                    );
                    checks += 1;
                }
            }
        }
    }
    let x = [[ZERO, ONE], [ONE, ZERO]];
    let y = [[ZERO, Gaussian(0, -1)], [I, ZERO]];
    let z = [[ONE, ZERO], [ZERO, Gaussian(-1, 0)]];
    for (a, b, c) in [(x, y, z), (y, z, x), (z, x, y)] {
        assert_eq!(product(a, a), IDENTITY);
        assert_eq!(product(a, b), scale(I, c));
        checks += 2;
    }
    // The fourth entry is the signed chord subtracted by the source checker.
    for (edges, index, degree, raw, gauge, defect, expected) in [
        (
            [900, -1800, 1350, -1350],
            90,
            4,
            210,
            102,
            6,
            [1800, 382, 102],
        ),
        (
            [950, -1900, 1425, -1425],
            95,
            2,
            220,
            107,
            6,
            [1900, 400, 107],
        ),
        (
            [880, -1760, 1320, -1320],
            88,
            3,
            206,
            100,
            6,
            [1760, 373, 100],
        ),
    ] {
        assert_eq!(edges[..3].iter().sum::<i32>() - edges[3], expected[0]);
        assert_eq!(4 * index + 3 * 6 + degree, expected[1]);
        assert_eq!(raw - gauge - defect, expected[2]);
        checks += 3;
    }
    assert_eq!(checks, 240);
}

#[test]
fn scalar_field_and_phase_examples() {
    let mut checks = 0;
    for p in -10i32..=10 {
        for q in -6i32..=6 {
            assert_ne!((2 * p + 1).pow(2), 2 * q.pow(2));
            checks += 1;
            if q != 0 {
                assert_ne!(Ratio::new(p, q).pow(2), Ratio::from_integer(2));
                checks += 1;
            }
        }
    }
    let h = [[ONE, ONE], [ONE, Gaussian(-1, 0)]];
    assert_eq!(product(h, h), scale(Gaussian(2, 0), IDENTITY));
    assert_ne!(product(h, h), IDENTITY);
    let units: BTreeSet<_> = (-3..=3)
        .flat_map(|a| (-3..=3).map(move |b| Gaussian(a, b)))
        .filter(|z| z.norm_squared() == 1)
        .collect();
    assert_eq!(units.len(), 4);
    assert_eq!(
        units,
        BTreeSet::from([ONE, Gaussian(-1, 0), I, Gaussian(0, -1)])
    );
    checks += 4;
    for (a, b, denominator) in [(3, 4, 5), (5, 12, 13), (8, 15, 17)] {
        assert_eq!(
            Ratio::new(a, denominator).pow(2) + Ratio::new(b, denominator).pow(2),
            Ratio::from_integer(1)
        );
        checks += 1;
    }
    assert_eq!(checks, 532);
}

#[test]
fn interference_norms_stochastic_mixtures_and_seven_imports() {
    let mut checks = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    let (z, w) = (Gaussian(a, b), Gaussian(c, d));
                    let sum = z.add(w).norm_squared();
                    let difference = z.add(Gaussian(-c, -d)).norm_squared();
                    let separate = z.norm_squared() + w.norm_squared();
                    let dot = a * c + b * d;
                    assert_eq!(sum, separate + 2 * dot);
                    assert_eq!(sum == separate, dot == 0);
                    assert_eq!(sum + difference, 2 * separate);
                    checks += 3;
                }
            }
        }
    }
    for k in 1..=15 {
        let s = Ratio::new(k, 3);
        let x = [s, Ratio::from_integer(0)];
        let y = [Ratio::from_integer(0), s];
        let sum = [x[0] + y[0], x[1] + y[1]];
        let diff = [x[0] - y[0], x[1] - y[1]];
        let l1_squared = |v: [Ratio<i32>; 2]| {
            (num_traits::Signed::abs(&v[0]) + num_traits::Signed::abs(&v[1])).pow(2)
        };
        let l2_squared = |v: [Ratio<i32>; 2]| v[0].pow(2) + v[1].pow(2);
        let lhs = l1_squared(sum) + l1_squared(diff);
        let rhs = (l1_squared(x) + l1_squared(y)) * 2;
        assert_eq!(
            l2_squared(sum) + l2_squared(diff),
            (l2_squared(x) + l2_squared(y)) * 2
        );
        assert_eq!((lhs, rhs), (s.pow(2) * 8, s.pow(2) * 4));
        assert_ne!(lhs, rhs);
        checks += 3;
    }
    for (a, b) in [(1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (4, 5)] {
        let p = Ratio::new(a, b);
        let q = Ratio::new(b - a, b);
        assert_eq!(p + q, Ratio::from_integer(1));
        assert!(p.pow(2) + q.pow(2) < Ratio::from_integer(1));
        checks += 2;
    }
    for mask in 0u8..128 {
        let unpaid = (0..7).filter(|index| mask & (1 << index) == 0).count();
        assert_eq!(unpaid == 0, mask == 0b111_1111);
        checks += 1;
    }
    assert_eq!(checks, 430);
}
