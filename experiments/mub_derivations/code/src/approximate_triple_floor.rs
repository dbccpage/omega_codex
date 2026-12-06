// SPDX-License-Identifier: Apache-2.0
//! Replay the 1/40 approximate-triple collision-floor counterexample.
//! Columns are stored as numerators with their squared normalization factors.
//! This keeps every squared probability in Q(zeta_120).

use omega_mub_math::arithmetic::cyclotomic120::{sqrt5_120, Cyc120 as Z};
use omega_mub_math::arithmetic::rational::{ri, rq, Rational};
use std::array;

struct Ray {
    numerator: [Z; 6],
    norm_squared: i64,
}

type Basis = [Ray; 6];

fn dot(a: &Ray, b: &Ray) -> Z {
    a.numerator
        .iter()
        .zip(&b.numerator)
        .fold(Z::zero(), |sum, (x, y)| sum.add(&x.conj().mul(y)))
}

fn probability(a: &Ray, b: &Ray) -> Z {
    let z = dot(a, b);
    z.conj()
        .mul(&z)
        .mul_rat(&rq(1, a.norm_squared * b.norm_squared))
}

fn gaussian(re: i64, im: i64) -> Z {
    Z::from_int(re).add(&Z::zeta(30).mul_rat(&ri(im)))
}

fn coordinate_basis() -> Basis {
    array::from_fn(|j| Ray {
        numerator: array::from_fn(|i| Z::from_int(i64::from(i == j))),
        norm_squared: 1,
    })
}

fn rotated_basis() -> Basis {
    let mut r = coordinate_basis();
    // Columns 2 and 3 are (14 e2 + e3) and (-e2 + 14 e3), divided by sqrt(197).
    for (col, a, b) in [(2, 14, 1), (3, -1, 14)] {
        r[col].numerator[2] = Z::from_int(a);
        r[col].numerator[3] = Z::from_int(b);
        r[col].norm_squared = 197;
    }
    r
}

fn reference_bases() -> (Basis, Basis) {
    let a = [Z::one(), Z::one(), gaussian(0, -1)];
    let d = [Z::one(), Z::one(), Z::from_int(-1)];
    // H = [A D; D* -A*]/sqrt(6), with circulant blocks A and D.
    let h = array::from_fn(|j| Ray {
        norm_squared: 6,
        numerator: array::from_fn(|i| {
            let forward = (j + 6 - i) % 3;
            let adjoint = (i + 6 - j) % 3;
            match (i < 3, j < 3) {
                (true, true) => a[forward].clone(),
                (true, false) => d[forward].clone(),
                (false, true) => d[adjoint].conj(),
                (false, false) => a[adjoint].conj().neg(),
            }
        }),
    });
    // K = [F F; FP -FP]/sqrt(6), F_ij = omega^(ij), omega = zeta_120^40.
    let phases = [
        gaussian(-1, 2).mul(&sqrt5_120()).mul_rat(&rq(1, 5)),
        Z::zeta(15 + 80),
        Z::zeta(15 + 40),
    ];
    let k = array::from_fn(|j| Ray {
        norm_squared: 6,
        numerator: array::from_fn(|i| {
            let fourier = Z::zeta(40 * ((i * j) % 3) as i32);
            if i < 3 {
                return fourier;
            }
            let lower = fourier.mul(&phases[j % 3]);
            if j < 3 {
                lower
            } else {
                lower.neg()
            }
        }),
    });
    (h, k)
}

fn check_orthonormal(basis: &Basis) {
    for (i, a) in basis.iter().enumerate() {
        for (j, b) in basis.iter().enumerate() {
            let expected = if i == j { a.norm_squared } else { 0 };
            assert_eq!(dot(a, b), Z::from_int(expected), "Gram entry ({i},{j})");
        }
    }
}

// For this fixture every squared discrepancy is rational, including the
// entries where the unsquared discrepancy is irrational.
fn maximum_squared_discrepancy(triple: [&Basis; 3]) -> Rational {
    let unbiased = Z::rat(rq(1, 6));
    let mut maximum = ri(0);
    for (r, left) in triple.iter().enumerate() {
        for right in &triple[r + 1..] {
            for a in left.iter() {
                for b in right.iter() {
                    let delta = probability(a, b).sub(&unbiased);
                    let square = delta
                        .mul(&delta)
                        .as_rational()
                        .expect("rational squared discrepancy");
                    maximum = maximum.max(square);
                }
            }
        }
    }
    maximum
}

fn collision_sum(basis: &Basis, v: &Ray) -> Rational {
    let mut total = Z::zero();
    let mut collision = Z::zero();
    for column in basis {
        let p = probability(column, v);
        total = total.add(&p);
        collision = collision.add(&p.mul(&p));
    }
    assert_eq!(total, Z::one(), "outcome probabilities must sum to one");
    collision
        .as_rational()
        .expect("rational collision sum for this basis and state")
}

fn verify_approximate_triple_floor() {
    let identity = coordinate_basis();
    let r = rotated_basis();
    let (h, k) = reference_bases();
    for basis in [&identity, &r, &h, &k] {
        check_orthonormal(basis);
    }
    assert_eq!(maximum_squared_discrepancy([&identity, &h, &k]), ri(0));

    let triple = [&r, &h, &k];
    let cap = rq(14, 591);
    assert_eq!(maximum_squared_discrepancy(triple), &cap * &cap);
    assert!(cap < rq(1, 40));

    let v = Ray {
        numerator: [(-1, 6), (-5, 2), (5, 4), (-2, -4), (5, 4), (1, -6)]
            .map(|(a, b)| gaussian(a, b)),
        norm_squared: 205,
    };
    assert_eq!(dot(&v, &v), Z::from_int(v.norm_squared));
    let sums = triple.map(|basis| collision_sum(basis, &v));
    assert_eq!(
        sums,
        [
            rq(55964329, 326189645),
            rq(129563, 756450),
            rq(211157, 1260750),
        ]
    );
    let cost = sums.iter().sum::<Rational>() / ri(3);
    let margin = rq(409, 2400) - &cost;
    assert_eq!(cost, rq(37454688212, 220178010375));
    assert_eq!(margin, rq(2154060461, 7045696332000));
    assert!(margin > ri(0));

    let p = probability(&r[1], &v).as_rational().unwrap();
    let gap = rq(1, 6) - &p;
    assert_eq!(p, rq(29, 205));
    assert_eq!(gap, rq(31, 1230));
    assert!(gap > rq(1, 40));

    println!("108 intra-triple entries: maximum absolute discrepancy = {cap}");
    println!(
        "18 ray probabilities: collision sums = {}, {}, {}",
        sums[0], sums[1], sums[2]
    );
    println!("C_T(v) = {cost}; 409/2400 - C_T(v) = {margin}");
    println!("R column 1 against v: probability = {p}; absolute discrepancy = {gap}");
}

fn main() {
    verify_approximate_triple_floor();
}

#[test]
fn replay_rotated_triple() {
    verify_approximate_triple_floor();
}
