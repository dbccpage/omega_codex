// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Witness data adapted from wall/attainment.rs in the June comparison crate.
// Omega replay uses the shared cyclotomic fields and the native canonical triple.

use engine_functional::MubFeasibilityWallFunctional;
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::cyclotomic120::{sqrt5_120, Cyc120};
use engine_number_theory::rational::{ri, rq};
use serde::Serialize;

use super::d6_exact_curvature_cochain::{
    canonical_triple_exact, inner, is_mutually_unbiased_triple_exact, ExactVec,
};
use super::d6_exact_sos::real_sign_cyc24;
use super::mub6_field::sqrt6;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WallAttainment {
    pub overlaps_checked: usize,
    pub democratic_counts: [[usize; 3]; 3],
}

/// Sharp wall score supplied by the June pinned-triple certificate.
pub fn pinned_wall_score() -> Cyc24 {
    Cyc24::rat(rq(22, 25)).add(&sqrt6().mul_rat(&rq(3, 100)))
}

fn lift(value: &Cyc24) -> Cyc120 {
    value
        .a
        .iter()
        .enumerate()
        .fold(Cyc120::zero(), |sum, (i, c)| {
            sum.add(&Cyc120::zeta(5 * i as i32).mul_rat(c))
        })
}

fn phase_sum(terms: &[(i64, i32)]) -> Cyc24 {
    terms
        .iter()
        .fold(Cyc24::zero(), |sum, &(coefficient, power)| {
            sum.add(&Cyc24::zeta24(power).mul_rat(&ri(coefficient)))
        })
}

fn eigenvectors() -> [ExactVec; 3] {
    [
        [
            phase_sum(&[(1, 0), (-1, 4), (-1, 6)]),
            phase_sum(&[(1, 0), (-1, 4), (-1, 6)]),
            phase_sum(&[(1, 2), (1, 4)]),
            phase_sum(&[(-1, 4)]),
            phase_sum(&[(-1, 4)]),
            Cyc24::one(),
        ],
        [
            phase_sum(&[(1, 4), (-1, 6)]),
            phase_sum(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
            phase_sum(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
            phase_sum(&[(-1, 0), (1, 4)]),
            Cyc24::one(),
            Cyc24::one(),
        ],
        [
            phase_sum(&[(1, 2), (1, 4)]),
            phase_sum(&[(-1, 0), (-1, 2), (1, 6)]),
            phase_sum(&[(1, 2), (1, 4)]),
            Cyc24::one(),
            phase_sum(&[(-1, 0), (1, 4)]),
            Cyc24::one(),
        ],
    ]
}

fn coefficient_gram(norms: &[Cyc24; 3]) -> [[Cyc120; 3]; 3] {
    let s2 = Cyc24::sqrt2();
    let s3 = Cyc24::sqrt3();
    let s6 = sqrt6();
    let s5 = sqrt5_120();
    let inv = norms.each_ref().map(|norm| lift(&norm.inv()));
    let mean = lift(&Cyc24::rat(rq(13, 40)).sub(&s6.mul_rat(&rq(1, 20))));
    let offset = lift(&s6.mul_rat(&rq(1, 20)).sub(&Cyc24::rat(rq(3, 40)))).mul(&s5);
    let n_c = lift(&Cyc24::rat(rq(7, 20)).add(&s6.mul_rat(&rq(1, 10))));
    let common = lift(&s2.mul_rat(&ri(3)).add(&s3).mul_rat(&rq(1, 40))).mul(&s5);
    let difference = lift(&s2.sub(&s3.mul_rat(&ri(3))).mul_rat(&rq(1, 40)));
    let scale = lift(&s6.mul_rat(&rq(1, 18)));
    let g01 = Cyc120::zeta(40).mul(&common.add(&difference)).mul(&scale);
    let g02 = Cyc120::zeta(20)
        .mul(&lift(&Cyc24::one().add(&s6).mul_rat(&rq(1, 20))))
        .mul(&inv[0]);
    let g12 = Cyc120::zeta(-20).mul(&common.sub(&difference)).mul(&scale);
    [
        [mean.sub(&offset).mul(&inv[0]), g01.clone(), g02.clone()],
        [g01.conj(), n_c.mul(&inv[1]), g12.clone()],
        [g02.conj(), g12.conj(), mean.add(&offset).mul(&inv[2])],
    ]
}

/// Verify an attaining pure ray through its normalized rank-one coefficient Gram.
/// The certificate uses the standard real embeddings of the square roots.
pub fn replay_pinned_wall_attainment() -> Result<WallAttainment, &'static str> {
    let triple = canonical_triple_exact();
    if !is_mutually_unbiased_triple_exact(&triple) {
        return Err("canonical columns do not form three mutually unbiased bases");
    }
    let eig = eigenvectors();
    let norms = [
        Cyc24::from_int(9).add(&Cyc24::sqrt3().mul_rat(&ri(3))),
        Cyc24::from_int(9).sub(&Cyc24::sqrt3().mul_rat(&ri(3))),
        Cyc24::from_int(9).add(&Cyc24::sqrt3().mul_rat(&ri(3))),
    ];
    for (k, vector) in eig.iter().enumerate() {
        for (l, other) in eig.iter().enumerate() {
            let overlap = inner(vector, other);
            if (k == l && overlap != norms[k]) || (k != l && !overlap.is_zero()) {
                return Err("witness coordinate frame has the wrong Gram matrix");
            }
        }
    }
    let lambda = coefficient_gram(&norms);
    let positive_numerator = Cyc24::one().add(&sqrt6());
    let positive_numerator = positive_numerator
        .mul(&positive_numerator)
        .mul_rat(&rq(1, 20));
    if real_sign_cyc24(&norms[1]) != 1
        || real_sign_cyc24(&positive_numerator) != 1
        || lambda[1][1].mul(&lift(&norms[1])) != lift(&positive_numerator)
    {
        return Err("witness coefficient Gram has no positive pivot");
    }
    for (k, row) in lambda.iter().enumerate() {
        for (l, entry) in row.iter().enumerate() {
            if *entry != lambda[l][k].conj()
                || entry.mul(&lambda[1][1]) != lambda[k][1].mul(&lambda[1][l])
            {
                return Err("witness coefficient Gram is not Hermitian rank one");
            }
        }
    }
    let norm = (0..3).fold(Cyc120::zero(), |sum, k| {
        sum.add(&lambda[k][k].mul(&lift(&norms[k])))
    });
    if norm != lift(&Cyc24::one()) {
        return Err("witness is not normalized");
    }

    let s6 = sqrt6();
    let median = Cyc24::from_int(21).add(&s6);
    let offset = Cyc24::sqrt2()
        .mul_rat(&ri(6))
        .sub(&Cyc24::sqrt3().mul_rat(&ri(3)));
    let profile = [
        median.add(&offset).mul_rat(&rq(1, 120)),
        median.sub(&offset).mul_rat(&rq(1, 120)),
        Cyc24::from_int(9).sub(&s6).mul_rat(&rq(1, 60)),
    ];
    let lifted_profile = profile.each_ref().map(lift);
    let mut counts = [[0; 3]; 3];
    let mut residuals = Vec::with_capacity(triple.len());
    for (j, column) in triple.iter().enumerate() {
        let coordinates = eig.each_ref().map(|vector| lift(&inner(column, vector)));
        let mut probability = Cyc120::zero();
        for (k, row) in lambda.iter().enumerate() {
            for (l, entry) in row.iter().enumerate() {
                probability =
                    probability.add(&entry.mul(&coordinates[k].conj()).mul(&coordinates[l]));
            }
        }
        let slot = lifted_profile
            .iter()
            .position(|value| *value == probability)
            .ok_or("witness overlap differs from the published profile")?;
        counts[j / 6][slot] += 1;
        residuals.push(profile[slot].sub(&Cyc24::rat(rq(1, 6))));
    }
    if counts != [[2, 2, 2]; 3]
        || MubFeasibilityWallFunctional::exact_d6_wall(&residuals)? != pinned_wall_score()
    {
        return Err("attainment wall score or profile counts differ");
    }
    Ok(WallAttainment {
        overlaps_checked: residuals.len(),
        democratic_counts: counts,
    })
}
