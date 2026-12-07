// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Witness data from public-export/python/mub6_t1_exact_attainment.py.
// Omega checks the real radical expansion in the shared cyclotomic field.

use engine_functional::MubFeasibilityWallFunctional;
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::rq;
use serde::Serialize;

use super::d6_exact_curvature_cochain::{
    abs_sq, canonical_triple_exact, inner, inv_sqrt3, is_mutually_unbiased_triple_exact,
    omega3_pow, qubit_y, tensor, ExactVec,
};
use super::d6_exact_sos::real_sign_cyc24;
use super::mub6_field::sqrt6;

fn radical(coefficients: [i64; 4], denominator: i64) -> Cyc24 {
    [Cyc24::one(), Cyc24::sqrt2(), Cyc24::sqrt3(), sqrt6()]
        .iter()
        .zip(coefficients)
        .fold(Cyc24::zero(), |sum, (basis, coefficient)| {
            sum.add(&basis.mul_rat(&rq(coefficient, denominator)))
        })
}

fn triple() -> Vec<ExactVec> {
    let mut result = canonical_triple_exact();
    result.truncate(12);
    let qutrit_exponents = [
        [[0, 0, 0], [1, 2, 0], [1, 0, 2]],
        [[0, 0, 0], [2, 0, 1], [2, 1, 0]],
    ];
    let normalization = inv_sqrt3();
    for (qubit, table) in qubit_y().iter().zip(qutrit_exponents) {
        for column in 0..3 {
            let qutrit = table.map(|row| omega3_pow(row[column]).mul(&normalization));
            result.push(tensor(qubit, &qutrit));
        }
    }
    result
}

fn witness_components() -> (ExactVec, ExactVec, Cyc24, Cyc24) {
    let w0_coeffs = [
        [0, 1, 0, -2, 3, -2, 0, 1],
        [-3, 1, 0, 1, 0, 1, 0, -2],
        [0, 4, 0, -2, 0, -2, 0, -2],
        [0, 0, 0, 0, -3, 0, 0, 0],
        [3, 0, 0, 0, 0, 0, 0, 0],
        [0; 8],
    ];
    let w1_coeffs = [
        [1, 2, 0, -1, -1, -1, 0, -1],
        [0, -1, 0, 2, 1, 2, 0, -1],
        [-1, -1, 0, -1, 0, -1, 0, 2],
        [1, 2, 0, -1, -1, -1, 0, -1],
        [0, -1, 0, 2, 1, 2, 0, -1],
        [5, 0, 0, 0, 0, 0, 0, 0],
    ];
    let l = radical([3192, -633, -326, 87], 50_600);
    let d = radical([-46, 94, -92, 89], 5_060);
    let q = radical([276, -267, 46, -94], 2_530);
    let delta = radical([24_797, 0, -3_558, 0], 128_018);
    let t = Cyc24::zeta24(2).mul_rat(&rq(1, 4));
    let w0 = w0_coeffs.map(|coeffs| Cyc24 {
        a: coeffs.map(|x| rq(x, 3)),
    });
    let w1 = w1_coeffs.map(|coeffs| Cyc24 {
        a: coeffs.map(|x| rq(x, 5)),
    });
    let coefficient = d.add(&t.mul(&q));
    let a = std::array::from_fn(|k| l.mul(&w0[k]).add(&coefficient.mul(&w1[k])));
    let b = w1.map(|x| t.mul(&x));
    (a, b, l, delta)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct IndirectWallAttainment {
    pub overlaps_checked: usize,
    /// Multiplicities in the published A through F order.
    pub profile: [[usize; 6]; 3],
    pub stationary_coordinates_checked: usize,
}

/// Replay the June witness for the indirect product triple T1.
pub fn replay_indirect_wall_attainment() -> Result<IndirectWallAttainment, &'static str> {
    let columns = triple();
    if !is_mutually_unbiased_triple_exact(&columns) {
        return Err("indirect product columns failed their MUB identities");
    }
    let (a, b, l, delta) = witness_components();
    if real_sign_cyc24(&delta) != 1
        || real_sign_cyc24(&l) != 1
        || inner(&a, &a).add(&delta.mul(&inner(&b, &b))) != l
        || !inner(&a, &b).add(&inner(&b, &a)).is_zero()
    {
        return Err("indirect witness is not a normalized real radical expansion");
    }
    let profile = [
        radical([852, 69, 10, -115], 6072),
        radical([852, -69, 10, 115], 6072),
        radical([666, -99, -10, 22], 3036),
        radical([666, 99, -10, -22], 3036),
        radical([342, 0, -53, 0], 1518),
        radical([417, 0, 53, 0], 3036),
    ];
    let assignments = [[0, 0, 2, 1, 1, 3], [1, 3, 1, 0, 2, 0], [4, 5, 5, 5, 5, 4]];
    let mut counts = [[0; 6]; 3];
    let mut residuals = Vec::new();
    let mut left: ExactVec = std::array::from_fn(|_| Cyc24::zero());
    let mut right = left.clone();
    let mut fourth_sum = Cyc24::zero();

    // Evaluate the two coefficients of |<u, a + sqrt(delta)b>|^2
    // separately. The radical coefficient cancels for every column.
    for (index, column) in columns.iter().enumerate() {
        let (x, y) = (inner(column, &a), inner(column, &b));
        let slot = assignments[index / 6][index % 6];
        let p = &profile[slot];
        if abs_sq(&x).add(&delta.mul(&abs_sq(&y))) != l.mul(p)
            || !x.conj().mul(&y).add(&y.conj().mul(&x)).is_zero()
        {
            return Err("indirect witness probability differs from the published profile");
        }
        counts[index / 6][slot] += 1;
        fourth_sum = fourth_sum.add(&p.mul(p));
        residuals.push(p.sub(&Cyc24::rat(rq(1, 6))));
        for (k, value) in column.iter().enumerate() {
            left[k] = left[k].add(&p.mul(&x).mul(value));
            right[k] = right[k].add(&p.mul(&y).mul(value));
        }
    }
    if MubFeasibilityWallFunctional::exact_d6_wall(&residuals)? != radical([1163, 0, 38, 0], 1265) {
        return Err("indirect witness wall score differs");
    }
    for k in 0..6 {
        if left[k] != fourth_sum.mul(&a[k]) || right[k] != fourth_sum.mul(&b[k]) {
            return Err("indirect witness is not stationary");
        }
    }
    Ok(IndirectWallAttainment {
        overlaps_checked: residuals.len(),
        profile: counts,
        stationary_coordinates_checked: 6,
    })
}

fn verify_complete_factor<const N: usize>(bases: &[[[Cyc24; N]; N]]) -> bool {
    if bases.len() != N + 1 {
        return false;
    }
    let target = Cyc24::rat(rq(1, N as i64));
    for (setting, basis) in bases.iter().enumerate() {
        for (other_setting, other) in bases.iter().enumerate() {
            for (i, u) in basis.iter().enumerate() {
                for (j, v) in other.iter().enumerate() {
                    let overlap = u
                        .iter()
                        .zip(v)
                        .fold(Cyc24::zero(), |sum, (x, y)| sum.add(&x.conj().mul(y)));
                    let valid = if setting == other_setting {
                        overlap == Cyc24::from_int(i64::from(i == j))
                    } else {
                        abs_sq(&overlap) == target
                    };
                    if !valid {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn standard_factor<const N: usize>() -> [[Cyc24; N]; N] {
    std::array::from_fn(|i| std::array::from_fn(|j| Cyc24::from_int(i64::from(i == j))))
}

#[derive(Debug, Serialize)]
pub struct ProductCeilingReplay {
    pub ceiling: &'static str,
    pub aligned_rays_checked: usize,
    pub conditioned_rays_checked: usize,
}

/// Check the terms of the aligned and conditioned product-ceiling law for
/// the June triples, and replay the published T1 product equality rays.
pub fn replay_product_ceilings() -> Result<ProductCeilingReplay, &'static str> {
    use super::d6_exact_curvature_cochain::{curvature_c2, qubit_x, qutrit_q, try_wall_functional};

    let qubit_z = standard_factor();
    let qubit_x = qubit_x();
    let qubit_y = qubit_y();
    let q0 = qutrit_q(0);
    let q1 = qutrit_q(1);
    let q2 = qutrit_q(2);
    if !verify_complete_factor(&[qubit_z.clone(), qubit_x, qubit_y.clone()])
        || !verify_complete_factor(&[standard_factor(), q0, q1.clone(), q2.clone()])
    {
        return Err("local product factors fail their complete MUB identities");
    }
    let aligned = canonical_triple_exact();
    let conditioned = triple();
    if !is_mutually_unbiased_triple_exact(&aligned)
        || !is_mutually_unbiased_triple_exact(&conditioned)
    {
        return Err("product measurement bases fail their MUB identities");
    }
    let ceiling = Cyc24::rat(rq(4, 5));
    for column in &q2 {
        if try_wall_functional(&curvature_c2(&aligned, &tensor(&qubit_z[0], column)))? != ceiling {
            return Err("aligned product witness misses the ceiling");
        }
    }
    for (qubit, opposite_basis) in qubit_y.iter().zip([&q2, &q1]) {
        for column in opposite_basis {
            if try_wall_functional(&curvature_c2(&conditioned, &tensor(qubit, column)))? != ceiling
            {
                return Err("conditioned product witness misses the ceiling");
            }
        }
    }
    Ok(ProductCeilingReplay {
        ceiling: "4/5",
        aligned_rays_checked: 3,
        conditioned_rays_checked: 6,
    })
}
