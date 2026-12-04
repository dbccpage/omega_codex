// SPDX-License-Identifier: Apache-2.0
//! Product ceiling equality rays for Erlwein's aligned and conditioned triples.
//! Local states carry exponents of zeta_12 and their unnormalized squared lengths.
//! Product overlaps factor, including for a measurement conditioned on a qubit outcome.
use engine_number_theory::cyclotomic::Cyc12;
use engine_number_theory::rational::{ri, rq, Rational};
use num_traits::Zero;
use serde::Serialize;

type Ray = Vec<Option<i32>>;
type Basis = Vec<Ray>;

fn factors(dim: usize) -> Vec<Basis> {
    let standard = (0..dim)
        .map(|col| (0..dim).map(|row| (row == col).then_some(0)).collect())
        .collect();
    let mut bases = vec![standard];
    for slope in 0..dim as i32 {
        let basis = (0..dim as i32)
            .map(|col| {
                (0..dim as i32)
                    .map(|r| {
                        Some(if dim == 2 {
                            r * (3 * slope + 6 * col)
                        } else {
                            4 * (slope * r * r + col * r)
                        })
                    })
                    .collect()
            })
            .collect();
        bases.push(basis);
    }
    bases
}

fn probability(left: &Ray, right: &Ray) -> Result<Rational, &'static str> {
    let mut sum = Cyc12::zero();
    for (a, b) in left.iter().zip(right) {
        if let (Some(a), Some(b)) = (a, b) {
            sum = sum.add(&Cyc12::zeta12(b - a));
        }
    }
    let norm = left.iter().flatten().count() * right.iter().flatten().count();
    sum.mul(&sum.conj())
        .as_rational()
        .map(|p| p / ri(norm as i64))
        .ok_or("irrational product overlap")
}

type Table = Vec<Vec<Rational>>;

fn complete_local_gram(dim: usize) -> Result<Table, &'static str> {
    let bases = factors(dim);
    let rays: Vec<_> = bases.iter().flatten().collect();
    let mut table = Vec::new();
    for (i, u) in rays.iter().enumerate() {
        let mut row = Vec::new();
        for (j, v) in rays.iter().enumerate() {
            let p = probability(u, v)?;
            let expected = if i / dim == j / dim {
                ri(i64::from(i == j))
            } else {
                rq(1, dim as i64)
            };
            if p != expected {
                return Err("local factor Gram mismatch");
            }
            row.push(p);
        }
        table.push(row);
    }
    Ok(table)
}

#[derive(Debug, Serialize)]
pub struct ProductCeilings {
    pub ceiling: &'static str,
    pub aligned_rays_checked: usize,
    pub conditioned_rays_checked: usize,
}

pub fn replay() -> Result<ProductCeilings, &'static str> {
    let qubit = complete_local_gram(2)?;
    let qutrit = complete_local_gram(3)?;
    let overlap = |(i, j): (usize, usize), (k, l): (usize, usize)| &qubit[i][k] * &qutrit[j][l];
    let target = rq(1, 6);
    let ceiling = rq(4, 5);
    let mut counts = [0; 2];
    for (condition, count) in counts.iter_mut().enumerate() {
        let mut columns = Vec::new();
        for setting in 0..3 {
            for a in 0..2 {
                let factor = setting + usize::from(condition == 1 && setting == 2 && a == 1);
                for b in 0..3 {
                    columns.push((2 * setting + a, 3 * factor + b));
                }
            }
        }
        for (i, &u) in columns.iter().enumerate() {
            for (j, &v) in columns.iter().enumerate() {
                let expected = if i / 6 == j / 6 {
                    ri(i64::from(i == j))
                } else {
                    target.clone()
                };
                if overlap(u, v) != expected {
                    return Err("product Gram mismatch");
                }
            }
        }
        let factors = if condition == 0 {
            vec![(0, 3)]
        } else {
            vec![(4, 3), (5, 2)]
        };
        for (a, q) in factors {
            for b in 0..3 {
                let mut residual = Rational::zero();
                for &u in &columns {
                    let delta = overlap(u, (a, 3 * q + b)) - &target;
                    residual += &delta * &delta;
                }
                if ri(1) - rq(6, 5) * residual != ceiling {
                    return Err("product ceiling mismatch");
                }
                *count += 1;
            }
        }
    }
    Ok(ProductCeilings {
        ceiling: "4/5",
        aligned_rays_checked: counts[0],
        conditioned_rays_checked: counts[1],
    })
}
