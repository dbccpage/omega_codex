// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `math/algebraic_field.py` (modified per Apache-2.0 License section 4(b)).
//! An algebraic number field K = Q(alpha) represented by a multiplication table
//! over a rational basis, with exact element sign via isolating-interval
//! refinement of the primitive generator.

use num_rational::BigRational;
use num_traits::Zero;

use crate::exact::interval::Interval;
use crate::exact::real_algebraic_number::RealAlgebraicNumber;

/// Sparse multiplication rule: basis_i * basis_j contributes `coeff` to basis_k.
#[derive(Clone, Debug)]
pub struct MultTerm {
    pub i: usize,
    pub j: usize,
    pub k: usize,
    pub coeff: BigRational,
}

pub struct AlgebraicField {
    pub deg: usize,
    pub sparse_mult: Vec<MultTerm>,
    /// The primitive generator. `sign` refines its isolating interval in place,
    /// so methods that narrow it take `&mut self` (idiomatic; keeps the field
    /// `Send + Sync`, unlike interior mutability).
    pub gen: RealAlgebraicNumber,
    /// `basis_representations[i]` = coefficients of basis element i as a
    /// polynomial in `gen` (low-degree first), used to evaluate to intervals.
    pub basis_representations: Vec<Vec<BigRational>>,
}

impl AlgebraicField {
    /// Multiply two field elements given in basis coordinates.
    pub fn mul(&self, a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
        let mut out = vec![BigRational::zero(); self.deg];
        for t in &self.sparse_mult {
            let ai = &a[t.i];
            if ai.is_zero() {
                continue;
            }
            let bj = &b[t.j];
            if bj.is_zero() {
                continue;
            }
            out[t.k] += ai * bj * &t.coeff;
        }
        out
    }

    /// Evaluate a field element to an isolating interval in terms of `gen`.
    pub fn eval_element_interval(&self, comps: &[BigRational]) -> Interval {
        let poly_len = self.gen.min_poly.len();
        let g_lo = self.gen.lo.clone();
        let g_hi = self.gen.hi.clone();

        // g_coeffs[j] = sum_i comps[i] * basis_representations[i][j]
        let mut g_coeffs = vec![BigRational::zero(); poly_len];
        for (i, ci) in comps.iter().enumerate().take(self.deg) {
            if ci.is_zero() {
                continue;
            }
            for (j, rep) in self.basis_representations[i].iter().enumerate() {
                if !rep.is_zero() {
                    g_coeffs[j] += ci * rep;
                }
            }
        }

        // Powers of the generator interval: gen^0, gen^1, ...
        let g_int = Interval::new(g_lo, g_hi);
        let one = BigRational::from_integer(1.into());
        let mut g_powers = vec![Interval::new(one.clone(), one)];
        for _ in 0..g_coeffs.len().saturating_sub(1) {
            let last = g_powers.last().unwrap().clone();
            g_powers.push(last.mul(&g_int));
        }

        let mut acc = Interval::new(BigRational::zero(), BigRational::zero());
        for (j, c) in g_coeffs.iter().enumerate() {
            if !c.is_zero() {
                acc = acc.add(&g_powers[j].mul(&Interval::new(c.clone(), c.clone())));
            }
        }
        acc
    }

    /// Exact sign of a field element: 1 positive, -1 negative, 0 zero.
    pub fn sign(&mut self, comps: &[BigRational]) -> i32 {
        if comps.iter().take(self.deg).all(|x| x.is_zero()) {
            return 0;
        }
        loop {
            let val = self.eval_element_interval(comps);
            if val.lo > BigRational::zero() {
                return 1;
            }
            if val.hi < BigRational::zero() {
                return -1;
            }
            self.gen.refine();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    // Build Q(sqrt2): degree 2, basis {1, sqrt2}.
    // Mult table: 1*1=1; 1*s=s; s*1=s; s*s=2*1.
    fn qsqrt2() -> AlgebraicField {
        let sparse_mult = vec![
            MultTerm {
                i: 0,
                j: 0,
                k: 0,
                coeff: q(1, 1),
            },
            MultTerm {
                i: 0,
                j: 1,
                k: 1,
                coeff: q(1, 1),
            },
            MultTerm {
                i: 1,
                j: 0,
                k: 1,
                coeff: q(1, 1),
            },
            MultTerm {
                i: 1,
                j: 1,
                k: 0,
                coeff: q(2, 1),
            },
        ];
        // gen = sqrt2 in (1, 2); basis 0 = gen^0 = 1 -> [1, 0]; basis 1 = gen^1 -> [0, 1].
        let gen =
            RealAlgebraicNumber::new(vec![q(-2, 1), q(0, 1), q(1, 1)], q(1, 1), q(2, 1)).unwrap();
        AlgebraicField {
            deg: 2,
            sparse_mult,
            gen,
            basis_representations: vec![vec![q(1, 1), q(0, 1)], vec![q(0, 1), q(1, 1)]],
        }
    }

    #[test]
    fn mul_sqrt2_squared_is_two() {
        let f = qsqrt2();
        // s * s = 2  -> represented as [2, 0]
        let prod = f.mul(&[q(0, 1), q(1, 1)], &[q(0, 1), q(1, 1)]);
        assert_eq!(prod, vec![q(2, 1), q(0, 1)]);
    }

    #[test]
    fn sign_detects_sqrt2_offsets() {
        let mut f = qsqrt2();
        // sqrt2 - 3/2 ~= 1.4142 - 1.5 = -0.0857... -> negative
        assert_eq!(f.sign(&[q(-3, 2), q(1, 1)]), -1);
        // sqrt2 - 1 ~= 0.4142 -> positive
        assert_eq!(f.sign(&[q(-1, 1), q(1, 1)]), 1);
        // zero element
        assert_eq!(f.sign(&[q(0, 1), q(0, 1)]), 0);
    }
}
