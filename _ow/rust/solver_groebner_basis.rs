//! Groebner Basis Solver (Multivariate with Grevlex)
//! Resolves multidimensional polynomial ideals algebraically, using exact arbitrary-precision arithmetic.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::fmt;

/// Represents a monomial in n variables: x0^e0 * x1^e1 * ... * xk^ek
/// Stored as a vector of exponents: [e0, e1, ..., ek]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Monomial {
    pub(crate) exponents: Vec<u32>,
}

impl Monomial {
    pub(crate) fn new(exponents: Vec<u32>) -> Self {
        Self { exponents }
    }

    pub(crate) fn total_degree(&self) -> u32 {
        self.exponents.iter().sum()
    }

    pub(crate) fn multiply(&self, other: &Self) -> Self {
        let max_len = std::cmp::max(self.exponents.len(), other.exponents.len());
        let mut result = Vec::with_capacity(max_len);
        for i in 0..max_len {
            let a = self.exponents.get(i).copied().unwrap_or(0);
            let b = other.exponents.get(i).copied().unwrap_or(0);
            result.push(a + b);
        }
        Self::new(result)
    }

    pub(crate) fn divide(&self, other: &Self) -> Option<Self> {
        let max_len = std::cmp::max(self.exponents.len(), other.exponents.len());
        let mut result = Vec::with_capacity(max_len);
        for i in 0..max_len {
            let a = self.exponents.get(i).copied().unwrap_or(0);
            let b = other.exponents.get(i).copied().unwrap_or(0);
            if a < b {
                return None;
            }
            result.push(a - b);
        }
        Some(Self::new(result))
    }

    pub(crate) fn arity(&self) -> usize {
        self.exponents.len()
    }

    pub(crate) fn extend_to(&self, n: usize) -> Self {
        let mut exponents = self.exponents.clone();
        while exponents.len() < n {
            exponents.push(0);
        }
        Self::new(exponents)
    }
}

impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        let deg_self = self.total_degree();
        let deg_other = other.total_degree();
        if deg_self != deg_other {
            return deg_self.cmp(&deg_other);
        }

        let max_len = std::cmp::max(self.exponents.len(), other.exponents.len());
        for i in (0..max_len).rev() {
            let a = self.exponents.get(i).copied().unwrap_or(0);
            let b = other.exponents.get(i).copied().unwrap_or(0);
            match a.cmp(&b) {
                Ordering::Equal => continue,
                ord => return ord.reverse(),
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Monomial {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mut first = true;
        for (i, &exp) in self.exponents.iter().enumerate() {
            if exp == 0 {
                continue;
            }
            if !first {
                write!(f, "*")?;
            }
            write!(f, "x{}", i)?;
            if exp > 1 {
                write!(f, "^{}", exp)?;
            }
            first = false;
        }
        if first {
            write!(f, "1")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Polynomial {
    pub(crate) terms: Vec<(BigRational, Monomial)>,
}

impl Polynomial {
    pub(crate) fn new(mut terms: Vec<(BigRational, Monomial)>) -> Self {
        terms.retain(|(c, _)| !c.is_zero());
        terms.sort_by(|a, b| b.1.cmp(&a.1));
        Self { terms }
    }

    pub(crate) fn leading_term(&self) -> Option<&(BigRational, Monomial)> {
        self.terms.first()
    }

    pub(crate) fn leading_monomial(&self) -> Option<&Monomial> {
        self.leading_term().map(|(_, m)| m)
    }

    pub(crate) fn leading_coeff(&self) -> BigRational {
        self.leading_term()
            .map(|(c, _)| c.clone())
            .unwrap_or_else(BigRational::zero)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty() || self.terms.iter().all(|(c, _)| c.is_zero())
    }

    pub(crate) fn monic(&self) -> Self {
        let lc = self.leading_coeff();
        if lc.is_zero() {
            return Self::new(vec![]);
        }
        Self::new(
            self.terms
                .iter()
                .map(|(c, m)| (c / &lc, m.clone()))
                .collect(),
        )
    }

    pub(crate) fn mul_monomial(&self, coeff: &BigRational, mono: &Monomial) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (c, m) in &self.terms {
            let new_coeff = c * coeff;
            let new_mono = m.multiply(mono);
            terms.push((new_coeff, new_mono));
        }
        Self::new(terms)
    }

    pub(crate) fn reduce(&self, basis: &[Polynomial]) -> Self {
        let mut remainder = Self::new(self.terms.clone());
        let mut i = 0;

        while i < basis.len() {
            if remainder.is_zero() {
                break;
            }

            let lm_p = remainder.leading_monomial().unwrap().clone();
            let lc_p = remainder.leading_coeff();

            let poly = &basis[i];

            if poly.is_zero() {
                i += 1;
                continue;
            }

            let lm_b = poly.leading_monomial().unwrap();

            if let Some(quotient_mono) = lm_p.divide(lm_b) {
                let lc_b = poly.leading_coeff();
                let factor = lc_p / &lc_b;

                let subtractor = poly.mul_monomial(&factor, &quotient_mono);
                remainder = &remainder - &subtractor;
                i = 0;
            } else {
                i += 1;
            }
        }

        remainder
    }
}

impl fmt::Display for Polynomial {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }

        let mut first = true;
        for (coeff, mono) in &self.terms {
            let sign = if coeff.is_negative() {
                "-"
            } else {
                if first {
                    ""
                } else {
                    "+"
                }
            };
            let abs_coeff = coeff.abs();

            if !first {
                write!(f, " {} ", sign)?;
            } else if coeff.is_negative() {
                write!(f, "-")?;
            }

            let is_one = abs_coeff.is_one();
            let mono_empty = mono.exponents.iter().all(|&e| e == 0);

            if !is_one || mono_empty {
                write!(f, "{}", abs_coeff)?;
            }
            if !mono_empty {
                write!(f, "{}", mono)?;
            }

            first = false;
        }
        Ok(())
    }
}

impl std::ops::Add for &Polynomial {
    type Output = Polynomial;

    fn add(self, rhs: Self) -> Polynomial {
        let mut terms = Vec::new();
        let mut i = 0;
        let mut j = 0;

        while i < self.terms.len() || j < rhs.terms.len() {
            match (&self.terms.get(i), &rhs.terms.get(j)) {
                (Some((c1, m1)), Some((c2, m2))) => match m1.cmp(m2) {
                    Ordering::Greater => {
                        terms.push((c1.clone(), m1.clone()));
                        i += 1;
                    }
                    Ordering::Less => {
                        terms.push((c2.clone(), m2.clone()));
                        j += 1;
                    }
                    Ordering::Equal => {
                        let sum = c1 + c2;
                        if !sum.is_zero() {
                            terms.push((sum, m1.clone()));
                        }
                        i += 1;
                        j += 1;
                    }
                },
                (Some((c, m)), None) => {
                    terms.push((c.clone(), m.clone()));
                    i += 1;
                }
                (None, Some((c, m))) => {
                    terms.push((c.clone(), m.clone()));
                    j += 1;
                }
                (None, None) => break,
            }
        }

        Polynomial::new(terms)
    }
}

impl std::ops::Sub for &Polynomial {
    type Output = Polynomial;

    fn sub(self, rhs: Self) -> Polynomial {
        let neg_terms: Vec<(BigRational, Monomial)> =
            rhs.terms.iter().map(|(c, m)| (-c, m.clone())).collect();
        let neg = Polynomial::new(neg_terms);
        self + &neg
    }
}

pub(crate) struct GroebnerBasisSolver;

impl GroebnerBasisSolver {
    pub(crate) fn new() -> Self {
        Self
    }

    fn s_polynomial(&self, f: &Polynomial, g: &Polynomial) -> Polynomial {
        let (lf, lm_f) = match f.leading_term() {
            Some((c, m)) => (c.clone(), m.clone()),
            None => return Polynomial::new(vec![]),
        };
        let (lg, lm_g) = match g.leading_term() {
            Some((c, m)) => (c.clone(), m.clone()),
            None => return Polynomial::new(vec![]),
        };

        let mut lcm_exponents = Vec::new();
        let max_len = std::cmp::max(lm_f.arity(), lm_g.arity());
        for i in 0..max_len {
            let a = lm_f.exponents.get(i).copied().unwrap_or(0);
            let b = lm_g.exponents.get(i).copied().unwrap_or(0);
            lcm_exponents.push(std::cmp::max(a, b));
        }
        let lcm = Monomial::new(lcm_exponents);

        let t1 = lcm.divide(&lm_f).expect("LCM divisible by LM(f)");
        let t2 = lcm.divide(&lm_g).expect("LCM divisible by LM(g)");

        let term1 = f.mul_monomial(&(BigRational::one() / lf), &t1);
        let term2 = g.mul_monomial(&(BigRational::one() / lg), &t2);

        &term1 - &term2
    }

    pub(crate) fn compute_basis(&self, mut basis: Vec<Polynomial>) -> Vec<Polynomial> {
        basis.retain(|p| !p.is_zero());
        let mut basis: Vec<Polynomial> = basis.into_iter().map(|p| p.monic()).collect();

        if basis.is_empty() {
            return vec![Polynomial::new(vec![])];
        }

        let mut i = 0;
        while i < basis.len() {
            let mut new_poly = None;
            for j in 0..i {
                let f = &basis[i];
                let g = &basis[j];

                let sp = self.s_polynomial(f, g);
                let reduced = sp.reduce(&basis);

                if !reduced.is_zero() {
                    new_poly = Some(reduced.monic());
                    break;
                }
            }

            if let Some(p) = new_poly {
                basis.push(p);
                i = 0;
            } else {
                i += 1;
            }
        }

        self.interreduce(basis)
    }

    fn interreduce(&self, mut basis: Vec<Polynomial>) -> Vec<Polynomial> {
        basis.sort_by(|a, b| b.leading_monomial().cmp(&a.leading_monomial()));
        let mut result = Vec::new();
        for i in 0..basis.len() {
            let reduced = basis[i].reduce(
                &basis
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, p)| p.clone())
                    .collect::<Vec<_>>(),
            );
            if !reduced.is_zero() {
                result.push(reduced.monic());
            }
        }
        if result.len() != basis.len() {
            return self.interreduce(result);
        }
        result.sort_by(|a, b| b.leading_monomial().cmp(&a.leading_monomial()));
        result
    }
}

impl Default for GroebnerBasisSolver {
    fn default() -> Self {
        Self::new()
    }
}
