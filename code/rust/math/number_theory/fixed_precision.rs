//! Rounded binary working arithmetic for numerical evidence. Values are
//! signed integers in a common unit of 2^(-bits).

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub struct BinaryPrecision {
    bits: usize,
    unit: BigInt,
}

impl BinaryPrecision {
    pub fn new(bits: usize) -> Self {
        Self {
            bits,
            unit: BigInt::one() << bits,
        }
    }

    pub fn from_integer(&self, value: i64) -> BigInt {
        BigInt::from(value) << self.bits
    }

    pub fn from_ratio(&self, value: &BigRational) -> BigInt {
        (value.numer() << self.bits).div_floor(value.denom())
    }

    pub fn to_ratio(&self, value: &BigInt) -> BigRational {
        BigRational::new(value.clone(), self.unit.clone())
    }

    pub fn mul(&self, a: &BigInt, b: &BigInt) -> BigInt {
        (a * b) >> self.bits
    }

    pub fn div(&self, a: &BigInt, b: &BigInt) -> BigInt {
        (a << self.bits).div_floor(b)
    }

    pub fn sqrt(&self, value: &BigInt) -> BigInt {
        (value << self.bits).sqrt()
    }

    /// Solve a rounded square system by pivoted elimination.
    pub fn solve_linear(
        &self,
        mut matrix: Vec<Vec<BigInt>>,
        mut rhs: Vec<BigInt>,
    ) -> Option<Vec<BigInt>> {
        let n = rhs.len();
        if matrix.len() != n || matrix.iter().any(|row| row.len() != n) {
            return None;
        }
        for col in 0..n {
            let pivot = (col..n).max_by_key(|&row| matrix[row][col].abs())?;
            if matrix[pivot][col].is_zero() {
                return None;
            }
            matrix.swap(col, pivot);
            rhs.swap(col, pivot);
            let (leading, trailing) = matrix.split_at_mut(col + 1);
            let (leading_rhs, trailing_rhs) = rhs.split_at_mut(col + 1);
            let pivot_row = &leading[col];
            for (row, value) in trailing.iter_mut().zip(trailing_rhs) {
                let factor = self.div(&row[col], &pivot_row[col]);
                for (x, y) in row[(col + 1)..].iter_mut().zip(&pivot_row[(col + 1)..]) {
                    *x -= self.mul(&factor, y);
                }
                *value -= self.mul(&factor, &leading_rhs[col]);
            }
        }
        for i in (0..n).rev() {
            let update: BigInt = matrix[i][(i + 1)..]
                .iter()
                .zip(&rhs[(i + 1)..])
                .map(|(a, b)| self.mul(a, b))
                .sum();
            rhs[i] = self.div(&(&rhs[i] - update), &matrix[i][i]);
        }
        Some(rhs)
    }

    fn round_integer(&self, value: &BigInt) -> BigInt {
        ((value << 1usize) + &self.unit) >> (self.bits + 1)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelationSearch {
    Candidate(Vec<BigInt>),
    CoefficientLimit,
    IterationLimit,
    PrecisionExhausted,
}

// PSLQ, with the fixed-point scaling and coefficient stopping rule used by
// mpmath 1.3.0. See fixed_precision.LICENSE for attribution and terms.
// Every candidate is checked against the original rounded inputs.
pub fn pslq(
    precision: &BinaryPrecision,
    values: &[BigInt],
    tolerance: &BigInt,
    max_coefficient: u64,
    max_iterations: usize,
) -> RelationSearch {
    let n = values.len();
    if n < 2 || !tolerance.is_positive() || values.iter().any(Zero::is_zero) {
        return RelationSearch::PrecisionExhausted;
    }
    let mut suffix = vec![BigInt::zero(); n];
    let mut norm_squared = BigInt::zero();
    for (i, value) in values.iter().enumerate().rev() {
        norm_squared += precision.mul(value, value);
        suffix[i] = precision.sqrt(&norm_squared);
    }
    if suffix.iter().any(Zero::is_zero) {
        return RelationSearch::PrecisionExhausted;
    }
    let norm = suffix[0].clone();
    let mut y: Vec<_> = values
        .iter()
        .map(|value| precision.div(value, &norm))
        .collect();
    for length in &mut suffix {
        *length = precision.div(length, &norm);
    }
    if suffix.iter().any(Zero::is_zero) {
        return RelationSearch::PrecisionExhausted;
    }
    let mut h = vec![vec![BigInt::zero(); n - 1]; n];
    let mut inverse = vec![vec![BigInt::zero(); n]; n];
    for i in 0..n {
        inverse[i][i] = BigInt::one();
        if i < n - 1 {
            h[i][i] = precision.div(&suffix[i + 1], &suffix[i]);
        }
        for j in 0..i {
            h[i][j] =
                (-(&y[i] * &y[j]) << precision.bits).div_floor(&(&suffix[j] * &suffix[j + 1]));
        }
    }
    for i in 1..n {
        for j in (0..i).rev() {
            if !reduce(precision, &mut h, &mut inverse, &mut y, i, j) {
                return RelationSearch::PrecisionExhausted;
            }
        }
    }
    let gamma = precision.sqrt(&(&precision.unit * 4 / 3));
    let mut weights = Vec::with_capacity(n - 1);
    let mut weight = gamma.clone();
    for _ in 0..n - 1 {
        weights.push(weight.clone());
        weight = precision.mul(&weight, &gamma);
    }
    let coefficient_cap = BigInt::from(max_coefficient);
    for _ in 0..max_iterations {
        let mut pivot = 0;
        for k in 1..n - 1 {
            if &weights[k] * h[k][k].abs() > &weights[pivot] * h[pivot][pivot].abs() {
                pivot = k;
            }
        }
        y.swap(pivot, pivot + 1);
        h.swap(pivot, pivot + 1);
        for row in &mut inverse {
            row.swap(pivot, pivot + 1);
        }
        if pivot < n - 2 {
            let left = &h[pivot][pivot];
            let right = &h[pivot][pivot + 1];
            let length = (&(left * left) + &(right * right)).sqrt();
            if length.is_zero() {
                return RelationSearch::PrecisionExhausted;
            }
            let c = precision.div(left, &length);
            let s = precision.div(right, &length);
            for row in &mut h[pivot..] {
                let a = &row[pivot];
                let b = &row[pivot + 1];
                let new_a = (&c * a + &s * b) >> precision.bits;
                let new_b = (&c * b - &s * a) >> precision.bits;
                row[pivot] = new_a;
                row[pivot + 1] = new_b;
            }
        }
        for i in (pivot + 1)..n {
            for j in (0..i.min(pivot + 2)).rev() {
                if !reduce(precision, &mut h, &mut inverse, &mut y, i, j) {
                    break;
                }
            }
        }
        for (i, coordinate) in y.iter().enumerate() {
            if coordinate.abs() >= *tolerance {
                continue;
            }
            let candidate: Vec<_> = inverse.iter().map(|row| row[i].clone()).collect();
            if candidate.iter().all(|value| value.abs() < coefficient_cap)
                && candidate.iter().any(|value| !value.is_zero())
            {
                let residual: BigInt = values.iter().zip(&candidate).map(|(x, c)| x * c).sum();
                if residual.abs() < *tolerance {
                    return RelationSearch::Candidate(candidate);
                }
            }
        }
        let largest = h
            .iter()
            .flatten()
            .map(BigInt::abs)
            .max()
            .unwrap_or_else(BigInt::zero);
        if largest.is_zero() {
            return RelationSearch::PrecisionExhausted;
        }
        if &largest * &coefficient_cap * 100 <= precision.unit {
            return RelationSearch::CoefficientLimit;
        }
    }
    RelationSearch::IterationLimit
}

fn reduce(
    precision: &BinaryPrecision,
    h: &mut [Vec<BigInt>],
    inverse: &mut [Vec<BigInt>],
    y: &mut [BigInt],
    i: usize,
    j: usize,
) -> bool {
    if h[j][j].is_zero() {
        return false;
    }
    let multiple = precision.round_integer(&precision.div(&h[i][j], &h[j][j]));
    if !multiple.is_zero() {
        let increment = &multiple * &y[i];
        y[j] += increment;
        let (before, rest) = h.split_at_mut(i);
        for (entry, prior) in rest[0][..=j].iter_mut().zip(&before[j]) {
            *entry -= &multiple * prior;
        }
        for row in inverse {
            let increment = &multiple * &row[i];
            row[j] += increment;
        }
    }
    true
}
