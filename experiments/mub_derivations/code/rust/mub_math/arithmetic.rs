// SPDX-License-Identifier: Apache-2.0
//! Exact coefficient arithmetic for the standalone MUB verifiers.
pub mod rational {
    pub type Rational = num_rational::BigRational;
    pub fn ri(n: i64) -> Rational {
        Rational::from_integer(n.into())
    }
    pub fn rq(n: i64, d: i64) -> Rational {
        Rational::new(n.into(), d.into())
    }
}

pub mod cyclotomic {
    use super::rational::{ri, rq, Rational as Q};
    use num_traits::{One, Zero};

    /// Power-basis coordinates in Q[x]/Phi_m, for (m, degree) = (12,4), (24,8), (120,32).
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct Field<const D: usize> {
        pub a: [Q; D],
    }
    pub type Cyc12 = Field<4>;
    pub type Cyc24 = Field<8>;

    impl<const D: usize> Field<D> {
        fn order() -> i32 {
            match D {
                4 => 12,
                8 => 24,
                32 => 120,
                _ => unreachable!("unsupported cyclotomic degree"),
            }
        }
        fn modulus() -> &'static [(usize, i64)] {
            // Non-leading terms of Phi_12, Phi_12(x^2) and Phi_30(x^4).
            match D {
                4 => &[(0, 1), (2, -1)],
                8 => &[(0, 1), (4, -1)],
                32 => &[(0, 1), (4, 1), (12, -1), (16, -1), (20, -1), (28, 1)],
                _ => unreachable!("unsupported cyclotomic degree"),
            }
        }
        fn reduce(mut coeffs: Vec<Q>) -> Self {
            while coeffs.len() > D {
                let high = coeffs.pop().unwrap();
                if high.is_zero() {
                    continue;
                }
                let start = coeffs.len() - D;
                for &(i, c) in Self::modulus() {
                    if c == 1 {
                        coeffs[start + i] -= &high;
                    } else {
                        coeffs[start + i] += &high;
                    }
                }
            }
            coeffs.resize(D, Q::zero());
            Self {
                a: coeffs.try_into().unwrap(),
            }
        }
        pub fn zero() -> Self {
            Self {
                a: std::array::from_fn(|_| Q::zero()),
            }
        }
        pub fn rat(value: Q) -> Self {
            let mut z = Self::zero();
            z.a[0] = value;
            z
        }
        pub fn one() -> Self {
            Self::rat(Q::one())
        }
        pub fn from_int(n: i64) -> Self {
            Self::rat(ri(n))
        }
        pub fn zeta(power: i32) -> Self {
            let degree = power.rem_euclid(Self::order()) as usize;
            let mut coefficients = vec![Q::zero(); degree + 1];
            coefficients[degree] = Q::one();
            Self::reduce(coefficients)
        }
        pub fn is_zero(&self) -> bool {
            self.a.iter().all(Zero::is_zero)
        }
        pub fn as_rational(&self) -> Option<Q> {
            self.a[1..]
                .iter()
                .all(Zero::is_zero)
                .then(|| self.a[0].clone())
        }
        pub fn add(&self, rhs: &Self) -> Self {
            Self {
                a: std::array::from_fn(|i| &self.a[i] + &rhs.a[i]),
            }
        }
        pub fn sub(&self, rhs: &Self) -> Self {
            Self {
                a: std::array::from_fn(|i| &self.a[i] - &rhs.a[i]),
            }
        }
        pub fn neg(&self) -> Self {
            Self {
                a: std::array::from_fn(|i| -&self.a[i]),
            }
        }
        pub fn mul_rat(&self, r: &Q) -> Self {
            Self {
                a: std::array::from_fn(|i| &self.a[i] * r),
            }
        }
        pub fn scale_rat(&self, r: &Q) -> Self {
            self.mul_rat(r)
        }
        pub fn mul(&self, rhs: &Self) -> Self {
            let mut terms = vec![Q::zero(); 2 * D - 1];
            for (i, x) in self.a.iter().enumerate().filter(|(_, x)| !x.is_zero()) {
                for (j, y) in rhs.a.iter().enumerate().filter(|(_, y)| !y.is_zero()) {
                    terms[i + j] += x * y;
                }
            }
            Self::reduce(terms)
        }
        pub fn conj(&self) -> Self {
            let n = Self::order() as usize;
            let mut terms = vec![Q::zero(); n];
            for (i, x) in self.a.iter().enumerate() {
                terms[(n - i) % n] = x.clone();
            }
            Self::reduce(terms)
        }
        pub fn inv(&self) -> Self {
            // Solve the multiplication-by-self system with right-hand side 1.
            let mut a = vec![vec![Q::zero(); D + 1]; D];
            a[0][D] = Q::one();
            for j in 0..D {
                let mut col = vec![Q::zero(); j];
                col.extend(self.a.iter().cloned());
                for (row, value) in a.iter_mut().zip(Self::reduce(col).a) {
                    row[j] = value;
                }
            }
            for j in 0..D {
                let pivot = (j..D)
                    .find(|&i| !a[i][j].is_zero())
                    .expect("inverse of zero");
                a.swap(j, pivot);
                let div = a[j][j].clone();
                for v in &mut a[j][j..] {
                    *v /= &div;
                }
                let row = a[j].clone();
                for (i, other) in a.iter_mut().enumerate() {
                    let weight = other[j].clone();
                    if i != j && !weight.is_zero() {
                        for k in j..=D {
                            other[k] -= &weight * &row[k];
                        }
                    }
                }
            }
            Self {
                a: std::array::from_fn(|i| a[i][D].clone()),
            }
        }
        pub fn i() -> Self {
            Self::zeta(Self::order() / 4)
        }
        pub fn zeta3() -> Self {
            Self::zeta(Self::order() / 3)
        }
    }
    impl Cyc12 {
        pub fn zeta12(power: i32) -> Self {
            Self::zeta(power)
        }
    }
    impl Cyc24 {
        pub fn zeta24(power: i32) -> Self {
            Self::zeta(power)
        }
        pub fn zeta3_pow(power: i32) -> Self {
            Self::zeta(8 * power.rem_euclid(3))
        }
        pub fn sqrt2() -> Self {
            Self::zeta(3).add(&Self::zeta(-3))
        }
        pub fn sqrt3() -> Self {
            Self::zeta(2).add(&Self::zeta(-2))
        }
        pub fn inv_sqrt2() -> Self {
            Self::sqrt2().mul_rat(&rq(1, 2))
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct GaussianRat {
        pub re: Q,
        pub im: Q,
    }
    impl GaussianRat {
        pub fn from_ints(a: i64, b: i64) -> Self {
            Self {
                re: ri(a),
                im: ri(b),
            }
        }
        pub fn zero() -> Self {
            Self::from_ints(0, 0)
        }
        pub fn one() -> Self {
            Self::from_ints(1, 0)
        }
        pub fn add(&self, b: &Self) -> Self {
            Self {
                re: &self.re + &b.re,
                im: &self.im + &b.im,
            }
        }
        pub fn sub(&self, b: &Self) -> Self {
            Self {
                re: &self.re - &b.re,
                im: &self.im - &b.im,
            }
        }
        pub fn neg(&self) -> Self {
            Self {
                re: -&self.re,
                im: -&self.im,
            }
        }
        pub fn conj(&self) -> Self {
            Self {
                re: self.re.clone(),
                im: -&self.im,
            }
        }
        pub fn mul(&self, b: &Self) -> Self {
            Self {
                re: &self.re * &b.re - &self.im * &b.im,
                im: &self.im * &b.re + &self.re * &b.im,
            }
        }
        pub fn scale_rat(&self, r: &Q) -> Self {
            Self {
                re: &self.re * r,
                im: &self.im * r,
            }
        }
        pub fn norm_sq(&self) -> Q {
            &self.re * &self.re + &self.im * &self.im
        }
        pub fn is_zero(&self) -> bool {
            self.re.is_zero() && self.im.is_zero()
        }
        pub fn inv(&self) -> Self {
            self.conj().scale_rat(&self.norm_sq().recip())
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct EisensteinRat {
        pub a: Q,
        pub b: Q,
    }
    impl EisensteinRat {
        pub fn from_ints(a: i64, b: i64) -> Self {
            Self { a: ri(a), b: ri(b) }
        }
        pub fn zero() -> Self {
            Self::from_ints(0, 0)
        }
        pub fn one() -> Self {
            Self::from_ints(1, 0)
        }
        pub fn zeta3() -> Self {
            Self::from_ints(0, 1)
        }
        pub fn zeta3_sq() -> Self {
            Self::from_ints(-1, -1)
        }
        pub fn add(&self, v: &Self) -> Self {
            Self {
                a: &self.a + &v.a,
                b: &self.b + &v.b,
            }
        }
        pub fn sub(&self, v: &Self) -> Self {
            Self {
                a: &self.a - &v.a,
                b: &self.b - &v.b,
            }
        }
        pub fn neg(&self) -> Self {
            Self {
                a: -&self.a,
                b: -&self.b,
            }
        }
        pub fn conj(&self) -> Self {
            Self {
                a: &self.a - &self.b,
                b: -&self.b,
            }
        }
        pub fn mul(&self, v: &Self) -> Self {
            let cross = &self.b * &v.b;
            Self {
                a: &self.a * &v.a - &cross,
                b: &self.a * &v.b + &self.b * &v.a - cross,
            }
        }
        pub fn norm_sq(&self) -> Q {
            &self.a * &self.a + &self.b * &self.b - &self.a * &self.b
        }
        pub fn is_zero(&self) -> bool {
            self.a.is_zero() && self.b.is_zero()
        }
        pub fn scale_rat(&self, r: &Q) -> Self {
            Self {
                a: &self.a * r,
                b: &self.b * r,
            }
        }
        pub fn inv(&self) -> Self {
            self.conj().scale_rat(&self.norm_sq().recip())
        }
    }
}

pub mod cyclotomic120 {
    use super::cyclotomic::Field;
    pub type Cyc120 = Field<32>;
    pub fn sqrt5_120() -> Cyc120 {
        // 1+2(zeta_5+zeta_5^-1) = sqrt(5) in the distinguished embedding.
        let sum = Cyc120::zeta(24).add(&Cyc120::zeta(-24));
        Cyc120::one().add(&sum).add(&sum)
    }
}

pub mod quadratic {
    use super::rational::{ri, Rational as Q};
    use num_traits::Zero;
    use std::cmp::Ordering;
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Quadratic<const D: i64> {
        pub a: Q,
        pub b: Q,
    }
    impl<const D: i64> Quadratic<D> {
        pub fn new(a: Q, b: Q) -> Self {
            Self { a, b }
        }
        pub fn from_rational(a: Q) -> Self {
            Self::new(a, Q::zero())
        }
        pub fn one() -> Self {
            Self::from_rational(ri(1))
        }
        pub fn add(&self, y: &Self) -> Self {
            Self::new(&self.a + &y.a, &self.b + &y.b)
        }
        pub fn sub(&self, y: &Self) -> Self {
            Self::new(&self.a - &y.a, &self.b - &y.b)
        }
        pub fn mul(&self, y: &Self) -> Self {
            Self::new(
                &self.a * &y.a + ri(D) * &self.b * &y.b,
                &self.a * &y.b + &self.b * &y.a,
            )
        }
        pub fn scale(&self, r: &Q) -> Self {
            Self::new(&self.a * r, &self.b * r)
        }
        pub fn sign(&self) -> Ordering {
            let a = self.a.cmp(&Q::zero());
            let b = self.b.cmp(&Q::zero());
            if a == b || b == Ordering::Equal {
                return a;
            }
            if a == Ordering::Equal {
                return b;
            }
            let comparison = (&self.a * &self.a).cmp(&(ri(D) * &self.b * &self.b));
            if a == Ordering::Less {
                comparison.reverse()
            } else {
                comparison
            }
        }
        pub fn is_positive(&self) -> bool {
            self.sign() == Ordering::Greater
        }
    }
}

pub mod enumeration {
    pub fn next_permutation(xs: &mut [usize]) -> bool {
        let Some(i) = (1..xs.len()).rev().find(|&i| xs[i - 1] < xs[i]) else {
            return false;
        };
        let j = (i..xs.len()).rev().find(|&j| xs[i - 1] < xs[j]).unwrap();
        xs.swap(i - 1, j);
        xs[i..].reverse();
        true
    }
    pub fn weak_compositions(
        total: usize,
        parts: usize,
        limit: usize,
    ) -> Result<Vec<Vec<usize>>, &'static str> {
        fn visit(
            left: usize,
            n: usize,
            prefix: &mut Vec<usize>,
            out: &mut Vec<Vec<usize>>,
            cap: usize,
        ) -> Result<(), &'static str> {
            if n == 0 {
                if left == 0 {
                    if out.len() == cap {
                        return Err("composition limit exceeded");
                    }
                    out.push(prefix.clone());
                }
            } else {
                for v in if n == 1 { left..=left } else { 0..=left } {
                    prefix.push(v);
                    visit(left - v, n - 1, prefix, out, cap)?;
                    prefix.pop();
                }
            }
            Ok(())
        }
        let mut out = Vec::new();
        visit(total, parts, &mut Vec::new(), &mut out, limit)?;
        Ok(out)
    }
}

#[cfg(test)]
pub mod mub_configurations {
    use std::fmt;
    #[derive(Debug, PartialEq, Eq)]
    pub enum MubConfigError {
        InvalidDimension,
    }
    impl fmt::Display for MubConfigError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "expected prime dimension")
        }
    }
    #[derive(Debug, PartialEq, Eq)]
    pub struct MubOperatorConfiguration {
        p: usize,
        lines: Vec<Vec<(usize, usize)>>,
    }
    impl MubOperatorConfiguration {
        pub fn canonical_prime(p: usize) -> Result<Self, MubConfigError> {
            if p < 2 || (2..).take_while(|&q| q <= p / q).any(|q| p % q == 0) {
                return Err(MubConfigError::InvalidDimension);
            }
            // The p finite slopes and the vertical line in F_p² partition nonzero Pauli labels.
            let mut lines: Vec<_> = (0..p)
                .map(|s| {
                    (1..p)
                        .map(|x| (x, ((s as u128 * x as u128) % p as u128) as usize))
                        .collect()
                })
                .collect();
            lines.push((1..p).map(|y| (0, y)).collect());
            Ok(Self { p, lines })
        }
        pub fn dim(&self) -> usize {
            self.p
        }
        pub fn num_bases(&self) -> usize {
            self.lines.len()
        }
        pub fn bundles(&self) -> &[Vec<(usize, usize)>] {
            &self.lines
        }
        pub fn is_complete(&self) -> bool {
            let distinct: std::collections::BTreeSet<_> =
                self.lines.iter().flatten().copied().collect();
            distinct.len() == self.p * self.p - 1 && !distinct.contains(&(0, 0))
        }
    }
}
