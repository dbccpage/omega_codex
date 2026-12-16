// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__grassmann_typed.rs bytes=23079 sha256=6d2c57cb33be15fd9e763b7a9857ed33959f9f633e84914f6925c8e04f541993
//! --- yaml
//! title: grassmann_typed
//! file_name: grassmann_typed.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/grassmann_typed.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Type-State Grassmann Algebra
//! substrate: Rust
//! content_hash: e5bed4f51f1b7b1e215d108c0e44893cb6e80220aade362f383f990f20764216
//! version: 2
//! ---
//!
//! # Type-State Grassmann Algebra
//!
//! This module provides **compile-time enforcement** of Grassmann algebra rules:
//! - `θ² = 0` — nilpotency is enforced by move semantics (single-use)
//! - Grade tracking via const generics
//! - Sign computation at compile time where possible
//!
//! ## Design Philosophy
//!
//! The key insight: Grassmann generators are **affine resources** — they can be
//! used at most once. Rust's ownership system naturally encodes this!
//!
//! ```text
//! θ₀ ∧ θ₁    ✓  Each generator used exactly once
//! θ₀ ∧ θ₀    ✗  Compile error: use of moved value
//! ```
//!
//! ## Usage
//!
//! ```rust,ignore
//! use catkit::grassmann_typed::*;
//!
//! // Create generators (each can only be used once)
//! let theta_0 = Generator::<0>::new(1.0);
//! let theta_1 = Generator::<1>::new(1.0);
//!
//! // Wedge product - consumes both generators
//! let product = theta_0.wedge(theta_1);  // TypedMonomial<2>
//!
//! // This would fail to compile:
//! // let bad = theta_0.wedge(theta_0);  // Error: use of moved value
//! ```

use std::fmt;
use std::ops::Neg;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// 1. GENERATOR: Single affine Grassmann variable
// ============================================================================

/// A single Grassmann generator θ_I with compile-time index tracking.
///
/// **Affine semantics**: This type is NOT Copy or Clone. Once used in a
/// wedge product, it is consumed and cannot be reused. This enforces θ² = 0
/// at compile time.
///
/// # Type Parameters
/// - `I`: The generator index (0, 1, 2, ...)
#[derive(Debug)]
pub struct Generator<const I: usize> {
    /// Coefficient multiplying this generator
    pub coefficient: f64,
}

impl<const I: usize> Generator<I> {
    /// Create a new generator θ_I with coefficient c.
    #[inline]
    pub const fn new(coefficient: f64) -> Self {
        Self { coefficient }
    }

    /// Create a unit generator θ_I.
    #[inline]
    pub const fn unit() -> Self {
        Self { coefficient: 1.0 }
    }

    /// Get the generator index.
    #[inline]
    pub const fn index(&self) -> usize {
        I
    }

    /// Wedge with another generator of different index.
    ///
    /// This consumes BOTH generators, enforcing single-use.
    /// The result is a Monomial<2> with the correct sign from ordering.
    #[inline]
    pub fn wedge<const J: usize>(self, other: Generator<J>) -> Monomial<2>
    where
        Assert<{ I != J }>: IsTrue,
    {
        let (indices, sign) = if I < J {
            ([I, J], 1.0)
        } else {
            ([J, I], -1.0) // Anticommutativity: θ_I ∧ θ_J = -θ_J ∧ θ_I when I > J
        };

        Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: indices,
        }
    }

    /// Scale by a constant.
    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    /// Convert to a grade-1 monomial (useful for uniform handling).
    #[inline]
    pub fn into_monomial(self) -> Monomial<1> {
        Monomial {
            coefficient: self.coefficient,
            generators: [I],
        }
    }
}

impl<const I: usize> fmt::Display for Generator<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if (self.coefficient - 1.0).abs() < 1e-15 {
            write!(f, "θ{}", I)
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-θ{}", I)
        } else {
            write!(f, "{}·θ{}", self.coefficient, I)
        }
    }
}

impl<const I: usize> Neg for Generator<I> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

// ============================================================================
// 2. MONOMIAL: Product of generators with compile-time grade
// ============================================================================

/// A Grassmann monomial of grade N: c × θ_{i₁} ∧ θ_{i₂} ∧ ... ∧ θ_{iₙ}
///
/// **Invariant**: `generators` is sorted ascending with no duplicates.
/// This is enforced at construction time.
///
/// # Type Parameters
/// - `N`: The grade (number of generators)
#[derive(Debug, Clone, Copy)]
pub struct Monomial<const N: usize> {
    /// Coefficient
    pub coefficient: f64,
    /// Sorted generator indices (compile-time fixed size)
    pub generators: [usize; N],
}

impl<const N: usize> Monomial<N> {
    /// Create a scalar (grade-0) monomial.
    #[inline]
    pub const fn scalar(c: f64) -> Monomial<0> {
        Monomial {
            coefficient: c,
            generators: [],
        }
    }

    /// Get the grade of this monomial.
    #[inline]
    pub const fn grade(&self) -> usize {
        N
    }

    /// Get the parity (Z₂ grading).
    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    /// Is this effectively zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Scale by a constant.
    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    /// Wedge product with another monomial.
    ///
    /// Returns `None` if there are shared generators (result is zero).
    /// The const generic M + N requires nightly for full arithmetic,
    /// so we return a dynamic representation here.
    pub fn wedge_dynamic<const M: usize>(&self, other: &Monomial<M>) -> Option<DynamicMonomial> {
        // Check for common generators
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        if other.generators.binary_search(&g).is_ok() {
                            return None; // θ_i ∧ θ_i = 0
                        }
                    }
                    None => break,
                }
            }
        }

        // Merge sorted lists, counting swaps for sign
        let mut merged = Vec::with_capacity(N + M);
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        loop {
            if !(i < N && j < M) {
                break;
            }
            {
                if self.generators[i] < other.generators[j] {
                    merged.push(self.generators[i]);
                    i += 1;
                } else {
                    merged.push(other.generators[j]);
                    swaps += N - i; // Elements from other pass over remaining self elements
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(DynamicMonomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl Monomial<0> {
    /// Create a scalar monomial.
    #[inline]
    pub const fn new_scalar(c: f64) -> Self {
        Self {
            coefficient: c,
            generators: [],
        }
    }
}

impl Monomial<2> {
    /// Wedge with a third generator to get a grade-3 monomial.
    pub fn wedge_gen<const K: usize>(self, other: Generator<K>) -> Option<Monomial<3>> {
        // Check K not in self.generators
        if self.generators.contains(&K) {
            return None;
        }

        let mut gens = [0usize; 3];
        let mut swaps = 0usize;

        // Insert K into sorted position
        let mut idx = 0;
        {
            let mut __iter = (self.generators.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &g)) => {
                        if K < g && idx == i {
                            gens[idx] = K;
                            idx += 1;
                        }
                        gens[idx] = g;
                        if K > g {
                            swaps += 1; // K passes over g
                        }
                        idx += 1;
                    }
                    None => break,
                }
            }
        }
        if idx == 2 {
            gens[2] = K;
        }

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: gens,
        })
    }
}

impl<const N: usize> fmt::Display for Monomial<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if N == 0 {
            return write!(f, "{}", self.coefficient);
        }

        if (self.coefficient - 1.0).abs() < 1e-15 {
            // Unit coefficient, don't print
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-")?;
        } else {
            write!(f, "{}", self.coefficient)?;
        }

        {
            let mut __iter = (self.generators.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &g)) => {
                        if i > 0
                            || self.coefficient.abs() > 1.0 + 1e-15
                            || self.coefficient.abs() < 1.0 - 1e-15
                        {
                            write!(f, "·")?;
                        }
                        write!(f, "θ{}", g)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

impl<const N: usize> Neg for Monomial<N> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

// ============================================================================
// 3. DYNAMIC MONOMIAL: Runtime-sized for wedge results
// ============================================================================

/// A monomial with runtime-determined grade.
///
/// Used when const generic arithmetic isn't available (stable Rust).
#[derive(Debug, Clone)]
pub struct DynamicMonomial {
    pub coefficient: f64,
    pub generators: Vec<usize>,
}

impl DynamicMonomial {
    /// Grade of this monomial.
    #[inline]
    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    /// Parity.
    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

    /// Is zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Wedge with another dynamic monomial.
    pub fn wedge(&self, other: &Self) -> Option<Self> {
        // Check for common generators
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        if other.generators.binary_search(&g).is_ok() {
                            return None;
                        }
                    }
                    None => break,
                }
            }
        }

        // Merge
        let mut merged = Vec::with_capacity(self.generators.len() + other.generators.len());
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        loop {
            if !(i < self.generators.len() && j < other.generators.len()) {
                break;
            }
            {
                if self.generators[i] < other.generators[j] {
                    merged.push(self.generators[i]);
                    i += 1;
                } else {
                    merged.push(other.generators[j]);
                    swaps += self.generators.len() - i;
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl fmt::Display for DynamicMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            return write!(f, "{}", self.coefficient);
        }

        write!(f, "{}", self.coefficient)?;
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        write!(f, "·θ{}", g)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

// ============================================================================
// 4. COMPILE-TIME CONSTRAINT HELPERS
// ============================================================================

/// Marker trait for compile-time boolean assertions.
pub trait IsTrue {}

/// Type-level assertion that evaluates to true.
pub struct Assert<const COND: bool>;

impl IsTrue for Assert<true> {}

// ============================================================================
// 5. TYPED ALGEBRA: Full Grassmann number with grade tracking
// ============================================================================

/// A typed Grassmann number that tracks maximum grade at compile time.
///
/// # Type Parameters
/// - `MAX_GRADE`: Maximum grade of any term in this number
pub struct TypedNumber<const MAX_GRADE: usize> {
    /// Terms organized by grade
    terms: Vec<DynamicMonomial>,
}

impl<const MAX_GRADE: usize> TypedNumber<MAX_GRADE> {
    /// Create zero.
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    /// Create from a scalar.
    pub fn scalar(c: f64) -> TypedNumber<0> {
        TypedNumber {
            terms: vec![DynamicMonomial {
                coefficient: c,
                generators: Vec::new(),
            }],
        }
    }

    /// Add a term.
    pub fn add_term(&mut self, term: DynamicMonomial) {
        if term.grade() <= MAX_GRADE && !term.is_zero() {
            self.terms.push(term);
        }
    }

    /// Simplify by combining like terms.
    pub fn simplify(&mut self) {
        use std::collections::HashMap;
        let mut combined: HashMap<Vec<usize>, f64> = HashMap::new();

        {
            let mut __iter = (&self.terms).into_iter();
            loop {
                match __iter.next() {
                    Some(term) => {
                        *combined.entry(term.generators.clone()).or_default() += term.coefficient;
                    }
                    None => break,
                }
            }
        }

        self.terms = combined
            .into_iter()
            .filter(|(_, c)| c.abs() > 1e-15)
            .map(|(gens, coeff)| DynamicMonomial {
                coefficient: coeff,
                generators: gens,
            })
            .collect();

        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    /// Berezin integration over n variables.
    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms
            .iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }
}

impl<const MAX_GRADE: usize> fmt::Display for TypedNumber<MAX_GRADE> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        {
            let mut __iter = (self.terms.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, term)) => {
                        if i > 0 && term.coefficient >= 0.0 {
                            write!(f, " + ")?;
                        } else if i > 0 {
                            write!(f, " ")?;
                        }
                        write!(f, "{}", term)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

// ============================================================================
// 6. CONVENIENCE MACROS
// ============================================================================

/// Create a generator with compile-time index.
#[macro_export]
macro_rules! theta {
    ($i:expr) => {
        $crate::ascent::lambdas::l097_linear_typed::Generator::<$i>::unit()
    };
    ($c:expr, $i:expr) => {
        $crate::ascent::lambdas::l097_linear_typed::Generator::<$i>::new($c)
    };
}

// ============================================================================
// 7. CONVERSION FROM ORIGINAL API
// ============================================================================

impl<const N: usize> From<Monomial<N>> for DynamicMonomial {
    fn from(m: Monomial<N>) -> Self {
        Self {
            coefficient: m.coefficient,
            generators: m.generators.to_vec(),
        }
    }
}

impl<const I: usize> From<Generator<I>> for DynamicMonomial {
    fn from(g: Generator<I>) -> Self {
        Self {
            coefficient: g.coefficient,
            generators: vec![I],
        }
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generator_creation() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(theta_0.index(), 0);
        assert_eq!(theta_1.index(), 1);
        assert!((theta_0.coefficient - 1.0).abs() < 1e-15);
        assert!((theta_1.coefficient - 2.0).abs() < 1e-15);
    }

    #[test]
    fn test_generator_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();

        let product = theta_0.wedge(theta_1);
        assert_eq!(product.grade(), 2);
        assert_eq!(product.generators, [0, 1]);
        assert!((product.coefficient - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_anticommutativity() {
        // θ₁ ∧ θ₀ = -θ₀ ∧ θ₁
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let p1 = theta_0.wedge(theta_1);

        let theta_0b = Generator::<0>::unit();
        let theta_1b = Generator::<1>::unit();
        let p2 = theta_1b.wedge(theta_0b);

        // Both should have same generators [0, 1]
        assert_eq!(p1.generators, [0, 1]);
        assert_eq!(p2.generators, [0, 1]);

        // But opposite signs
        assert!((p1.coefficient + p2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_nilpotency_compile_time() {
        // This test verifies that θ² = 0 is enforced by the type system.
        // The following code would NOT compile:
        //
        //   let theta_0 = Generator::<0>::unit();
        //   let bad = theta_0.wedge(theta_0);  // Error: use of moved value
        //
        // We can't write a test that fails to compile, but we document it here.

        // Instead, test that two different generators work:
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let _product = theta_0.wedge(theta_1);
    }

    #[test]
    fn test_monomial_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let theta_2 = Generator::<2>::new(3.0);
        let m3 = m2.wedge_gen(theta_2);

        assert!(m3.is_some());
        let m3 = m3.unwrap();
        assert_eq!(m3.grade(), 3);
        assert_eq!(m3.generators, [0, 1, 2]);
        assert!((m3.coefficient - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_monomial_wedge_zero() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        // Wedging with θ_0 again should be zero
        let theta_0_again = Generator::<0>::unit();
        let result = m2.wedge_gen(theta_0_again);
        assert!(result.is_none());
    }

    #[test]
    fn test_dynamic_monomial() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let dm: DynamicMonomial = m2.into();
        assert_eq!(dm.grade(), 2);
        assert_eq!(dm.generators, vec![0, 1]);
    }

    #[test]
    fn test_parity() {
        let theta_0 = Generator::<0>::unit();
        let m1 = theta_0.into_monomial();

        let theta_0b = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0b.wedge(theta_1);

        assert_eq!(m1.parity(), Parity::Odd);
        assert_eq!(m2.parity(), Parity::Even);
    }

    #[test]
    fn test_display() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(format!("{}", theta_0), "θ0");
        assert_eq!(format!("{}", theta_1), "2·θ1");

        let m2 = Generator::<0>::unit().wedge(Generator::<1>::unit());
        let s = format!("{}", m2);
        assert!(s.contains("θ0") && s.contains("θ1"));
    }

    #[test]
    fn test_typed_number() {
        let mut num = TypedNumber::<2>::zero();

        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        num.add_term(m2.into());
        num.add_term(DynamicMonomial {
            coefficient: 5.0,
            generators: Vec::new(),
        });

        assert!((num.berezin_integrate(2) - 1.0).abs() < 1e-15);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__grassmann_typed.rs
// --- begin source: omega_engine_v0/grassmann_typed.rs bytes=20711 sha256=5e399872132454646cfec8daabced7966fdf672c9ae58f5f0b9dc749be3657ba
//! --- yaml
//! title: grassmann_typed
//! file_name: grassmann_typed.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/grassmann_typed.rs
//! status: Crystallized
//! invariance_level: Tier 5
//! logic_system: Type-State Grassmann Algebra
//! substrate: Rust
//! ---
//!
//! # Type-State Grassmann Algebra
//!
//! This module provides **compile-time enforcement** of Grassmann algebra rules:
//! - `θ² = 0` — nilpotency is enforced by move semantics (single-use)
//! - Grade tracking via const generics
//! - Sign computation at compile time where possible
//!
//! ## Design Philosophy
//!
//! The key insight: Grassmann generators are **affine resources** — they can be
//! used at most once. Rust's ownership system naturally encodes this!
//!
//! ```text
//! θ₀ ∧ θ₁    ✓  Each generator used exactly once
//! θ₀ ∧ θ₀    ✗  Compile error: use of moved value
//! ```
//!
//! ## Usage
//!
//! ```rust,ignore
//! use catkit::grassmann_typed::*;
//!
//! // Create generators (each can only be used once)
//! let theta_0 = Generator::<0>::new(1.0);
//! let theta_1 = Generator::<1>::new(1.0);
//!
//! // Wedge product - consumes both generators
//! let product = theta_0.wedge(theta_1);  // TypedMonomial<2>
//!
//! // This would fail to compile:
//! // let bad = theta_0.wedge(theta_0);  // Error: use of moved value
//! ```

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use super::grassmann::Parity;

// ============================================================================
// 1. GENERATOR: Single affine Grassmann variable
// ============================================================================

/// A single Grassmann generator θ_I with compile-time index tracking.
///
/// **Affine semantics**: This type is NOT Copy or Clone. Once used in a
/// wedge product, it is consumed and cannot be reused. This enforces θ² = 0
/// at compile time.
///
/// # Type Parameters
/// - `I`: The generator index (0, 1, 2, ...)
#[derive(Debug)]
pub struct Generator<const I: usize> {
    /// Coefficient multiplying this generator
    pub coefficient: f64,
}

impl<const I: usize> Generator<I> {
    /// Create a new generator θ_I with coefficient c.
    #[inline]
    pub const fn new(coefficient: f64) -> Self {
        Self { coefficient }
    }

    /// Create a unit generator θ_I.
    #[inline]
    pub const fn unit() -> Self {
        Self { coefficient: 1.0 }
    }

    /// Get the generator index.
    #[inline]
    pub const fn index(&self) -> usize {
        I
    }

    /// Wedge with another generator of different index.
    ///
    /// This consumes BOTH generators, enforcing single-use.
    /// The result is a Monomial<2> with the correct sign from ordering.
    #[inline]
    pub fn wedge<const J: usize>(self, other: Generator<J>) -> Monomial<2>
    where
        Assert<{ I != J }>: IsTrue,
    {
        let (indices, sign) = if I < J {
            ([I, J], 1.0)
        } else {
            ([J, I], -1.0)  // Anticommutativity: θ_I ∧ θ_J = -θ_J ∧ θ_I when I > J
        };

        Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: indices,
        }
    }

    /// Scale by a constant.
    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    /// Convert to a grade-1 monomial (useful for uniform handling).
    #[inline]
    pub fn into_monomial(self) -> Monomial<1> {
        Monomial {
            coefficient: self.coefficient,
            generators: [I],
        }
    }
}

impl<const I: usize> fmt::Display for Generator<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if (self.coefficient - 1.0).abs() < 1e-15 {
            write!(f, "θ{}", I)
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-θ{}", I)
        } else {
            write!(f, "{}·θ{}", self.coefficient, I)
        }
    }
}

impl<const I: usize> Neg for Generator<I> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

// ============================================================================
// 2. MONOMIAL: Product of generators with compile-time grade
// ============================================================================

/// A Grassmann monomial of grade N: c × θ_{i₁} ∧ θ_{i₂} ∧ ... ∧ θ_{iₙ}
///
/// **Invariant**: `generators` is sorted ascending with no duplicates.
/// This is enforced at construction time.
///
/// # Type Parameters
/// - `N`: The grade (number of generators)
#[derive(Debug, Clone, Copy)]
pub struct Monomial<const N: usize> {
    /// Coefficient
    pub coefficient: f64,
    /// Sorted generator indices (compile-time fixed size)
    pub generators: [usize; N],
}

impl<const N: usize> Monomial<N> {
    /// Create a scalar (grade-0) monomial.
    #[inline]
    pub const fn scalar(c: f64) -> Monomial<0> {
        Monomial {
            coefficient: c,
            generators: [],
        }
    }

    /// Get the grade of this monomial.
    #[inline]
    pub const fn grade(&self) -> usize {
        N
    }

    /// Get the parity (Z₂ grading).
    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    /// Is this effectively zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Scale by a constant.
    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    /// Wedge product with another monomial.
    ///
    /// Returns `None` if there are shared generators (result is zero).
    /// The const generic M + N requires nightly for full arithmetic,
    /// so we return a dynamic representation here.
    pub fn wedge_dynamic<const M: usize>(&self, other: &Monomial<M>) -> Option<DynamicMonomial> {
        // Check for common generators
        for &g in &self.generators {
            if other.generators.binary_search(&g).is_ok() {
                return None;  // θ_i ∧ θ_i = 0
            }
        }

        // Merge sorted lists, counting swaps for sign
        let mut merged = Vec::with_capacity(N + M);
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        while i < N && j < M {
            if self.generators[i] < other.generators[j] {
                merged.push(self.generators[i]);
                i += 1;
            } else {
                merged.push(other.generators[j]);
                swaps += N - i;  // Elements from other pass over remaining self elements
                j += 1;
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps % 2 == 0 { 1.0 } else { -1.0 };

        Some(DynamicMonomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl Monomial<0> {
    /// Create a scalar monomial.
    #[inline]
    pub const fn new_scalar(c: f64) -> Self {
        Self {
            coefficient: c,
            generators: [],
        }
    }
}

impl Monomial<2> {
    /// Wedge with a third generator to get a grade-3 monomial.
    pub fn wedge_gen<const K: usize>(self, other: Generator<K>) -> Option<Monomial<3>> {
        // Check K not in self.generators
        if self.generators.contains(&K) {
            return None;
        }

        let mut gens = [0usize; 3];
        let mut swaps = 0usize;

        // Insert K into sorted position
        let mut idx = 0;
        for (i, &g) in self.generators.iter().enumerate() {
            if K < g && idx == i {
                gens[idx] = K;
                idx += 1;
            }
            gens[idx] = g;
            if K > g {
                swaps += 1;  // K passes over g
            }
            idx += 1;
        }
        if idx == 2 {
            gens[2] = K;
        }

        let sign = if swaps % 2 == 0 { 1.0 } else { -1.0 };

        Some(Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: gens,
        })
    }
}

impl<const N: usize> fmt::Display for Monomial<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if N == 0 {
            return write!(f, "{}", self.coefficient);
        }

        if (self.coefficient - 1.0).abs() < 1e-15 {
            // Unit coefficient, don't print
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-")?;
        } else {
            write!(f, "{}", self.coefficient)?;
        }

        for (i, &g) in self.generators.iter().enumerate() {
            if i > 0 || self.coefficient.abs() > 1.0 + 1e-15 || self.coefficient.abs() < 1.0 - 1e-15 {
                write!(f, "·")?;
            }
            write!(f, "θ{}", g)?;
        }
        Ok(())
    }
}

impl<const N: usize> Neg for Monomial<N> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

// ============================================================================
// 3. DYNAMIC MONOMIAL: Runtime-sized for wedge results
// ============================================================================

/// A monomial with runtime-determined grade.
///
/// Used when const generic arithmetic isn't available (stable Rust).
#[derive(Debug, Clone)]
pub struct DynamicMonomial {
    pub coefficient: f64,
    pub generators: Vec<usize>,
}

impl DynamicMonomial {
    /// Grade of this monomial.
    #[inline]
    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    /// Parity.
    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

    /// Is zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Wedge with another dynamic monomial.
    pub fn wedge(&self, other: &Self) -> Option<Self> {
        // Check for common generators
        for &g in &self.generators {
            if other.generators.binary_search(&g).is_ok() {
                return None;
            }
        }

        // Merge
        let mut merged = Vec::with_capacity(self.generators.len() + other.generators.len());
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        while i < self.generators.len() && j < other.generators.len() {
            if self.generators[i] < other.generators[j] {
                merged.push(self.generators[i]);
                i += 1;
            } else {
                merged.push(other.generators[j]);
                swaps += self.generators.len() - i;
                j += 1;
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps % 2 == 0 { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl fmt::Display for DynamicMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            return write!(f, "{}", self.coefficient);
        }

        write!(f, "{}", self.coefficient)?;
        for &g in &self.generators {
            write!(f, "·θ{}", g)?;
        }
        Ok(())
    }
}

// ============================================================================
// 4. COMPILE-TIME CONSTRAINT HELPERS
// ============================================================================

/// Marker trait for compile-time boolean assertions.
pub trait IsTrue {}

/// Type-level assertion that evaluates to true.
pub struct Assert<const COND: bool>;

impl IsTrue for Assert<true> {}

// ============================================================================
// 5. TYPED ALGEBRA: Full Grassmann number with grade tracking
// ============================================================================

/// A typed Grassmann number that tracks maximum grade at compile time.
///
/// # Type Parameters
/// - `MAX_GRADE`: Maximum grade of any term in this number
pub struct TypedNumber<const MAX_GRADE: usize> {
    /// Terms organized by grade
    terms: Vec<DynamicMonomial>,
}

impl<const MAX_GRADE: usize> TypedNumber<MAX_GRADE> {
    /// Create zero.
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    /// Create from a scalar.
    pub fn scalar(c: f64) -> TypedNumber<0> {
        TypedNumber {
            terms: vec![DynamicMonomial {
                coefficient: c,
                generators: Vec::new(),
            }],
        }
    }

    /// Add a term.
    pub fn add_term(&mut self, term: DynamicMonomial) {
        if term.grade() <= MAX_GRADE && !term.is_zero() {
            self.terms.push(term);
        }
    }

    /// Simplify by combining like terms.
    pub fn simplify(&mut self) {
        use std::collections::HashMap;
        let mut combined: HashMap<Vec<usize>, f64> = HashMap::new();

        for term in &self.terms {
            *combined.entry(term.generators.clone()).or_default() += term.coefficient;
        }

        self.terms = combined
            .into_iter()
            .filter(|(_, c)| c.abs() > 1e-15)
            .map(|(gens, coeff)| DynamicMonomial {
                coefficient: coeff,
                generators: gens,
            })
            .collect();

        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    /// Berezin integration over n variables.
    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms
            .iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }
}

impl<const MAX_GRADE: usize> fmt::Display for TypedNumber<MAX_GRADE> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        for (i, term) in self.terms.iter().enumerate() {
            if i > 0 && term.coefficient >= 0.0 {
                write!(f, " + ")?;
            } else if i > 0 {
                write!(f, " ")?;
            }
            write!(f, "{}", term)?;
        }
        Ok(())
    }
}

// ============================================================================
// 6. CONVENIENCE MACROS
// ============================================================================

/// Create a generator with compile-time index.
#[macro_export]
macro_rules! theta {
    ($i:expr) => {
        $crate::catkit::grassmann_typed::Generator::<$i>::unit()
    };
    ($c:expr, $i:expr) => {
        $crate::catkit::grassmann_typed::Generator::<$i>::new($c)
    };
}

// ============================================================================
// 7. CONVERSION FROM ORIGINAL API
// ============================================================================

impl<const N: usize> From<Monomial<N>> for DynamicMonomial {
    fn from(m: Monomial<N>) -> Self {
        Self {
            coefficient: m.coefficient,
            generators: m.generators.to_vec(),
        }
    }
}

impl<const I: usize> From<Generator<I>> for DynamicMonomial {
    fn from(g: Generator<I>) -> Self {
        Self {
            coefficient: g.coefficient,
            generators: vec![I],
        }
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generator_creation() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(theta_0.index(), 0);
        assert_eq!(theta_1.index(), 1);
        assert!((theta_0.coefficient - 1.0).abs() < 1e-15);
        assert!((theta_1.coefficient - 2.0).abs() < 1e-15);
    }

    #[test]
    fn test_generator_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();

        let product = theta_0.wedge(theta_1);
        assert_eq!(product.grade(), 2);
        assert_eq!(product.generators, [0, 1]);
        assert!((product.coefficient - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_anticommutativity() {
        // θ₁ ∧ θ₀ = -θ₀ ∧ θ₁
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let p1 = theta_0.wedge(theta_1);

        let theta_0b = Generator::<0>::unit();
        let theta_1b = Generator::<1>::unit();
        let p2 = theta_1b.wedge(theta_0b);

        // Both should have same generators [0, 1]
        assert_eq!(p1.generators, [0, 1]);
        assert_eq!(p2.generators, [0, 1]);

        // But opposite signs
        assert!((p1.coefficient + p2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_nilpotency_compile_time() {
        // This test verifies that θ² = 0 is enforced by the type system.
        // The following code would NOT compile:
        //
        //   let theta_0 = Generator::<0>::unit();
        //   let bad = theta_0.wedge(theta_0);  // Error: use of moved value
        //
        // We can't write a test that fails to compile, but we document it here.

        // Instead, test that two different generators work:
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let _product = theta_0.wedge(theta_1);
    }

    #[test]
    fn test_monomial_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let theta_2 = Generator::<2>::new(3.0);
        let m3 = m2.wedge_gen(theta_2);

        assert!(m3.is_some());
        let m3 = m3.unwrap();
        assert_eq!(m3.grade(), 3);
        assert_eq!(m3.generators, [0, 1, 2]);
        assert!((m3.coefficient - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_monomial_wedge_zero() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        // Wedging with θ_0 again should be zero
        let theta_0_again = Generator::<0>::unit();
        let result = m2.wedge_gen(theta_0_again);
        assert!(result.is_none());
    }

    #[test]
    fn test_dynamic_monomial() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let dm: DynamicMonomial = m2.into();
        assert_eq!(dm.grade(), 2);
        assert_eq!(dm.generators, vec![0, 1]);
    }

    #[test]
    fn test_parity() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m1 = theta_0.into_monomial();
        let m2 = theta_0.wedge(theta_1);

        assert_eq!(m1.parity(), Parity::Odd);
        assert_eq!(m2.parity(), Parity::Even);
    }

    #[test]
    fn test_display() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(format!("{}", theta_0), "θ0");
        assert_eq!(format!("{}", theta_1), "2·θ1");

        let m2 = Generator::<0>::unit().wedge(Generator::<1>::unit());
        let s = format!("{}", m2);
        assert!(s.contains("θ0") && s.contains("θ1"));
    }

    #[test]
    fn test_typed_number() {
        let mut num = TypedNumber::<2>::zero();

        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        num.add_term(m2.into());
        num.add_term(DynamicMonomial {
            coefficient: 5.0,
            generators: Vec::new(),
        });

        assert!((num.berezin_integrate(2) - 1.0).abs() < 1e-15);
    }
}
// --- end source: omega_engine_v0/grassmann_typed.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__grassmann_typed.rs bytes=16554 sha256=90476222a80e010c36484f949ba2d39bac79e30b8df119f0e7f36ef7bb4212cf

use std::fmt;
use std::ops::Neg;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Debug)]
pub struct Generator<const I: usize> {
    pub coefficient: f64,
}

impl<const I: usize> Generator<I> {
    #[inline]
    pub const fn new(coefficient: f64) -> Self {
        Self { coefficient }
    }

    #[inline]
    pub const fn unit() -> Self {
        Self { coefficient: 1.0 }
    }

    #[inline]
    pub const fn index(&self) -> usize {
        I
    }

    #[inline]
    pub fn wedge<const J: usize>(self, other: Generator<J>) -> Monomial<2>
    where
        Assert<{ I != J }>: IsTrue,
    {
        let (indices, sign) = if I < J {
            ([I, J], 1.0)
        } else {
            ([J, I], -1.0) // Anticommutativity: θ_I ∧ θ_J = -θ_J ∧ θ_I when I > J
        };

        Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: indices,
        }
    }

    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    #[inline]
    pub fn into_monomial(self) -> Monomial<1> {
        Monomial {
            coefficient: self.coefficient,
            generators: [I],
        }
    }
}

impl<const I: usize> fmt::Display for Generator<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if (self.coefficient - 1.0).abs() < 1e-15 {
            write!(f, "θ{}", I)
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-θ{}", I)
        } else {
            write!(f, "{}·θ{}", self.coefficient, I)
        }
    }
}

impl<const I: usize> Neg for Generator<I> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Monomial<const N: usize> {
    pub coefficient: f64,
    pub generators: [usize; N],
}

impl<const N: usize> Monomial<N> {
    #[inline]
    pub const fn scalar(c: f64) -> Monomial<0> {
        Monomial {
            coefficient: c,
            generators: [],
        }
    }

    #[inline]
    pub const fn grade(&self) -> usize {
        N
    }

    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    #[inline]
    pub fn scale(mut self, c: f64) -> Self {
        self.coefficient *= c;
        self
    }

    pub fn wedge_dynamic<const M: usize>(&self, other: &Monomial<M>) -> Option<DynamicMonomial> {
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        if other.generators.binary_search(&g).is_ok() {
                            return None; // θ_i ∧ θ_i = 0
                        }
                    }
                    None => break,
                }
            }
        }

        let mut merged = Vec::with_capacity(N + M);
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        loop {
            if !(i < N && j < M) {
                break;
            }
            {
                if self.generators[i] < other.generators[j] {
                    merged.push(self.generators[i]);
                    i += 1;
                } else {
                    merged.push(other.generators[j]);
                    swaps += N - i; // Elements from other pass over remaining self elements
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(DynamicMonomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl Monomial<0> {
    #[inline]
    pub const fn new_scalar(c: f64) -> Self {
        Self {
            coefficient: c,
            generators: [],
        }
    }
}

impl Monomial<2> {
    pub fn wedge_gen<const K: usize>(self, other: Generator<K>) -> Option<Monomial<3>> {
        if self.generators.contains(&K) {
            return None;
        }

        let mut gens = [0usize; 3];
        let mut swaps = 0usize;

        let mut idx = 0;
        {
            let mut __iter = (self.generators.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &g)) => {
                        if K < g && idx == i {
                            gens[idx] = K;
                            idx += 1;
                        }
                        gens[idx] = g;
                        if K > g {
                            swaps += 1; // K passes over g
                        }
                        idx += 1;
                    }
                    None => break,
                }
            }
        }
        if idx == 2 {
            gens[2] = K;
        }

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Monomial {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: gens,
        })
    }
}

impl<const N: usize> fmt::Display for Monomial<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if N == 0 {
            return write!(f, "{}", self.coefficient);
        }

        if (self.coefficient - 1.0).abs() < 1e-15 {
        } else if (self.coefficient + 1.0).abs() < 1e-15 {
            write!(f, "-")?;
        } else {
            write!(f, "{}", self.coefficient)?;
        }

        {
            let mut __iter = (self.generators.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &g)) => {
                        if i > 0
                            || self.coefficient.abs() > 1.0 + 1e-15
                            || self.coefficient.abs() < 1.0 - 1e-15
                        {
                            write!(f, "·")?;
                        }
                        write!(f, "θ{}", g)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

impl<const N: usize> Neg for Monomial<N> {
    type Output = Self;
    #[inline]
    fn neg(mut self) -> Self {
        self.coefficient = -self.coefficient;
        self
    }
}

#[derive(Debug, Clone)]
pub struct DynamicMonomial {
    pub coefficient: f64,
    pub generators: Vec<usize>,
}

impl DynamicMonomial {
    #[inline]
    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    #[inline]
    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    pub fn wedge(&self, other: &Self) -> Option<Self> {
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        if other.generators.binary_search(&g).is_ok() {
                            return None;
                        }
                    }
                    None => break,
                }
            }
        }

        let mut merged = Vec::with_capacity(self.generators.len() + other.generators.len());
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        loop {
            if !(i < self.generators.len() && j < other.generators.len()) {
                break;
            }
            {
                if self.generators[i] < other.generators[j] {
                    merged.push(self.generators[i]);
                    i += 1;
                } else {
                    merged.push(other.generators[j]);
                    swaps += self.generators.len() - i;
                    j += 1;
                }
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl fmt::Display for DynamicMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            return write!(f, "{}", self.coefficient);
        }

        write!(f, "{}", self.coefficient)?;
        {
            let mut __iter = (&self.generators).into_iter();
            loop {
                match __iter.next() {
                    Some(&g) => {
                        write!(f, "·θ{}", g)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

pub trait IsTrue {}

pub struct Assert<const COND: bool>;

impl IsTrue for Assert<true> {}

pub struct TypedNumber<const MAX_GRADE: usize> {
    terms: Vec<DynamicMonomial>,
}

impl<const MAX_GRADE: usize> TypedNumber<MAX_GRADE> {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn scalar(c: f64) -> TypedNumber<0> {
        TypedNumber {
            terms: vec![DynamicMonomial {
                coefficient: c,
                generators: Vec::new(),
            }],
        }
    }

    pub fn add_term(&mut self, term: DynamicMonomial) {
        if term.grade() <= MAX_GRADE && !term.is_zero() {
            self.terms.push(term);
        }
    }

    pub fn simplify(&mut self) {
        use std::collections::HashMap;
        let mut combined: HashMap<Vec<usize>, f64> = HashMap::new();

        {
            let mut __iter = (&self.terms).into_iter();
            loop {
                match __iter.next() {
                    Some(term) => {
                        *combined.entry(term.generators.clone()).or_default() += term.coefficient;
                    }
                    None => break,
                }
            }
        }

        self.terms = combined
            .into_iter()
            .filter(|(_, c)| c.abs() > 1e-15)
            .map(|(gens, coeff)| DynamicMonomial {
                coefficient: coeff,
                generators: gens,
            })
            .collect();

        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms
            .iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }
}

impl<const MAX_GRADE: usize> fmt::Display for TypedNumber<MAX_GRADE> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        {
            let mut __iter = (self.terms.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, term)) => {
                        if i > 0 && term.coefficient >= 0.0 {
                            write!(f, " + ")?;
                        } else if i > 0 {
                            write!(f, " ")?;
                        }
                        write!(f, "{}", term)?;
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }
}

#[macro_export]
macro_rules! theta {
    ($i:expr) => {
        $crate::ascent::lambdas::l097_linear_typed::Generator::<$i>::unit()
    };
    ($c:expr, $i:expr) => {
        $crate::ascent::lambdas::l097_linear_typed::Generator::<$i>::new($c)
    };
}

impl<const N: usize> From<Monomial<N>> for DynamicMonomial {
    fn from(m: Monomial<N>) -> Self {
        Self {
            coefficient: m.coefficient,
            generators: m.generators.to_vec(),
        }
    }
}

impl<const I: usize> From<Generator<I>> for DynamicMonomial {
    fn from(g: Generator<I>) -> Self {
        Self {
            coefficient: g.coefficient,
            generators: vec![I],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generator_creation() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(theta_0.index(), 0);
        assert_eq!(theta_1.index(), 1);
        assert!((theta_0.coefficient - 1.0).abs() < 1e-15);
        assert!((theta_1.coefficient - 2.0).abs() < 1e-15);
    }

    #[test]
    fn test_generator_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();

        let product = theta_0.wedge(theta_1);
        assert_eq!(product.grade(), 2);
        assert_eq!(product.generators, [0, 1]);
        assert!((product.coefficient - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_anticommutativity() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let p1 = theta_0.wedge(theta_1);

        let theta_0b = Generator::<0>::unit();
        let theta_1b = Generator::<1>::unit();
        let p2 = theta_1b.wedge(theta_0b);

        assert_eq!(p1.generators, [0, 1]);
        assert_eq!(p2.generators, [0, 1]);

        assert!((p1.coefficient + p2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_nilpotency_compile_time() {

        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let _product = theta_0.wedge(theta_1);
    }

    #[test]
    fn test_monomial_wedge() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let theta_2 = Generator::<2>::new(3.0);
        let m3 = m2.wedge_gen(theta_2);

        assert!(m3.is_some());
        let m3 = m3.unwrap();
        assert_eq!(m3.grade(), 3);
        assert_eq!(m3.generators, [0, 1, 2]);
        assert!((m3.coefficient - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_monomial_wedge_zero() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let theta_0_again = Generator::<0>::unit();
        let result = m2.wedge_gen(theta_0_again);
        assert!(result.is_none());
    }

    #[test]
    fn test_dynamic_monomial() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        let dm: DynamicMonomial = m2.into();
        assert_eq!(dm.grade(), 2);
        assert_eq!(dm.generators, vec![0, 1]);
    }

    #[test]
    fn test_parity() {
        let theta_0 = Generator::<0>::unit();
        let m1 = theta_0.into_monomial();

        let theta_0b = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0b.wedge(theta_1);

        assert_eq!(m1.parity(), Parity::Odd);
        assert_eq!(m2.parity(), Parity::Even);
    }

    #[test]
    fn test_display() {
        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::new(2.0);

        assert_eq!(format!("{}", theta_0), "θ0");
        assert_eq!(format!("{}", theta_1), "2·θ1");

        let m2 = Generator::<0>::unit().wedge(Generator::<1>::unit());
        let s = format!("{}", m2);
        assert!(s.contains("θ0") && s.contains("θ1"));
    }

    #[test]
    fn test_typed_number() {
        let mut num = TypedNumber::<2>::zero();

        let theta_0 = Generator::<0>::unit();
        let theta_1 = Generator::<1>::unit();
        let m2 = theta_0.wedge(theta_1);

        num.add_term(m2.into());
        num.add_term(DynamicMonomial {
            coefficient: 5.0,
            generators: Vec::new(),
        });

        assert!((num.berezin_integrate(2) - 1.0).abs() < 1e-15);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__grassmann_typed.rs
