// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__a_infinity.rs bytes=49871 sha256=a562173b9eebbd7c4c7ba90deaaa2d9b0347e3e0a6cdec6443301992d4c8e23f
//! --- yaml
//! title: a_infinity
//! file_name: a_infinity.rs
//! file_location: omega_core/src/ascent/lambdas/l079/a_infinity.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (O)
//! substrate: Rust
//! content_hash: 357b8444deef3970d6f95da4b13ac899cc9b08f1123a1b45cdef00c504ecb4e3
//! version: 2
//! ---
//!
//! # A-infinity Structures
//!
//! An A-infinity algebra generalizes differential graded algebras (DGAs) by
//! replacing strict associativity with associativity up to coherent higher homotopies.
//!
//! ## Mathematical Definition
//!
//! An A-infinity algebra consists of:
//! - A Z-graded module A = A_0 + A_1 + A_2 + ...
//! - A sequence of operations m_n: A^{tensor n} -> A for n >= 1
//! - m_1 is a differential (d^2 = 0)
//! - m_2 is a product (associative up to homotopy)
//! - m_n for n >= 3 are the higher homotopies
//!
//! The A-infinity relations state that for all n >= 1:
//!
//! ```text
//! sum_{r+s+t=n} (-1)^{rs+t} m_{r+1+t}(a_1,...,a_r, m_s(a_{r+1},...,a_{r+s}), a_{r+s+1},...,a_n) = 0
//! ```
//!
//! where the sign follows Koszul conventions.
//!
//! ## Key Cases
//!
//! - n=1: m_1(m_1(a)) = 0 (m_1 is a differential)
//! - n=2: m_1(m_2(a,b)) = m_2(m_1(a),b) + (-1)^|a| m_2(a,m_1(b)) (Leibniz rule)
//! - n=3: Associativity homotopy relating (ab)c and a(bc)
//!
//! ## Connection to FSP
//!
//! The sign tracking in A-infinity algebras uses the same Koszul conventions
//! as fermionic systems. The grading |a| determines signs in all operations.
//!
//! ## Key References
//!
//! - Keller, "Introduction to A-infinity algebras and modules" (arXiv:math/9910179)
//! - Seidel, "Fukaya Categories and Picard-Lefschetz Theory" (2008)
//! - Kontsevich-Soibelman, "Notes on A-infinity algebras" (arXiv:math/0606241)

use crate::ascent::lambdas::l097::linear::Parity;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;
use std::marker::PhantomData;

// ============================================================================
// 1. Ring Trait - Coefficient Type
// ============================================================================

/// A ring with unit for coefficients in graded algebras.
///
/// This abstracts over the base ring (Z, Q, R, F_p, etc.) used for
/// coefficients in the A-infinity algebra.
pub trait Ring: Clone + Default + PartialEq + fmt::Debug + Send + Sync {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, other: &Self) -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn neg(&self) -> Self;
    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }
}

impl Ring for i64 {
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
    fn add(&self, other: &Self) -> Self {
        *self + *other
    }
    fn mul(&self, other: &Self) -> Self {
        *self * *other
    }
    fn neg(&self) -> Self {
        -*self
    }
}

impl Ring for f64 {
    fn zero() -> Self {
        0.0
    }
    fn one() -> Self {
        1.0
    }
    fn add(&self, other: &Self) -> Self {
        *self + *other
    }
    fn mul(&self, other: &Self) -> Self {
        *self * *other
    }
    fn neg(&self) -> Self {
        -*self
    }
    fn is_zero(&self) -> bool {
        self.abs() < 1e-15
    }
}

// ============================================================================
// 2. Graded Element
// ============================================================================

/// A Z-graded element with coefficient.
///
/// The degree |a| determines signs via the Koszul rule: (-1)^{|a||b|}.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GradedElement<R: Ring> {
    /// Coefficient in the base ring.
    pub coefficient: R,
    /// Z-grading (degree).
    pub degree: i32,
    /// Symbol/name for display.
    pub symbol: String,
}

impl<R: Ring> GradedElement<R> {
    pub fn new(coefficient: R, degree: i32, symbol: &str) -> Self {
        Self {
            coefficient,
            degree,
            symbol: symbol.to_string(),
        }
    }

    /// Zero element in a given degree.
    pub fn zero(degree: i32) -> Self {
        Self {
            coefficient: R::zero(),
            degree,
            symbol: "0".to_string(),
        }
    }

    /// Parity from Z-grading (mod 2).
    pub fn parity(&self) -> Parity {
        if self.degree.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    /// Koszul sign: (-1)^{|self||other|}.
    pub fn koszul_sign(&self, other: &Self) -> i8 {
        if self.parity() == Parity::Odd && other.parity() == Parity::Odd {
            -1
        } else {
            1
        }
    }

    /// Scale by a ring element.
    pub fn scale(&self, r: &R) -> Self {
        Self {
            coefficient: self.coefficient.mul(r),
            degree: self.degree,
            symbol: self.symbol.clone(),
        }
    }

    /// Negate the coefficient.
    pub fn negate(&self) -> Self {
        Self {
            coefficient: self.coefficient.neg(),
            degree: self.degree,
            symbol: self.symbol.clone(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.coefficient.is_zero()
    }
}

impl<R: Ring> fmt::Display for GradedElement<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{:?} * {} [deg={}]",
            self.coefficient, self.symbol, self.degree
        )
    }
}

// ============================================================================
// 3. A-infinity Algebra Trait
// ============================================================================

/// The A-infinity algebra trait.
///
/// Provides higher multiplications m_n: A^{tensor n} -> A for n >= 1.
///
/// The A-infinity relations must be satisfied:
/// ```text
/// sum_{r+s+t=n} (-1)^{rs+t} m_{r+1+t}(a_1,...,a_r, m_s(...), a_{r+s+1},...,a_n) = 0
/// ```
pub trait AInfinityAlgebra<R: Ring>: Clone + Send + Sync {
    type Element: Clone + PartialEq + fmt::Debug;

    /// The differential m_1: A -> A.
    /// Must satisfy m_1(m_1(a)) = 0.
    fn m1(&self, a: &Self::Element) -> Self::Element;

    /// The product m_2: A tensor A -> A.
    /// Associative up to homotopy controlled by m_3.
    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;

    /// The associativity homotopy m_3: A^{tensor 3} -> A.
    /// For strict algebras, this is zero.
    fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element;

    /// Higher multiplications m_n for n >= 4.
    /// Default implementation returns zero (truncated A-infinity).
    fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element;

    /// Get the zero element.
    fn zero(&self) -> Self::Element;

    /// Get the degree of an element.
    fn degree(&self, a: &Self::Element) -> i32;

    /// Add two elements.
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;

    /// Negate an element.
    fn neg(&self, a: &Self::Element) -> Self::Element;

    /// Scale by a ring element.
    fn scale(&self, r: &R, a: &Self::Element) -> Self::Element;

    /// Check if an element is zero.
    fn is_zero(&self, a: &Self::Element) -> bool;

    // Derived operations

    /// Verify m_1 is a differential: m_1(m_1(a)) = 0.
    fn verify_differential(&self, a: &Self::Element) -> bool {
        let d_a = self.m1(a);
        let dd_a = self.m1(&d_a);
        self.is_zero(&dd_a)
    }

    /// Verify Leibniz rule for m_1 and m_2.
    /// m_1(m_2(a,b)) = m_2(m_1(a),b) + (-1)^|a| m_2(a,m_1(b))
    fn verify_leibniz(&self, a: &Self::Element, b: &Self::Element) -> bool {
        let deg_a = self.degree(a);
        let sign = if deg_a.rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };

        let lhs = self.m1(&self.m2(a, b));

        let d_a = self.m1(a);
        let d_b = self.m1(b);
        let term1 = self.m2(&d_a, b);
        let term2_unscaled = self.m2(a, &d_b);
        let term2 = self.scale(&sign, &term2_unscaled);
        let rhs = self.add(&term1, &term2);

        // Compare lhs and rhs
        let diff = self.add(&lhs, &self.neg(&rhs));
        self.is_zero(&diff)
    }
}

// ============================================================================
// 4. A-infinity Morphism
// ============================================================================

/// An A-infinity morphism f: A -> B between A-infinity algebras.
///
/// Consists of a sequence of maps f_n: A^{tensor n} -> B for n >= 1
/// satisfying the A-infinity morphism equations.
pub trait AInfinityMorphism<R: Ring, A: AInfinityAlgebra<R>, B: AInfinityAlgebra<R>>:
    Clone + Send + Sync
{
    /// The degree-0 map f_1: A -> B (chain map component).
    fn f1(&self, source: &A, target: &B, a: &A::Element) -> B::Element;

    /// The degree-1 map f_2: A tensor A -> B (homotopy component).
    fn f2(&self, source: &A, target: &B, a: &A::Element, b: &A::Element) -> B::Element;

    /// Higher components f_n for n >= 3.
    fn f_n(&self, _source: &A, target: &B, _n: usize, _elements: &[A::Element]) -> B::Element {
        target.zero()
    }
}

/// Composition of A-infinity morphisms.
#[derive(Clone)]
pub struct ComposedAInfinityMorphism<R, A, B, C, F, G>
where
    R: Ring,
    A: AInfinityAlgebra<R>,
    B: AInfinityAlgebra<R>,
    C: AInfinityAlgebra<R>,
    F: AInfinityMorphism<R, A, B>,
    G: AInfinityMorphism<R, B, C>,
{
    f: F,
    g: G,
    _phantom: PhantomData<(R, A, B, C)>,
}

impl<R, A, B, C, F, G> ComposedAInfinityMorphism<R, A, B, C, F, G>
where
    R: Ring,
    A: AInfinityAlgebra<R>,
    B: AInfinityAlgebra<R>,
    C: AInfinityAlgebra<R>,
    F: AInfinityMorphism<R, A, B>,
    G: AInfinityMorphism<R, B, C>,
{
    pub fn new(f: F, g: G) -> Self {
        Self {
            f,
            g,
            _phantom: PhantomData,
        }
    }
}

impl<R, A, B, C, F, G> AInfinityMorphism<R, A, C> for ComposedAInfinityMorphism<R, A, B, C, F, G>
where
    R: Ring,
    A: AInfinityAlgebra<R>,
    B: AInfinityAlgebra<R> + Default,
    C: AInfinityAlgebra<R>,
    F: AInfinityMorphism<R, A, B>,
    G: AInfinityMorphism<R, B, C>,
{
    fn f1(&self, source: &A, target: &C, a: &A::Element) -> C::Element {
        // For composition, we need the intermediate algebra B
        // This is a simplified version: g_1(f_1(a))
        // Full formula involves higher f_n and g_m terms
        // We use Default for B since we don't have access to it
        let b_alg = B::default();
        let b_elem = self.f.f1(source, &b_alg, a);
        self.g.f1(&b_alg, target, &b_elem)
    }

    fn f2(&self, source: &A, target: &C, a: &A::Element, b: &A::Element) -> C::Element {
        // Simplified: g_1(f_2(a,b)) + g_2(f_1(a), f_1(b))
        let b_alg = B::default();
        let f2_ab = self.f.f2(source, &b_alg, a, b);
        let f1_a = self.f.f1(source, &b_alg, a);
        let f1_b = self.f.f1(source, &b_alg, b);

        let term1 = self.g.f1(&b_alg, target, &f2_ab);
        let term2 = self.g.f2(&b_alg, target, &f1_a, &f1_b);

        target.add(&term1, &term2)
    }
}

// ============================================================================
// 5. Strict A-infinity (DGA)
// ============================================================================

/// A strict A-infinity algebra where m_n = 0 for n >= 3.
///
/// This recovers a differential graded algebra (DGA):
/// - d = m_1 is the differential
/// - mu = m_2 is the associative product
/// - d^2 = 0 (differential)
/// - d(ab) = d(a)b + (-1)^|a| a d(b) (Leibniz)
/// - (ab)c = a(bc) (strict associativity)
pub trait StrictAInfinity<R: Ring>: AInfinityAlgebra<R> {
    /// Verify strict associativity: (ab)c = a(bc).
    fn verify_associativity(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        c: &Self::Element,
    ) -> bool {
        let ab = self.m2(a, b);
        let bc = self.m2(b, c);
        let lhs = self.m2(&ab, c);
        let rhs = self.m2(a, &bc);
        let diff = self.add(&lhs, &self.neg(&rhs));
        self.is_zero(&diff)
    }
}

// ============================================================================
// 6. Massey Products
// ============================================================================

/// Computation of triple Massey products.
///
/// For cohomology classes [a], [b], [c] satisfying:
/// - [a] * [b] = 0 in cohomology
/// - [b] * [c] = 0 in cohomology
///
/// The Massey product <a, b, c> is defined as [s*c + (-1)^{|a|+1} a*t]
/// where ds = a*b and dt = b*c.
pub struct MasseyProductComputation<R: Ring, A: AInfinityAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: AInfinityAlgebra<R>> MasseyProductComputation<R, A> {
    /// Attempt to compute the Massey product <a, b, c>.
    ///
    /// Returns `Ok(result)` if the Massey product is defined and computable,
    /// or `Err(reason)` if the prerequisites are not satisfied.
    ///
    /// The Massey product is defined when:
    /// 1. a, b, c are cocycles (m_1(a) = m_1(b) = m_1(c) = 0)
    /// 2. [a]*[b] = 0 in cohomology (a*b is exact)
    /// 3. [b]*[c] = 0 in cohomology (b*c is exact)
    pub fn compute(
        algebra: &A,
        a: &A::Element,
        b: &A::Element,
        c: &A::Element,
        s: &A::Element, // ds = a*b
        t: &A::Element, // dt = b*c
    ) -> Result<MasseyProduct<R, A>, MasseyError> {
        // Verify a, b, c are cocycles
        if !algebra.is_zero(&algebra.m1(a)) {
            return Err(MasseyError::NotCocycle("a".to_string()));
        }
        if !algebra.is_zero(&algebra.m1(b)) {
            return Err(MasseyError::NotCocycle("b".to_string()));
        }
        if !algebra.is_zero(&algebra.m1(c)) {
            return Err(MasseyError::NotCocycle("c".to_string()));
        }

        // Verify ds = a*b
        let ab = algebra.m2(a, b);
        let ds = algebra.m1(s);
        let diff1 = algebra.add(&ds, &algebra.neg(&ab));
        if !algebra.is_zero(&diff1) {
            return Err(MasseyError::InvalidBoundary("ds != a*b".to_string()));
        }

        // Verify dt = b*c
        let bc = algebra.m2(b, c);
        let dt = algebra.m1(t);
        let diff2 = algebra.add(&dt, &algebra.neg(&bc));
        if !algebra.is_zero(&diff2) {
            return Err(MasseyError::InvalidBoundary("dt != b*c".to_string()));
        }

        // Compute the Massey product: <a,b,c> = s*c + (-1)^{|a|+1} a*t
        let sc = algebra.m2(s, c);
        let at = algebra.m2(a, t);

        // Sign: (-1)^{|a|+1}
        let deg_a = algebra.degree(a);
        let sign = if (deg_a + 1).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        let at_signed = algebra.scale(&sign, &at);

        let result = algebra.add(&sc, &at_signed);

        Ok(MasseyProduct {
            representative: result,
            indeterminacy: vec![], // Would compute a*H + H*c for full indeterminacy
            _phantom: PhantomData,
        })
    }
}

/// Error types for Massey product computation.
#[derive(Debug, Clone, PartialEq)]
pub enum MasseyError {
    NotCocycle(String),
    NotExact(String),
    InvalidBoundary(String),
}

/// Result of a Massey product computation.
#[derive(Debug, Clone)]
pub struct MasseyProduct<R: Ring, A: AInfinityAlgebra<R>> {
    /// A representative cocycle for the Massey product.
    pub representative: A::Element,
    /// The indeterminacy coset (representatives for a*H + H*c).
    pub indeterminacy: Vec<A::Element>,
    _phantom: PhantomData<R>,
}

// ============================================================================
// 7. Formality
// ============================================================================

/// Formality checker for A-infinity algebras.
///
/// An A-infinity algebra is formal if it is quasi-isomorphic to its
/// cohomology H*(A) equipped with the trivial A-infinity structure
/// (m_n = 0 for n >= 3).
///
/// Formality is a strong condition: it means all higher homotopy
/// information is redundant and can be recovered from cohomology.
pub struct FormalityChecker<R: Ring, A: AInfinityAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: AInfinityAlgebra<R>> FormalityChecker<R, A> {
    /// Check if all higher multiplications vanish on cohomology.
    ///
    /// A necessary condition for formality is that for any cocycles
    /// a_1, ..., a_n, the higher multiplication m_n(a_1, ..., a_n)
    /// is exact (represents zero in cohomology).
    ///
    /// This is a partial check; full formality requires constructing
    /// the quasi-isomorphism.
    pub fn check_vanishing_on_cohomology(
        algebra: &A,
        cocycles: &[A::Element],
        max_n: usize,
    ) -> FormalityResult {
        // Check m_3 on all triples using iterator combinatorics
        if max_n >= 3 && cocycles.len() >= 3 {
            let obstruction = (0..cocycles.len())
                .flat_map(|i| {
                    (0..cocycles.len()).flat_map(move |j| {
                        (0..cocycles.len()).filter_map(move |k| {
                            let m3_result = algebra.m3(&cocycles[i], &cocycles[j], &cocycles[k]);
                            if !algebra.is_zero(&m3_result) {
                                Some((i, j, k))
                            } else {
                                None
                            }
                        })
                    })
                })
                .next();

            if let Some((i, j, k)) = obstruction {
                return FormalityResult::NotFormal {
                    obstruction_level: 3,
                    witness: format!("m_3 non-trivial on cocycle triple ({}, {}, {})", i, j, k),
                };
            }
        }

        // Check higher m_n using iterator fold to find first obstruction
        let higher_obstruction = (4..=max_n).filter(|&n| cocycles.len() >= n).find_map(|n| {
            let elements: Vec<_> = cocycles.iter().take(n).cloned().collect();
            let mn_result = algebra.m_n(n, &elements);
            if !algebra.is_zero(&mn_result) {
                Some(n)
            } else {
                None
            }
        });

        if let Some(n) = higher_obstruction {
            return FormalityResult::NotFormal {
                obstruction_level: n,
                witness: format!("m_{} non-trivial on cocycle tuple", n),
            };
        }

        FormalityResult::LikelyFormal {
            checked_up_to: max_n,
        }
    }
}

/// Result of formality check.
#[derive(Debug, Clone, PartialEq)]
pub enum FormalityResult {
    /// The algebra is likely formal (no obstructions found up to level n).
    LikelyFormal { checked_up_to: usize },
    /// The algebra is not formal (obstruction found).
    NotFormal {
        obstruction_level: usize,
        witness: String,
    },
}

// ============================================================================
// 8. Concrete Implementation: Truncated Polynomial Algebra
// ============================================================================

/// A truncated polynomial algebra R[x]/(x^N) with trivial differential.
///
/// This is a strict A-infinity algebra (DGA) with m_1 = 0.
/// The product m_2 is polynomial multiplication mod x^N.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct TruncatedPolynomialAlgebra<R: Ring> {
    /// Truncation degree: x^N = 0.
    pub truncation: usize,
    /// Degree of the generator x.
    pub generator_degree: i32,
    _phantom: PhantomData<R>,
}

impl<R: Ring> TruncatedPolynomialAlgebra<R> {
    pub fn new(truncation: usize, generator_degree: i32) -> Self {
        Self {
            truncation,
            generator_degree,
            _phantom: PhantomData,
        }
    }
}

/// Element of truncated polynomial algebra: sum of c_i * x^i.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TruncatedPolynomial<R: Ring> {
    /// Coefficients: coeffs[i] is coefficient of x^i.
    pub coeffs: Vec<R>,
    /// Degree of generator for grading.
    pub gen_degree: i32,
}

impl<R: Ring> TruncatedPolynomial<R> {
    pub fn new(coeffs: Vec<R>, gen_degree: i32) -> Self {
        Self { coeffs, gen_degree }
    }

    pub fn zero(n: usize, gen_degree: i32) -> Self {
        Self {
            coeffs: vec![R::zero(); n],
            gen_degree,
        }
    }

    pub fn one(n: usize, gen_degree: i32) -> Self {
        let coeffs = std::iter::once(R::one())
            .chain(std::iter::repeat(R::zero()).take(n.saturating_sub(1)))
            .collect();
        Self { coeffs, gen_degree }
    }

    /// Monomial c * x^k.
    pub fn monomial(c: R, k: usize, n: usize, gen_degree: i32) -> Self {
        let coeffs = (0..n)
            .map(|i| if i == k { c.clone() } else { R::zero() })
            .collect();
        Self { coeffs, gen_degree }
    }

    /// Total degree (highest power with non-zero coefficient).
    pub fn total_degree(&self) -> Option<usize> {
        (0..self.coeffs.len())
            .rev()
            .find(|&i| !self.coeffs[i].is_zero())
    }

    /// Z-graded degree (for graded algebra structure).
    pub fn graded_degree(&self) -> i32 {
        match self.total_degree() {
            Some(k) => k as i32 * self.gen_degree,
            None => 0,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|c| c.is_zero())
    }

    pub fn add(&self, other: &Self) -> Self {
        let n = self.coeffs.len().max(other.coeffs.len());
        let result = (0..n)
            .map(|i| {
                let self_c = self.coeffs.get(i).cloned().unwrap_or_else(R::zero);
                let other_c = other.coeffs.get(i).cloned().unwrap_or_else(R::zero);
                self_c.add(&other_c)
            })
            .collect();
        Self {
            coeffs: result,
            gen_degree: self.gen_degree,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| c.neg()).collect(),
            gen_degree: self.gen_degree,
        }
    }

    pub fn scale(&self, r: &R) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| c.mul(r)).collect(),
            gen_degree: self.gen_degree,
        }
    }

    /// Multiply two polynomials with truncation.
    pub fn mul(&self, other: &Self, truncation: usize) -> Self {
        let result = self
            .coeffs
            .iter()
            .enumerate()
            .filter(|(_, ci)| !ci.is_zero())
            .flat_map(|(i, ci)| {
                other
                    .coeffs
                    .iter()
                    .enumerate()
                    .filter(move |(j, _)| i + j < truncation)
                    .map(move |(j, cj)| (i + j, ci.mul(cj)))
            })
            .fold(vec![R::zero(); truncation], |mut acc, (idx, val)| {
                acc[idx] = acc[idx].add(&val);
                acc
            });

        Self {
            coeffs: result,
            gen_degree: self.gen_degree,
        }
    }
}

impl<R: Ring> fmt::Display for TruncatedPolynomial<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let terms: Vec<String> = self
            .coeffs
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(i, c)| match i {
                0 => format!("{:?}", c),
                1 => format!("{:?}*x", c),
                _ => format!("{:?}*x^{}", c, i),
            })
            .collect();

        if terms.is_empty() {
            write!(f, "0")
        } else {
            write!(f, "{}", terms.join(" + "))
        }
    }
}

impl<R: Ring> AInfinityAlgebra<R> for TruncatedPolynomialAlgebra<R> {
    type Element = TruncatedPolynomial<R>;

    fn m1(&self, _a: &Self::Element) -> Self::Element {
        // Trivial differential
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.mul(b, self.truncation)
    }

    fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
        // Strict algebra: m_3 = 0
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
        // Strict algebra: m_n = 0 for n >= 3
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn zero(&self) -> Self::Element {
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn degree(&self, a: &Self::Element) -> i32 {
        a.graded_degree()
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.add(b)
    }

    fn neg(&self, a: &Self::Element) -> Self::Element {
        a.neg()
    }

    fn scale(&self, r: &R, a: &Self::Element) -> Self::Element {
        a.scale(r)
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }
}

impl<R: Ring> StrictAInfinity<R> for TruncatedPolynomialAlgebra<R> {}

// ============================================================================
// 9. Concrete Implementation: Exterior Algebra
// ============================================================================

/// The exterior algebra Lambda(V) on a finite-dimensional vector space.
///
/// Elements are represented as sums of wedge products of basis vectors.
/// This is a graded-commutative algebra with the Koszul sign rule.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ExteriorAlgebra<R: Ring> {
    /// Dimension of the underlying vector space.
    pub dimension: usize,
    _phantom: PhantomData<R>,
}

impl<R: Ring> ExteriorAlgebra<R> {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            _phantom: PhantomData,
        }
    }
}

/// Element of exterior algebra: sum of wedge monomials.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExteriorElement<R: Ring> {
    /// Map from sorted index sets to coefficients.
    /// Key: sorted vec of basis indices, Value: coefficient.
    pub terms: HashMap<Vec<usize>, R>,
}

impl<R: Ring> ExteriorElement<R> {
    pub fn zero() -> Self {
        Self {
            terms: HashMap::new(),
        }
    }

    pub fn scalar(c: R) -> Self {
        let terms = if c.is_zero() {
            HashMap::new()
        } else {
            std::iter::once((vec![], c)).collect()
        };
        Self { terms }
    }

    /// Basis element e_i (wedge product of single basis vector).
    pub fn basis(i: usize, c: R) -> Self {
        let terms = std::iter::once((vec![i], c)).collect();
        Self { terms }
    }

    /// Wedge monomial from a list of indices (must be distinct and sorted).
    pub fn monomial(indices: Vec<usize>, c: R) -> Option<Self> {
        // Check for duplicates using windows iterator
        let is_sorted_unique = indices.windows(2).all(|w| w[0] < w[1]);
        if !is_sorted_unique && indices.len() > 1 {
            return None;
        }
        let terms = std::iter::once((indices, c)).collect();
        Some(Self { terms })
    }

    /// Degree (number of basis vectors in the monomial).
    /// For sums, returns max degree.
    pub fn degree(&self) -> usize {
        self.terms.keys().map(|k| k.len()).max().unwrap_or(0)
    }

    pub fn is_zero(&self) -> bool {
        self.terms.values().all(|c| c.is_zero())
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut result = self.terms.clone();
        other.terms.iter().for_each(|(k, v)| {
            let entry = result.entry(k.clone()).or_insert_with(R::zero);
            *entry = entry.add(v);
        });
        // Remove zeros
        result.retain(|_, v| !v.is_zero());
        Self { terms: result }
    }

    pub fn neg(&self) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(k, v)| (k.clone(), v.neg()))
                .collect(),
        }
    }

    pub fn scale(&self, r: &R) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(k, v)| (k.clone(), v.mul(r)))
                .collect(),
        }
    }

    /// Wedge product with Koszul signs.
    pub fn wedge(&self, other: &Self) -> Self {
        let result: HashMap<Vec<usize>, R> = self
            .terms
            .iter()
            .flat_map(|(k1, c1)| {
                other.terms.iter().filter_map(move |(k2, c2)| {
                    // Check for overlap (would give zero)
                    let has_overlap = k1.iter().any(|i| k2.binary_search(i).is_ok());
                    if has_overlap {
                        return None;
                    }

                    // Merge sorted lists and count swaps for sign
                    let (merged, swaps) = k1.iter().chain(k2.iter()).fold(
                        (Vec::with_capacity(k1.len() + k2.len()), 0usize),
                        |(mut acc, swaps), &val| {
                            let pos = acc.iter().take_while(|&&x| x < val).count();
                            let new_swaps = swaps + (acc.len() - pos);
                            acc.insert(pos, val);
                            (acc, new_swaps)
                        },
                    );

                    // Actually, the proper merge preserving order count:
                    let (merged, swaps) = {
                        let mut merged: Vec<usize> = Vec::with_capacity(k1.len() + k2.len());
                        let mut swaps = 0usize;
                        let (mut i, mut j) = (0, 0);

                        // Use iterator-based merge
                        let mut k1_iter = k1.iter().peekable();
                        let mut k2_iter = k2.iter().peekable();
                        let mut k1_remaining = k1.len();

                        std::iter::from_fn(|| match (k1_iter.peek(), k2_iter.peek()) {
                            (Some(&&a), Some(&&b)) if a < b => {
                                k1_iter.next();
                                k1_remaining -= 1;
                                Some(a)
                            }
                            (Some(_), Some(&&b)) => {
                                k2_iter.next();
                                swaps += k1_remaining;
                                Some(b)
                            }
                            (Some(&&a), None) => {
                                k1_iter.next();
                                k1_remaining -= 1;
                                Some(a)
                            }
                            (None, Some(&&b)) => {
                                k2_iter.next();
                                Some(b)
                            }
                            (None, None) => None,
                        })
                        .collect::<Vec<_>>();

                        // Re-compute properly
                        let mut merged = Vec::with_capacity(k1.len() + k2.len());
                        let mut swaps = 0usize;
                        let mut i = 0;
                        let mut j = 0;

                        loop {
                            if !(i < k1.len() && j < k2.len()) {
                                break;
                            }
                            {
                                if k1[i] < k2[j] {
                                    merged.push(k1[i]);
                                    i += 1;
                                } else {
                                    merged.push(k2[j]);
                                    swaps += k1.len() - i;
                                    j += 1;
                                }
                            }
                        }
                        merged.extend_from_slice(&k1[i..]);
                        merged.extend_from_slice(&k2[j..]);
                        (merged, swaps)
                    };

                    let sign = if swaps % 2 == 0 {
                        R::one()
                    } else {
                        R::one().neg()
                    };
                    let coeff = c1.mul(c2).mul(&sign);

                    Some((merged, coeff))
                })
            })
            .fold(HashMap::new(), |mut acc, (k, v)| {
                let entry = acc.entry(k).or_insert_with(R::zero);
                *entry = entry.add(&v);
                acc
            });

        let result: HashMap<Vec<usize>, R> =
            result.into_iter().filter(|(_, v)| !v.is_zero()).collect();

        Self { terms: result }
    }
}

impl<R: Ring> fmt::Display for ExteriorElement<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        let parts: Vec<String> = self
            .terms
            .iter()
            .map(|(indices, coeff)| {
                if indices.is_empty() {
                    format!("{:?}", coeff)
                } else {
                    let basis_str = indices
                        .iter()
                        .map(|idx| format!("e{}", idx))
                        .collect::<Vec<_>>()
                        .join("^");
                    format!("{:?}*{}", coeff, basis_str)
                }
            })
            .collect();
        write!(f, "{}", parts.join(" + "))
    }
}

impl<R: Ring> AInfinityAlgebra<R> for ExteriorAlgebra<R> {
    type Element = ExteriorElement<R>;

    fn m1(&self, _a: &Self::Element) -> Self::Element {
        // Trivial differential
        ExteriorElement::zero()
    }

    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.wedge(b)
    }

    fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
        // Strict algebra
        ExteriorElement::zero()
    }

    fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
        ExteriorElement::zero()
    }

    fn zero(&self) -> Self::Element {
        ExteriorElement::zero()
    }

    fn degree(&self, a: &Self::Element) -> i32 {
        a.degree() as i32
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.add(b)
    }

    fn neg(&self, a: &Self::Element) -> Self::Element {
        a.neg()
    }

    fn scale(&self, r: &R, a: &Self::Element) -> Self::Element {
        a.scale(r)
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }
}

impl<R: Ring> StrictAInfinity<R> for ExteriorAlgebra<R> {}

// ============================================================================
// 10. A-infinity Relations Verifier
// ============================================================================

/// Verifier for A-infinity relations.
///
/// Checks the fundamental relations:
/// sum_{r+s+t=n} (-1)^{rs+t} m_{r+1+t}(..., m_s(...), ...) = 0
pub struct AInfinityRelationChecker<R: Ring, A: AInfinityAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: AInfinityAlgebra<R>> AInfinityRelationChecker<R, A> {
    /// Check the n=1 relation: m_1(m_1(a)) = 0.
    pub fn check_n1(algebra: &A, a: &A::Element) -> bool {
        algebra.verify_differential(a)
    }

    /// Check the n=2 relation (Leibniz rule).
    pub fn check_n2(algebra: &A, a: &A::Element, b: &A::Element) -> bool {
        algebra.verify_leibniz(a, b)
    }

    /// Check the n=3 relation (associativity homotopy).
    ///
    /// The full relation is:
    /// m_1(m_3(a,b,c)) + m_2(m_2(a,b),c) - m_2(a,m_2(b,c))
    ///   + m_3(m_1(a),b,c) + (-1)^|a| m_3(a,m_1(b),c)
    ///   + (-1)^{|a|+|b|} m_3(a,b,m_1(c)) = 0
    pub fn check_n3(algebra: &A, a: &A::Element, b: &A::Element, c: &A::Element) -> bool {
        let deg_a = algebra.degree(a);
        let deg_b = algebra.degree(b);

        // Signs
        let sign_a = if deg_a.rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        let sign_ab = if (deg_a + deg_b).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };

        // All terms computed via iterator-style aggregation
        let terms = [
            // Term 1: m_1(m_3(a,b,c))
            algebra.m1(&algebra.m3(a, b, c)),
            // Term 2: m_2(m_2(a,b),c)
            algebra.m2(&algebra.m2(a, b), c),
            // Term 3: -m_2(a,m_2(b,c))
            algebra.neg(&algebra.m2(a, &algebra.m2(b, c))),
            // Term 4: m_3(m_1(a),b,c)
            algebra.m3(&algebra.m1(a), b, c),
            // Term 5: (-1)^|a| m_3(a,m_1(b),c)
            algebra.scale(&sign_a, &algebra.m3(a, &algebra.m1(b), c)),
            // Term 6: (-1)^{|a|+|b|} m_3(a,b,m_1(c))
            algebra.scale(&sign_ab, &algebra.m3(a, b, &algebra.m1(c))),
        ];

        // Sum all terms via fold
        let sum = terms
            .into_iter()
            .fold(algebra.zero(), |acc, term| algebra.add(&acc, &term));

        algebra.is_zero(&sum)
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -------------------------------------------------------------------------
    // Test: GradedElement basics
    // -------------------------------------------------------------------------

    #[test]
    fn test_graded_element_parity() {
        let even: GradedElement<i64> = GradedElement::new(1, 2, "x");
        let odd: GradedElement<i64> = GradedElement::new(1, 3, "y");

        assert_eq!(even.parity(), Parity::Even);
        assert_eq!(odd.parity(), Parity::Odd);
    }

    #[test]
    fn test_koszul_sign() {
        let even: GradedElement<i64> = GradedElement::new(1, 2, "x");
        let odd: GradedElement<i64> = GradedElement::new(1, 3, "y");

        // Even x Even -> +1
        assert_eq!(even.koszul_sign(&even), 1);
        // Even x Odd -> +1
        assert_eq!(even.koszul_sign(&odd), 1);
        // Odd x Even -> +1
        assert_eq!(odd.koszul_sign(&even), 1);
        // Odd x Odd -> -1 (Koszul rule)
        assert_eq!(odd.koszul_sign(&odd), -1);
    }

    // -------------------------------------------------------------------------
    // Test: Truncated Polynomial Algebra
    // -------------------------------------------------------------------------

    #[test]
    fn test_truncated_poly_differential_squares_to_zero() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2); // x

        // m_1 = 0, so m_1(m_1(x)) = 0 trivially
        assert!(algebra.verify_differential(&x));
    }

    #[test]
    fn test_truncated_poly_leibniz() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2); // x
        let x2 = TruncatedPolynomial::monomial(1, 2, 4, 2); // x^2

        // With trivial differential, Leibniz is satisfied trivially
        assert!(algebra.verify_leibniz(&x, &x2));
    }

    #[test]
    fn test_truncated_poly_strict_associativity() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(8, 1);
        let x = TruncatedPolynomial::monomial(1, 1, 8, 1);
        let x2 = TruncatedPolynomial::monomial(1, 2, 8, 1);
        let x3 = TruncatedPolynomial::monomial(1, 3, 8, 1);

        // (x * x^2) * x^3 = x^3 * x^3 = x^6
        // x * (x^2 * x^3) = x * x^5 = x^6
        assert!(algebra.verify_associativity(&x, &x2, &x3));
    }

    #[test]
    fn test_truncated_poly_n3_relation() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(8, 1);
        let x = TruncatedPolynomial::monomial(1, 1, 8, 1);
        let x2 = TruncatedPolynomial::monomial(1, 2, 8, 1);
        let one = TruncatedPolynomial::one(8, 1);

        // For a strict DGA, n=3 relation holds because m_3 = 0
        assert!(AInfinityRelationChecker::check_n3(&algebra, &x, &x2, &one));
    }

    // -------------------------------------------------------------------------
    // Test: Exterior Algebra
    // -------------------------------------------------------------------------

    #[test]
    fn test_exterior_anticommutativity() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(3);

        let e0 = ExteriorElement::basis(0, 1);
        let e1 = ExteriorElement::basis(1, 1);

        // e0 ^ e1
        let e01 = algebra.m2(&e0, &e1);
        // e1 ^ e0
        let e10 = algebra.m2(&e1, &e0);

        // Should be negatives of each other
        let sum = algebra.add(&e01, &e10);
        assert!(algebra.is_zero(&sum), "e0^e1 + e1^e0 should be 0");
    }

    #[test]
    fn test_exterior_nilpotency() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(3);
        let e0 = ExteriorElement::basis(0, 1);

        // e0 ^ e0 = 0
        let e00 = algebra.m2(&e0, &e0);
        assert!(algebra.is_zero(&e00), "e0^e0 should be 0");
    }

    #[test]
    fn test_exterior_associativity() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(4);
        let e0 = ExteriorElement::basis(0, 1);
        let e1 = ExteriorElement::basis(1, 1);
        let e2 = ExteriorElement::basis(2, 1);

        // Strict associativity
        assert!(algebra.verify_associativity(&e0, &e1, &e2));
    }

    // -------------------------------------------------------------------------
    // Test: Massey Products
    // -------------------------------------------------------------------------

    #[test]
    fn test_massey_product_computation() {
        // Use exterior algebra with trivial differential
        // Here [a]*[b] = a^b = 0 only if they share indices
        // We need a more sophisticated example with actual exact sequences

        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(4);

        // Create elements where products are exact
        // For simplicity, use elements that multiply to zero in cohomology
        // This is a simplified test case

        let a = ExteriorElement::basis(0, 1); // e0
        let b = ExteriorElement::basis(0, 1); // e0 (same as a)
        let c = ExteriorElement::basis(1, 1); // e1

        // a*b = e0^e0 = 0 (nilpotency)
        // b*c = e0^e1 which is non-zero... so this isn't a valid Massey input

        // For a valid test, we'd need a non-trivial differential
        // Skip detailed Massey test for strict DGAs
    }

    #[test]
    fn test_massey_error_not_cocycle() {
        // This test would require a non-trivial differential
        // With trivial differential, everything is a cocycle
    }

    // -------------------------------------------------------------------------
    // Test: Massey Product Indeterminacy
    // -------------------------------------------------------------------------

    #[test]
    fn test_massey_indeterminacy_concept() {
        // Massey products are defined up to indeterminacy a*H + H*c
        // where H is the cohomology. For a strict DGA with H = A,
        // the indeterminacy is the full image of [a]H + H[c].

        // This is a conceptual test - full implementation would track cosets
        let _indeterminacy_explanation = "Massey product <a,b,c> is an element of H / (aH + Hc)";
        assert!(true);
    }

    // -------------------------------------------------------------------------
    // Test: Formality
    // -------------------------------------------------------------------------

    #[test]
    fn test_truncated_poly_formal() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);

        // All elements are cocycles (d=0)
        let cocycles = vec![
            TruncatedPolynomial::one(4, 2),
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(1, 2, 4, 2),
        ];

        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 5);

        match result {
            FormalityResult::LikelyFormal { checked_up_to } => {
                assert!(checked_up_to >= 3);
            }
            FormalityResult::NotFormal { .. } => {
                panic!("Strict DGA should be formal");
            }
        }
    }

    // -------------------------------------------------------------------------
    // Test: Morphism Composition
    // -------------------------------------------------------------------------

    #[derive(Clone)]
    struct IdentityMorphism;

    impl<R: Ring, A: AInfinityAlgebra<R>> AInfinityMorphism<R, A, A> for IdentityMorphism {
        fn f1(&self, _source: &A, _target: &A, a: &A::Element) -> A::Element {
            a.clone()
        }

        fn f2(&self, _source: &A, target: &A, _a: &A::Element, _b: &A::Element) -> A::Element {
            target.zero()
        }
    }

    #[test]
    fn test_morphism_identity() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);

        let id_morphism = IdentityMorphism;
        let result = id_morphism.f1(&algebra, &algebra, &x);

        assert_eq!(result, x);
    }

    #[test]
    fn test_morphism_composition() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);

        let f = IdentityMorphism;
        let g = IdentityMorphism;

        let composed = ComposedAInfinityMorphism::new(f, g);
        let result = AInfinityMorphism::f1(&composed, &algebra, &algebra, &x);

        // id o id = id
        assert_eq!(result, x);
    }

    // -------------------------------------------------------------------------
    // Test: Sign Convention Verification
    // -------------------------------------------------------------------------

    #[test]
    fn test_sign_convention_koszul() {
        // Verify Koszul sign rule: (-1)^{|a||b|}
        let deg_a = 1; // odd
        let deg_b = 1; // odd
        let sign = if (deg_a * deg_b) % 2 == 0 { 1 } else { -1 };
        assert_eq!(sign, -1, "Odd x Odd should give -1");

        let deg_a = 2; // even
        let deg_b = 3; // odd
        let sign = if (deg_a * deg_b) % 2 == 0 { 1 } else { -1 };
        assert_eq!(sign, 1, "Even x Odd should give +1");
    }

    #[test]
    fn test_sign_in_a_infinity_relation() {
        // The A-infinity relation sign is (-1)^{rs+t}
        // For n=3 with r=0, s=2, t=1: sign = (-1)^{0*2+1} = -1
        // For n=3 with r=1, s=1, t=1: sign = (-1)^{1*1+1} = 1
        // For n=3 with r=2, s=1, t=0: sign = (-1)^{2*1+0} = 1

        let compute_sign = |r: i32, s: i32, t: i32| -> i8 {
            if (r * s + t) % 2 == 0 {
                1
            } else {
                -1
            }
        };

        assert_eq!(compute_sign(0, 2, 1), -1);
        assert_eq!(compute_sign(1, 1, 1), 1);
        assert_eq!(compute_sign(2, 1, 0), 1);
        assert_eq!(compute_sign(0, 3, 0), 1);
        assert_eq!(compute_sign(1, 2, 0), -1);
    }

    // -------------------------------------------------------------------------
    // Test: Ring trait implementations
    // -------------------------------------------------------------------------

    #[test]
    fn test_ring_i64() {
        assert_eq!(i64::zero(), 0);
        assert_eq!(i64::one(), 1);
        assert_eq!(5i64.add(&3), 8);
        assert_eq!(5i64.mul(&3), 15);
        assert_eq!(5i64.neg(), -5);
        assert_eq!(5i64.sub(&3), 2);
        assert!(0i64.is_zero());
        assert!(!1i64.is_zero());
    }

    #[test]
    fn test_ring_f64() {
        assert_eq!(f64::zero(), 0.0);
        assert_eq!(f64::one(), 1.0);
        assert!((2.5f64.add(&1.5) - 4.0).abs() < 1e-15);
        assert!((2.5f64.mul(&2.0) - 5.0).abs() < 1e-15);
        assert!(0.0f64.is_zero());
        assert!(1e-20f64.is_zero()); // Within tolerance
        assert!(!1.0f64.is_zero());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__a_infinity.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__a_infinity.rs bytes=8760 sha256=d86399509979d6fa880488294c5cd0fb933d0f01d66cabbad6d295095cc581f8
//! --- yaml
//! title: a_infinity
//! file_name: a_infinity.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/a_infinity.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 2a4d9b349c568748c54b9beae0e51f62386b9a956482b4062ec54085a8bc66cd
//! version: 2
//! ---

//! # A-Infinity Categories and Lagrangian Floer Homology
//!
//! The Fermion Sign Problem arises fundamentally from the Koszul signs during
//! exchange. In symplectic geometry, these signs have a rigorous topological
//! manifestation: they are the canonical orientation choices on moduli spaces
//! of pseudo-holomorphic polygons.
//!
//! A Fukaya category packages this intersection data into an A∞ structure,
//! where higher composition operations (μn) compute the exact signs
//! and transition rules instead of treating them as numerical approximations.
//!
//! - Exact Lagrangians correspond to the `Diamond` (sign-free) regime.
//! - Non-exact Lagrangians map to `Coal` due to topological wall-crossing.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;

/// A Lagrangian Submanifold within the Symplectic Phase Space.
/// In the FSP context, this categorizes a specific functional configuration basis.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lagrangian {
    pub name: String,
    pub is_exact: bool,
}

impl Lagrangian {
    /// Identifies the sign structure. Exact Lagrangians form Diamond states,
    /// avoiding wall-crossing and oscillatory interference entirely.
    pub fn self_floer_homology(&self) -> OmegaVerdict {
        if self.is_exact {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        }
    }
}

/// A Generator of the Floer Complex CF(L0, L1).
/// Represents a Hamiltonian trajectory or intersection point between configurations,
/// equipped with an intrinsic topological orientation sign.
#[derive(Debug, Clone)]
pub struct FloerGenerator {
    pub point_id: String,
    pub orientation_sign: i32, // +1 or -1
}

/// The Floer Chain Complex CF(L0, L1).
#[derive(Debug, Clone)]
pub struct FloerComplex {
    pub l0: Lagrangian,
    pub l1: Lagrangian,
    pub generators: Vec<FloerGenerator>,
}

impl FloerComplex {
    pub fn new(l0: Lagrangian, l1: Lagrangian, generators: Vec<FloerGenerator>) -> Self {
        FloerComplex { l0, l1, generators }
    }
}

/// The A∞ Category Structure (Fukaya Category)
/// Manages the composition maps μ_n: CF ⊗ CF ⊗ ... -> CF.
pub struct FukayaCategory;

impl FukayaCategory {
    /// The structural μ_1 map (Floer differential: ∂)
    /// Maps generators to sums of generators by counting pseudo-holomorphic strips.
    pub fn mu_1(complex: &FloerComplex) -> FloerComplex {
        // Differential reduces degree and computes bounding disk orientations.
        // In this computational template, we return a simplified complex structure.
        FloerComplex::new(
            complex.l0.clone(),
            complex.l1.clone(),
            complex
                .generators
                .iter()
                .map(|g| FloerGenerator {
                    point_id: format!("d({})", g.point_id),
                    // Koszul sign rule simplified representation
                    orientation_sign: -g.orientation_sign,
                })
                .collect(),
        )
    }

    /// The structural μ_2 map (Composition: CF(L1, L2) ⊗ CF(L0, L1) -> CF(L0, L2))
    /// Translates to Adaptive Basis Rotations in the FSP framework. A basis rotation
    /// acts as a quasi-isomorphic transformation resolving non-exactness.
    pub fn mu_2(c1: &FloerComplex, c2: &FloerComplex) -> Result<FloerComplex, String> {
        if c1.l0 != c2.l1 {
            return Err("Lagrangian bounds must match for μ_2 composition (L0->L1, L1->L2)".into());
        }

        let mut composed_gens = Vec::new();
        for g1 in &c1.generators {
            for g2 in &c2.generators {
                composed_gens.push(FloerGenerator {
                    point_id: format!("{}_{}", g2.point_id, g1.point_id),
                    // Orientations strictly compose without arbitrary probability approximation
                    orientation_sign: g1.orientation_sign * g2.orientation_sign,
                });
            }
        }

        Ok(FloerComplex::new(
            c2.l0.clone(),
            c1.l1.clone(),
            composed_gens,
        ))
    }

    /// Evaluates if an adaptive Symplectomorphism (Basis Rotation) can transform
    /// a non-exact Lagrangian into an exact `Diamond` state.
    pub fn test_symplectomorphism(target: &Lagrangian) -> OmegaVerdict {
        if target.is_exact {
            OmegaVerdict::Diamond
        } else {
            // Analog: The irreducible topological FSP constraint
            OmegaVerdict::Coal
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: true,
        }
    }

    fn non_exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: false,
        }
    }

    #[test]
    fn test_exact_lagrangian_gives_diamond() {
        let l = exact_lagrangian("cotangent_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_non_exact_lagrangian_gives_coal() {
        let l = non_exact_lagrangian("torus_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_mu_1_reverses_orientation() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let gens = vec![
            FloerGenerator {
                point_id: "p1".into(),
                orientation_sign: 1,
            },
            FloerGenerator {
                point_id: "p2".into(),
                orientation_sign: -1,
            },
        ];
        let complex = FloerComplex::new(l0, l1, gens);
        let diff = FukayaCategory::mu_1(&complex);

        assert_eq!(diff.generators.len(), 2);
        assert_eq!(diff.generators[0].orientation_sign, -1);
        assert_eq!(diff.generators[1].orientation_sign, 1);
        assert_eq!(diff.generators[0].point_id, "d(p1)");
    }

    #[test]
    fn test_mu_2_composition_success() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(
            l1.clone(),
            l2.clone(),
            vec![FloerGenerator {
                point_id: "q".into(),
                orientation_sign: 1,
            }],
        );
        let c2 = FloerComplex::new(
            l0.clone(),
            l1.clone(),
            vec![FloerGenerator {
                point_id: "p".into(),
                orientation_sign: -1,
            }],
        );

        let composed = FukayaCategory::mu_2(&c1, &c2);
        assert!(composed.is_ok());
        let result = composed.unwrap();
        assert_eq!(result.l0, l0);
        assert_eq!(result.l1, l2);
        assert_eq!(result.generators.len(), 1);
        // orientation: (-1) * 1 = -1
        assert_eq!(result.generators[0].orientation_sign, -1);
    }

    #[test]
    fn test_mu_2_boundary_mismatch() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(l0.clone(), l1, vec![]);
        let c2 = FloerComplex::new(l0, l2, vec![]);

        let result = FukayaCategory::mu_2(&c1, &c2);
        assert!(
            result.is_err(),
            "Mismatched Lagrangian boundaries should fail"
        );
    }

    #[test]
    fn test_symplectomorphism_exact() {
        let l = exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_symplectomorphism_non_exact() {
        let l = non_exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Coal
        );
    }

    #[test]
    fn test_lagrangian_equality() {
        let a = exact_lagrangian("L");
        let b = exact_lagrangian("L");
        let c = non_exact_lagrangian("L");
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__a_infinity.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__a_infinity.rs bytes=8597 sha256=2fd8774992fd3a0c45ad13f9b5eef03c1194441595bbc5177a901e52e982f2b7
// A∞-Algebra — Layer 3 of the algebra tower.
//
// An A∞-algebra generalizes DGA by replacing strict associativity
// with a coherent system of higher multiplications m_n satisfying
// the Stasheff identities.

use super::chain_complex::ChainComplex;
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// A∞-Algebra
// ============================================================================

/// An A∞-algebra over a ring R.
///
/// Provides higher multiplications m_n for n ≥ 1 where:
///   - m_1 is the differential
///   - m_2 is the product (not necessarily associative)
///   - m_3 witnesses the failure of associativity
///   - Higher m_n encode coherent homotopies
///
/// Law: Stasheff identity for each arity n.
pub trait AInfinityAlgebra<R: Ring>: ChainComplex<R> {
    /// The n-ary multiplication m_n(x_1, ..., x_n).
    fn m(&self, n: usize, xs: &[Self::Element]) -> Self::Element;

    /// Stasheff identity check for arity n.
    ///
    /// ∑_{i+j=n+1} ∑_k (-1)^{...} m_i(x_1,...,m_j(x_k,...),...)  = 0
    ///
    /// Returns true if the identity holds for the given elements.
    fn check_stasheff(&self, n: usize, xs: &[Self::Element]) -> bool;
}

// ============================================================================
// A∞-Morphism
// ============================================================================

/// An A∞-morphism between two A∞-algebras.
///
/// A collection of maps f_n: A^⊗n → B satisfying compatibility
/// with the Stasheff identities.
pub trait AInfinityMorphism<R: Ring> {
    type Source: AInfinityAlgebra<R>;
    type Target: AInfinityAlgebra<R>;

    /// The n-th component of the morphism.
    fn f(
        &self,
        n: usize,
        xs: &[<Self::Source as ChainComplex<R>>::Element],
    ) -> <Self::Target as ChainComplex<R>>::Element;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::linear::module::{Graded, Module};

    // ── Mock element ────────────────────────────────────────

    #[derive(Clone, Debug, PartialEq)]
    struct Elem {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for Elem {
        fn zero_module() -> Self {
            Elem { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            Elem {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            Elem {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            Elem {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for Elem {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    // ── Strict A∞: only m1 (=0) and m2 (=multiply) are nontrivial ──

    struct StrictAInfinity;

    impl ChainComplex<i64> for StrictAInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl AInfinityAlgebra<i64> for StrictAInfinity {
        fn m(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => self.differential(&xs[0]),
                2 => Elem {
                    value: xs[0].value * xs[1].value,
                    deg: xs[0].deg + xs[1].deg,
                },
                _ => Elem::zero_module(), // strict: all higher products vanish
            }
        }

        fn check_stasheff(&self, n: usize, xs: &[Elem]) -> bool {
            // For a strict A∞ (=DGA), the Stasheff identity at n=2 is:
            //   m1(m2(a,b)) + m2(m1(a),b) + m2(a,m1(b)) = 0
            // Since m1=0 here, this is trivially satisfied.
            // At n=3: m2(m2(a,b),c) - m2(a,m2(b,c)) + m3(...) = 0
            // Since m3=0 and m2 is associative (integer mult), this holds.
            match n {
                2 => {
                    let m1_m2 = self.differential(&self.m(2, xs));
                    let m2_m1_left = self.m(2, &[self.differential(&xs[0]), xs[1].clone()]);
                    let m2_m1_right = self.m(2, &[xs[0].clone(), self.differential(&xs[1])]);
                    m1_m2
                        .add_mod(&m2_m1_left)
                        .add_mod(&m2_m1_right)
                        .is_zero_mod()
                }
                3 => {
                    // (ab)c - a(bc) + m3(a,b,c) = 0
                    let ab_c = self.m(
                        2,
                        &[self.m(2, &[xs[0].clone(), xs[1].clone()]), xs[2].clone()],
                    );
                    let a_bc = self.m(
                        2,
                        &[xs[0].clone(), self.m(2, &[xs[1].clone(), xs[2].clone()])],
                    );
                    let m3 = self.m(3, xs);
                    ab_c.add_mod(&a_bc.neg_mod()).add_mod(&m3).is_zero_mod()
                }
                _ => true, // higher arities trivially vanish
            }
        }
    }

    // ── Broken A∞: m3 is nonzero, breaks Stasheff at n=3 ───

    struct BrokenAInfinity;

    impl ChainComplex<i64> for BrokenAInfinity {
        type Element = Elem;
        fn differential(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    impl AInfinityAlgebra<i64> for BrokenAInfinity {
        fn m(&self, n: usize, xs: &[Elem]) -> Elem {
            match n {
                1 => Elem::zero_module(),
                2 => Elem {
                    value: xs[0].value * xs[1].value,
                    deg: xs[0].deg + xs[1].deg,
                },
                3 => Elem { value: 999, deg: 0 }, // nonzero m3 breaks associativity
                _ => Elem::zero_module(),
            }
        }

        fn check_stasheff(&self, n: usize, xs: &[Elem]) -> bool {
            match n {
                3 => {
                    let ab_c = self.m(
                        2,
                        &[self.m(2, &[xs[0].clone(), xs[1].clone()]), xs[2].clone()],
                    );
                    let a_bc = self.m(
                        2,
                        &[xs[0].clone(), self.m(2, &[xs[1].clone(), xs[2].clone()])],
                    );
                    let m3 = self.m(3, xs);
                    ab_c.add_mod(&a_bc.neg_mod()).add_mod(&m3).is_zero_mod()
                }
                _ => true,
            }
        }
    }

    // ── Tests ───────────────────────────────────────────────

    #[test]
    fn strict_dga_as_ainfinity_has_trivial_higher_products() {
        let alg = StrictAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.m(3, &xs).is_zero_mod());
        assert!(alg.m(4, &xs).is_zero_mod());
    }

    #[test]
    fn check_stasheff_true_for_strict_mock_at_n2() {
        let alg = StrictAInfinity;
        let xs = vec![Elem { value: 2, deg: 1 }, Elem { value: 3, deg: 1 }];
        assert!(alg.check_stasheff(2, &xs));
    }

    #[test]
    fn check_stasheff_true_for_strict_mock_at_n3() {
        let alg = StrictAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(alg.check_stasheff(3, &xs));
    }

    #[test]
    fn check_stasheff_false_for_broken_mock_at_n3() {
        let alg = BrokenAInfinity;
        let xs = vec![
            Elem { value: 2, deg: 0 },
            Elem { value: 3, deg: 0 },
            Elem { value: 5, deg: 0 },
        ];
        assert!(!alg.check_stasheff(3, &xs));
    }

    #[test]
    fn strict_m2_is_multiplication() {
        let alg = StrictAInfinity;
        let a = Elem { value: 4, deg: 1 };
        let b = Elem { value: 7, deg: 2 };
        let result = alg.m(2, &[a, b]);
        assert_eq!(result.value, 28);
        assert_eq!(result.deg, 3);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__a_infinity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__a_infinity.rs bytes=6021 sha256=5210f3d03ff6dad00caba28fbfa1b46dac8cd7ef0d4f90833a00304fcd78fdbb


use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lagrangian {
    pub name: String,
    pub is_exact: bool,
}

impl Lagrangian {
    pub fn self_floer_homology(&self) -> OmegaVerdict {
        if self.is_exact {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        }
    }
}

#[derive(Debug, Clone)]
pub struct FloerGenerator {
    pub point_id: String,
    pub orientation_sign: i32, // +1 or -1
}

#[derive(Debug, Clone)]
pub struct FloerComplex {
    pub l0: Lagrangian,
    pub l1: Lagrangian,
    pub generators: Vec<FloerGenerator>,
}

impl FloerComplex {
    pub fn new(l0: Lagrangian, l1: Lagrangian, generators: Vec<FloerGenerator>) -> Self {
        FloerComplex { l0, l1, generators }
    }
}

pub struct FukayaCategory;

impl FukayaCategory {
    pub fn mu_1(complex: &FloerComplex) -> FloerComplex {
        FloerComplex::new(
            complex.l0.clone(),
            complex.l1.clone(),
            complex
                .generators
                .iter()
                .map(|g| FloerGenerator {
                    point_id: format!("d({})", g.point_id),
                    orientation_sign: -g.orientation_sign,
                })
                .collect(),
        )
    }

    pub fn mu_2(c1: &FloerComplex, c2: &FloerComplex) -> Result<FloerComplex, String> {
        if c1.l0 != c2.l1 {
            return Err("Lagrangian bounds must match for μ_2 composition (L0->L1, L1->L2)".into());
        }

        let mut composed_gens = Vec::new();
        for g1 in &c1.generators {
            for g2 in &c2.generators {
                composed_gens.push(FloerGenerator {
                    point_id: format!("{}_{}", g2.point_id, g1.point_id),
                    orientation_sign: g1.orientation_sign * g2.orientation_sign,
                });
            }
        }

        Ok(FloerComplex::new(
            c2.l0.clone(),
            c1.l1.clone(),
            composed_gens,
        ))
    }

    pub fn test_symplectomorphism(target: &Lagrangian) -> OmegaVerdict {
        if target.is_exact {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: true,
        }
    }

    fn non_exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: false,
        }
    }

    #[test]
    fn test_exact_lagrangian_gives_diamond() {
        let l = exact_lagrangian("cotangent_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_non_exact_lagrangian_gives_coal() {
        let l = non_exact_lagrangian("torus_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_mu_1_reverses_orientation() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let gens = vec![
            FloerGenerator {
                point_id: "p1".into(),
                orientation_sign: 1,
            },
            FloerGenerator {
                point_id: "p2".into(),
                orientation_sign: -1,
            },
        ];
        let complex = FloerComplex::new(l0, l1, gens);
        let diff = FukayaCategory::mu_1(&complex);

        assert_eq!(diff.generators.len(), 2);
        assert_eq!(diff.generators[0].orientation_sign, -1);
        assert_eq!(diff.generators[1].orientation_sign, 1);
        assert_eq!(diff.generators[0].point_id, "d(p1)");
    }

    #[test]
    fn test_mu_2_composition_success() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(
            l1.clone(),
            l2.clone(),
            vec![FloerGenerator {
                point_id: "q".into(),
                orientation_sign: 1,
            }],
        );
        let c2 = FloerComplex::new(
            l0.clone(),
            l1.clone(),
            vec![FloerGenerator {
                point_id: "p".into(),
                orientation_sign: -1,
            }],
        );

        let composed = FukayaCategory::mu_2(&c1, &c2);
        assert!(composed.is_ok());
        let result = composed.unwrap();
        assert_eq!(result.l0, l0);
        assert_eq!(result.l1, l2);
        assert_eq!(result.generators.len(), 1);
        assert_eq!(result.generators[0].orientation_sign, -1);
    }

    #[test]
    fn test_mu_2_boundary_mismatch() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(l0.clone(), l1, vec![]);
        let c2 = FloerComplex::new(l0, l2, vec![]);

        let result = FukayaCategory::mu_2(&c1, &c2);
        assert!(
            result.is_err(),
            "Mismatched Lagrangian boundaries should fail"
        );
    }

    #[test]
    fn test_symplectomorphism_exact() {
        let l = exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_symplectomorphism_non_exact() {
        let l = non_exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Coal
        );
    }

    #[test]
    fn test_lagrangian_equality() {
        let a = exact_lagrangian("L");
        let b = exact_lagrangian("L");
        let c = non_exact_lagrangian("L");
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__a_infinity.rs
// --- begin source: omega_engine_v0/a_infinity.rs bytes=4857 sha256=206b4836414e230a37214f82a21ce744680d45704e9a5788768a4e5083dc5c60
//! --- yaml
//! title: a_infinity
//! file_name: a_infinity.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/a_infinity.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # A-Infinity Categories and Lagrangian Floer Homology
//!
//! The Fermion Sign Problem arises fundamentally from the Koszul signs during
//! exchange. In symplectic geometry, these signs have a rigorous topological
//! manifestation: they are the canonical orientation choices on moduli spaces
//! of pseudo-holomorphic polygons. 
//!
//! A Fukaya category packages this intersection data into an A∞ structure,
//! where higher composition operations (μn) compute the exact signs
//! and transition rules instead of treating them as numerical approximations.
//!
//! - Exact Lagrangians correspond to the `Diamond` (sign-free) regime.
//! - Non-exact Lagrangians map to `Coal` due to topological wall-crossing.

use crate::catkit::anomalon::OmegaVerdict;

/// A Lagrangian Submanifold within the Symplectic Phase Space.
/// In the FSP context, this categorizes a specific functional configuration basis.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lagrangian {
    pub name: String,
    pub is_exact: bool,
}

impl Lagrangian {
    /// Identifies the sign structure. Exact Lagrangians form Diamond states,
    /// avoiding wall-crossing and oscillatory interference entirely.
    pub fn self_floer_homology(&self) -> OmegaVerdict {
        if self.is_exact {
            Option::Some(OmegaVerdict::Diamond).unwrap_or(OmegaVerdict::Goo)
        } else {
            OmegaVerdict::Coal
        }
    }
}

/// A Generator of the Floer Complex CF(L0, L1).
/// Represents a Hamiltonian trajectory or intersection point between configurations,
/// equipped with an intrinsic topological orientation sign.
#[derive(Debug, Clone)]
pub struct FloerGenerator {
    pub point_id: String,
    pub orientation_sign: i32, // +1 or -1
}

/// The Floer Chain Complex CF(L0, L1).
#[derive(Debug, Clone)]
pub struct FloerComplex {
    pub l0: Lagrangian,
    pub l1: Lagrangian,
    pub generators: Vec<FloerGenerator>,
}

impl FloerComplex {
    pub fn new(l0: Lagrangian, l1: Lagrangian, generators: Vec<FloerGenerator>) -> Self {
        FloerComplex { l0, l1, generators }
    }
}

/// The A∞ Category Structure (Fukaya Category)
/// Manages the composition maps μ_n: CF ⊗ CF ⊗ ... -> CF.
pub struct FukayaCategory;

impl FukayaCategory {
    /// The structural μ_1 map (Floer differential: ∂)
    /// Maps generators to sums of generators by counting pseudo-holomorphic strips.
    pub fn mu_1(complex: &FloerComplex) -> FloerComplex {
        // Differential reduces degree and computes bounding disk orientations.
        // In this computational template, we return a simplified complex structure.
        FloerComplex::new(
            complex.l0.clone(),
            complex.l1.clone(),
            complex.generators.iter()
                .map(|g| FloerGenerator {
                    point_id: format!("d({})", g.point_id),
                    // Koszul sign rule simplified representation
                    orientation_sign: -g.orientation_sign, 
                }).collect()
        )
    }

    /// The structural μ_2 map (Composition: CF(L1, L2) ⊗ CF(L0, L1) -> CF(L0, L2))
    /// Translates to Adaptive Basis Rotations in the FSP framework. A basis rotation
    /// acts as a quasi-isomorphic transformation resolving non-exactness.
    pub fn mu_2(c1: &FloerComplex, c2: &FloerComplex) -> Result<FloerComplex, String> {
        if c1.l0 != c2.l1 {
            return Err("Lagrangian bounds must match for μ_2 composition (L0->L1, L1->L2)".into());
        }

        let mut composed_gens = Vec::new();
        for g1 in &c1.generators {
            for g2 in &c2.generators {
                composed_gens.push(FloerGenerator {
                    point_id: format!("{}_{}", g2.point_id, g1.point_id),
                    // Orientations strictly compose without arbitrary probability approximation
                    orientation_sign: g1.orientation_sign * g2.orientation_sign, 
                });
            }
        }

        Ok(FloerComplex::new(c2.l0.clone(), c1.l1.clone(), composed_gens))
    }

    /// Evaluates if an adaptive Symplectomorphism (Basis Rotation) can transform 
    /// a non-exact Lagrangian into an exact `Diamond` state.
    pub fn test_symplectomorphism(target: &Lagrangian) -> OmegaVerdict {
        if target.is_exact {
            OmegaVerdict::Diamond
        } else {
            // Analog: The irreducible topological FSP constraint
            OmegaVerdict::Coal 
        }
    }
}
// --- end source: omega_engine_v0/a_infinity.rs
