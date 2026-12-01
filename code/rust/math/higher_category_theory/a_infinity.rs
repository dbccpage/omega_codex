use engine_kernel::parity::Parity;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;
use std::marker::PhantomData;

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
        grade_parity(self.degree)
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

#[inline]
const fn grade_parity(degree: i32) -> Parity {
    Parity::from_degree(degree as isize)
}

#[inline]
const fn usize_parity(value: usize) -> Parity {
    if (value & 1) == 0 {
        Parity::Even
    } else {
        Parity::Odd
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
        let sign = if grade_parity(self.degree(a)).is_odd() {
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
    intermediate: B,
    _phantom: PhantomData<(R, A, C)>,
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
    /// Construct a composite morphism `g ∘ f: A -> C` with an explicit intermediate algebra `B`.
    pub fn with_intermediate(f: F, g: G, intermediate: B) -> Self {
        Self {
            f,
            g,
            intermediate,
            _phantom: PhantomData,
        }
    }

    /// Construct a composite morphism `g ∘ f: A -> C` using `B::default()` as the intermediate algebra.
    pub fn new(f: F, g: G) -> Self
    where
        B: Default,
    {
        Self::with_intermediate(f, g, B::default())
    }
}

fn apply_morphism_component<R, A, B, M>(
    morphism: &M,
    source: &A,
    target: &B,
    arity: usize,
    elements: &[A::Element],
) -> B::Element
where
    R: Ring,
    A: AInfinityAlgebra<R>,
    B: AInfinityAlgebra<R>,
    M: AInfinityMorphism<R, A, B>,
{
    match arity {
        1 => morphism.f1(source, target, &elements[0]),
        2 => morphism.f2(source, target, &elements[0], &elements[1]),
        _ => morphism.f_n(source, target, arity, elements),
    }
}

fn apply_algebra_operation<R: Ring, A: AInfinityAlgebra<R>>(
    algebra: &A,
    arity: usize,
    elements: &[A::Element],
) -> A::Element {
    match arity {
        1 => algebra.m1(&elements[0]),
        2 => algebra.m2(&elements[0], &elements[1]),
        3 => algebra.m3(&elements[0], &elements[1], &elements[2]),
        _ => algebra.m_n(arity, elements),
    }
}

fn composition_sign_parity<R: Ring, A: AInfinityAlgebra<R>>(
    source: &A,
    elements: &[A::Element],
    partition: &[usize],
) -> Parity {
    let r = partition.len();
    let mut block_parities = Vec::with_capacity(r);
    let mut offset = 0usize;
    for &len in partition {
        let block_p = elements[offset..offset + len]
            .iter()
            .fold(Parity::Even, |acc, e| acc + grade_parity(source.degree(e)));
        block_parities.push(block_p);
        offset += len;
    }

    let mut parity = Parity::Even;
    for u in 0..r {
        // (1 - i_u) is odd iff i_u is even.
        let one_minus_iu_odd = usize_parity(partition[u]).flip();
        let weight_u_odd = usize_parity(r - 1 - u);
        if weight_u_odd.is_odd() && one_minus_iu_odd.is_odd() {
            parity = parity.flip();
        }
        for v in (u + 1)..r {
            let one_minus_iv_odd = usize_parity(partition[v]).flip();
            if one_minus_iv_odd.is_odd() && block_parities[u].is_odd() {
                parity = parity.flip();
            }
        }
    }
    parity
}

fn for_each_composition<F>(remaining: usize, current: &mut Vec<usize>, visit: &mut F)
where
    F: FnMut(&[usize]),
{
    if remaining == 0 {
        visit(current);
        return;
    }
    for part in 1..=remaining {
        current.push(part);
        for_each_composition(remaining - part, current, visit);
        current.pop();
    }
}

impl<R, A, B, C, F, G> AInfinityMorphism<R, A, C> for ComposedAInfinityMorphism<R, A, B, C, F, G>
where
    R: Ring,
    A: AInfinityAlgebra<R>,
    B: AInfinityAlgebra<R>,
    C: AInfinityAlgebra<R>,
    F: AInfinityMorphism<R, A, B>,
    G: AInfinityMorphism<R, B, C>,
{
    fn f1(&self, source: &A, target: &C, a: &A::Element) -> C::Element {
        let b_elem = self.f.f1(source, &self.intermediate, a);
        self.g.f1(&self.intermediate, target, &b_elem)
    }

    fn f2(&self, source: &A, target: &C, a: &A::Element, b: &A::Element) -> C::Element {
        let f2_ab = self.f.f2(source, &self.intermediate, a, b);
        let f1_a = self.f.f1(source, &self.intermediate, a);
        let f1_b = self.f.f1(source, &self.intermediate, b);

        let term1 = self.g.f1(&self.intermediate, target, &f2_ab);
        let term2 = self.g.f2(&self.intermediate, target, &f1_a, &f1_b);

        target.add(&term1, &term2)
    }

    fn f_n(&self, source: &A, target: &C, n: usize, elements: &[A::Element]) -> C::Element {
        if n == 0 || elements.len() != n {
            return target.zero();
        }
        if n == 1 {
            return self.f1(source, target, &elements[0]);
        }
        if n == 2 {
            return self.f2(source, target, &elements[0], &elements[1]);
        }

        let mut acc = target.zero();
        let mut partition = Vec::with_capacity(n);
        for_each_composition(n, &mut partition, &mut |parts| {
            let mut y_args = Vec::with_capacity(parts.len());
            let mut offset = 0usize;
            for &i_u in parts {
                let slice = &elements[offset..offset + i_u];
                y_args.push(apply_morphism_component(
                    &self.f,
                    source,
                    &self.intermediate,
                    i_u,
                    slice,
                ));
                offset += i_u;
            }
            let raw_term = apply_morphism_component(
                &self.g,
                &self.intermediate,
                target,
                parts.len(),
                &y_args,
            );
            let signed_term = if composition_sign_parity(source, elements, parts).is_odd() {
                target.neg(&raw_term)
            } else {
                raw_term
            };
            acc = target.add(&acc, &signed_term);
        });
        acc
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
        let sign = if grade_parity(algebra.degree(a)).flip().is_odd() {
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

const MAX_FORMALITY_TUPLES_PER_ARITY: usize = 4096;
const MAX_FORMALITY_TOTAL_TUPLES: usize = 6000;
const MAX_FORMALITY_ARITY: usize = 64;

impl<R: Ring, A: AInfinityAlgebra<R>> FormalityChecker<R, A> {
    fn evaluate_arity_tuples(
        algebra: &A,
        cocycles: &[A::Element],
        arity: usize,
        budget: usize,
    ) -> Result<usize, FormalityResult> {
        let len = cocycles.len();
        let total_tuples = u32::try_from(arity).ok().and_then(|exp| len.checked_pow(exp));
        if budget == 0 {
            return Err(FormalityResult::BudgetExceeded {
                arity,
                checked_tuples: 0,
                total_tuples,
            });
        }

        let mut indices = vec![0usize; arity];
        let mut checked = 0usize;
        let mut wrapped = false;

        loop {
            if checked >= budget {
                break;
            }
            checked += 1;

            let op_result = if arity == 3 {
                algebra.m3(
                    &cocycles[indices[0]],
                    &cocycles[indices[1]],
                    &cocycles[indices[2]],
                )
            } else {
                let elements: Vec<A::Element> =
                    indices.iter().map(|&idx| cocycles[idx].clone()).collect();
                algebra.m_n(arity, &elements)
            };

            if !algebra.is_zero(&op_result) {
                let witness = if arity == 3 {
                    format!(
                        "m_3 nonzero element on cocycle triple ({}, {}, {})",
                        indices[0], indices[1], indices[2]
                    )
                } else {
                    format!("m_{} nonzero element on cocycle tuple {:?}", arity, indices)
                };
                return Err(FormalityResult::NonzeroHigherOperation { arity, witness });
            }

            // Advance Cartesian odometer in lexicographic order.
            let mut pos = arity;
            while pos > 0 {
                pos -= 1;
                indices[pos] += 1;
                if indices[pos] < len {
                    break;
                }
                indices[pos] = 0;
                if pos == 0 {
                    wrapped = true;
                    break;
                }
            }
            if wrapped {
                break;
            }
        }

        if !wrapped || total_tuples.map_or(true, |tot| checked < tot) {
            return Err(FormalityResult::BudgetExceeded {
                arity,
                checked_tuples: checked,
                total_tuples,
            });
        }
        Ok(checked)
    }

    /// Observe whether higher multiplications `m_3 ..= m_{max_n}` evaluate to nonzero elements
    /// on the supplied cocycle slice.
    ///
    /// Note: Because [`AInfinityAlgebra`] does not expose a coboundary (`im m_1`) decision procedure,
    /// a nonzero return from `m_n` yields [`FormalityResult::NonzeroHigherOperation`] rather than
    /// certifying non-formality in cohomology `H*(A)`. Passing exhaustively only checks the finite
    /// supplied `cocycles` up to arity `max_n` within per-arity, total-work, and arity bounds.
    pub fn observe_higher_operations_on_samples(
        algebra: &A,
        cocycles: &[A::Element],
        max_n: usize,
    ) -> FormalityResult {
        if cocycles.is_empty() || max_n < 3 {
            return FormalityResult::VacuousInput {
                cocycle_count: cocycles.len(),
                max_n,
            };
        }

        let len = cocycles.len();
        if max_n > MAX_FORMALITY_ARITY {
            return FormalityResult::BudgetExceeded {
                arity: max_n,
                checked_tuples: 0,
                total_tuples: u32::try_from(max_n).ok().and_then(|exp| len.checked_pow(exp)),
            };
        }

        let mut total_checked = 0usize;
        for arity in 3..=max_n {
            let remaining_total = MAX_FORMALITY_TOTAL_TUPLES.saturating_sub(total_checked);
            let budget = MAX_FORMALITY_TUPLES_PER_ARITY.min(remaining_total);
            match Self::evaluate_arity_tuples(algebra, cocycles, arity, budget) {
                Ok(checked) => {
                    total_checked = total_checked.saturating_add(checked);
                }
                Err(early) => return early,
            }
        }

        FormalityResult::NoObstructionObserved {
            checked_up_to: max_n,
            checked_tuples: total_checked,
        }
    }

    /// Backward-compatible wrapper around [`FormalityChecker::observe_higher_operations_on_samples`].
    pub fn check_vanishing_on_cohomology(
        algebra: &A,
        cocycles: &[A::Element],
        max_n: usize,
    ) -> FormalityResult {
        Self::observe_higher_operations_on_samples(algebra, cocycles, max_n)
    }
}

/// Observation reported by [`FormalityChecker::observe_higher_operations_on_samples`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormalityResult {
    /// Every tuple at every arity `3..=checked_up_to` yielded `m_n(...) == 0`.
    NoObstructionObserved {
        checked_up_to: usize,
        checked_tuples: usize,
    },
    /// Input had zero cocycles or `max_n < 3`, so no higher multiplication tuples were evaluated.
    VacuousInput {
        cocycle_count: usize,
        max_n: usize,
    },
    /// A higher multiplication produced a nonzero element (coboundary membership `im m_1` not tested).
    NonzeroHigherOperation { arity: usize, witness: String },
    /// Per-arity tuple cap `MAX_FORMALITY_TUPLES_PER_ARITY` was hit before exhausting `arity`.
    BudgetExceeded {
        arity: usize,
        checked_tuples: usize,
        total_tuples: Option<usize>,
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
                other
                    .terms
                    .iter()
                    .filter_map(move |(k2, c2)| Self::wedge_term_pair(k1, c1, k2, c2))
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

    fn wedge_term_pair(k1: &[usize], c1: &R, k2: &[usize], c2: &R) -> Option<(Vec<usize>, R)> {
        // Check for overlap (would give zero)
        let has_overlap = k1.iter().any(|i| k2.binary_search(i).is_ok());
        if has_overlap {
            return None;
        }

        let (merged, swaps) = Self::loop_merge_and_swaps(k1, k2);

        let sign = if swaps % 2 == 0 {
            R::one()
        } else {
            R::one().neg()
        };
        let coeff = c1.mul(c2).mul(&sign);

        Some((merged, coeff))
    }

    fn loop_merge_and_swaps(k1: &[usize], k2: &[usize]) -> (Vec<usize>, usize) {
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
        let p_a = grade_parity(algebra.degree(a));
        let p_ab = p_a + grade_parity(algebra.degree(b));

        // Signs
        let sign_a = if p_a.is_odd() {
            R::one().neg()
        } else {
            R::one()
        };
        let sign_ab = if p_ab.is_odd() {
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

    /// Check the n-th A-infinity morphism relation for `morphism: source -> target`
    /// on `elements = [a_1, ..., a_n]` (returns `false` if `elements` is empty).
    pub fn check_morphism_relations<B: AInfinityAlgebra<R>, M: AInfinityMorphism<R, A, B>>(
        source: &A,
        target: &B,
        morphism: &M,
        elements: &[A::Element],
    ) -> bool {
        let n = elements.len();
        if n == 0 {
            return false;
        }

        let mut lhs = target.zero();
        let mut partition = Vec::with_capacity(n);
        for_each_composition(n, &mut partition, &mut |parts| {
            let mut b_args = Vec::with_capacity(parts.len());
            let mut offset = 0usize;
            for &i_u in parts {
                let slice = &elements[offset..offset + i_u];
                b_args.push(apply_morphism_component(morphism, source, target, i_u, slice));
                offset += i_u;
            }
            let raw_term = apply_algebra_operation(target, parts.len(), &b_args);
            let signed_term = if composition_sign_parity(source, elements, parts).is_odd() {
                target.neg(&raw_term)
            } else {
                raw_term
            };
            lhs = target.add(&lhs, &signed_term);
        });

        let mut rhs = target.zero();
        for s in 1..=n {
            for r in 0..=(n - s) {
                let t = n - r - s;
                let prefix_parity = elements[..r]
                    .iter()
                    .fold(Parity::Even, |acc, e| acc + grade_parity(source.degree(e)));
                // exp = r + s*t + (2 - s)*prefix_deg ≡ r + (s mod 2)*(t + prefix_deg) (mod 2).
                let mut exp_parity = usize_parity(r);
                if usize_parity(s).is_odd() {
                    if usize_parity(t).is_odd() {
                        exp_parity = exp_parity.flip();
                    }
                    if prefix_parity.is_odd() {
                        exp_parity = exp_parity.flip();
                    }
                }
                let inner = apply_algebra_operation(source, s, &elements[r..(r + s)]);
                let mut f_args = Vec::with_capacity(r + 1 + t);
                f_args.extend_from_slice(&elements[..r]);
                f_args.push(inner);
                f_args.extend_from_slice(&elements[(r + s)..]);
                let raw_term =
                    apply_morphism_component(morphism, source, target, r + 1 + t, &f_args);
                let signed_term = if exp_parity.is_odd() {
                    target.neg(&raw_term)
                } else {
                    raw_term
                };
                rhs = target.add(&rhs, &signed_term);
            }
        }

        let diff = target.add(&lhs, &target.neg(&rhs));
        target.is_zero(&diff)
    }
}

// ============================================================================
// Tests
// ============================================================================

// Origin: code/rust/src/engine/engine_homotopy_type_theory/src/a_infinity.rs
// Claim: urn:omega:crates_rs:omega-homotopy-type-theory:a-infinity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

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
    // Test: Massey Products (Concrete Finite DGA with non-trivial differential)
    // -------------------------------------------------------------------------

    /// 14-basis finite DGA over `i64`:
    /// - deg 0: `1` (idx 0)
    /// - deg 1: `a` (1), `b` (2), `c` (3), `z` (4), `s` (5), `t` (6)
    /// - deg 2: `ab` (7), `bc` (8), `sc` (9), `at` (10), `zc` (11), `az` (12)
    /// - deg 3: `abc` (13)
    /// Differential `m_1`: `d(s) = ab`, `d(t) = bc`, `d(sc) = abc`, `d(at) = -abc`, all other basis = 0.
    /// Non-zero products of deg-1 elements: `a*b=ab`, `b*c=bc`, `s*c=sc`, `a*t=at`, `z*c=zc`, `a*z=az`.
    /// Non-zero products of deg-1 & deg-2: `ab*c = a*bc = abc`.
    #[derive(Debug, Clone, Default)]
    struct MasseyTestDga;

    #[derive(Debug, Clone, PartialEq)]
    struct MasseyTestElem([i64; 14]);

    impl MasseyTestDga {
        const UNIT: usize = 0;
        const A: usize = 1;
        const B: usize = 2;
        const C: usize = 3;
        const Z: usize = 4;
        const S: usize = 5;
        const T: usize = 6;
        const AB: usize = 7;
        const BC: usize = 8;
        const SC: usize = 9;
        const AT: usize = 10;
        const ZC: usize = 11;
        const AZ: usize = 12;
        const ABC: usize = 13;

        const DEGREES: [i32; 14] = [0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3];

        fn basis(idx: usize) -> MasseyTestElem {
            let mut v = [0; 14];
            v[idx] = 1;
            MasseyTestElem(v)
        }
    }

    impl AInfinityAlgebra<i64> for MasseyTestDga {
        type Element = MasseyTestElem;

        fn m1(&self, x: &Self::Element) -> Self::Element {
            let mut out = [0i64; 14];
            out[Self::AB] += x.0[Self::S];
            out[Self::BC] += x.0[Self::T];
            out[Self::ABC] += x.0[Self::SC];
            out[Self::ABC] -= x.0[Self::AT];
            MasseyTestElem(out)
        }

        fn m2(&self, x: &Self::Element, y: &Self::Element) -> Self::Element {
            let mut out = [0i64; 14];
            // Unit multiplication
            for i in 0..14 {
                out[i] += x.0[Self::UNIT] * y.0[i];
                if i != Self::UNIT {
                    out[i] += x.0[i] * y.0[Self::UNIT];
                }
            }
            // Deg 1 x Deg 1 -> Deg 2
            out[Self::AB] += x.0[Self::A] * y.0[Self::B];
            out[Self::BC] += x.0[Self::B] * y.0[Self::C];
            out[Self::SC] += x.0[Self::S] * y.0[Self::C];
            out[Self::AT] += x.0[Self::A] * y.0[Self::T];
            out[Self::ZC] += x.0[Self::Z] * y.0[Self::C];
            out[Self::AZ] += x.0[Self::A] * y.0[Self::Z];
            // Deg 2 x Deg 1 and Deg 1 x Deg 2 -> Deg 3
            out[Self::ABC] += x.0[Self::AB] * y.0[Self::C];
            out[Self::ABC] += x.0[Self::A] * y.0[Self::BC];
            MasseyTestElem(out)
        }

        fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
            self.zero()
        }

        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            self.zero()
        }

        fn zero(&self) -> Self::Element {
            MasseyTestElem([0; 14])
        }

        fn degree(&self, x: &Self::Element) -> i32 {
            // Returns highest non-zero component degree (homogeneous elements have exact degree).
            (0..14)
                .rev()
                .find(|&i| x.0[i] != 0)
                .map(|i| Self::DEGREES[i])
                .unwrap_or(0)
        }

        fn add(&self, x: &Self::Element, y: &Self::Element) -> Self::Element {
            let mut out = [0i64; 14];
            for i in 0..14 {
                out[i] = x.0[i] + y.0[i];
            }
            MasseyTestElem(out)
        }

        fn neg(&self, x: &Self::Element) -> Self::Element {
            let mut out = [0i64; 14];
            for i in 0..14 {
                out[i] = -x.0[i];
            }
            MasseyTestElem(out)
        }

        fn scale(&self, r: &i64, x: &Self::Element) -> Self::Element {
            let mut out = [0i64; 14];
            for i in 0..14 {
                out[i] = r * x.0[i];
            }
            MasseyTestElem(out)
        }

        fn is_zero(&self, x: &Self::Element) -> bool {
            x.0.iter().all(|&c| c == 0)
        }
    }

    impl StrictAInfinity<i64> for MasseyTestDga {}

    #[test]
    fn test_massey_test_dga_satisfies_dga_laws() {
        let alg = MasseyTestDga;
        for i in 0..14 {
            let ei = MasseyTestDga::basis(i);
            assert!(AInfinityRelationChecker::check_n1(&alg, &ei));
            for j in 0..14 {
                let ej = MasseyTestDga::basis(j);
                assert!(AInfinityRelationChecker::check_n2(&alg, &ei, &ej));
                for k in 0..14 {
                    let ek = MasseyTestDga::basis(k);
                    assert!(alg.verify_associativity(&ei, &ej, &ek));
                    assert!(AInfinityRelationChecker::check_n3(&alg, &ei, &ej, &ek));
                }
            }
        }
    }

    #[test]
    fn test_massey_product_computation() {
        let alg = MasseyTestDga;
        let a = MasseyTestDga::basis(MasseyTestDga::A);
        let b = MasseyTestDga::basis(MasseyTestDga::B);
        let c = MasseyTestDga::basis(MasseyTestDga::C);
        let s = MasseyTestDga::basis(MasseyTestDga::S);
        let t = MasseyTestDga::basis(MasseyTestDga::T);

        let massey = MasseyProductComputation::compute(&alg, &a, &b, &c, &s, &t)
            .expect("valid Massey triple must compute");

        // |a| = 1 => (-1)^{|a|+1} = +1, so <a, b, c> = sc + at
        let expected = alg.add(
            &MasseyTestDga::basis(MasseyTestDga::SC),
            &MasseyTestDga::basis(MasseyTestDga::AT),
        );
        assert_eq!(massey.representative, expected);
        // Representative must be a 2-cocycle (d(sc + at) = abc - abc = 0)
        assert!(alg.is_zero(&alg.m1(&massey.representative)));
        // Non-trivial in cohomology: not in im(d) = span{ab, bc, abc}
        assert_ne!(massey.representative.0[MasseyTestDga::SC], 0);
        assert_ne!(massey.representative.0[MasseyTestDga::AT], 0);
    }

    #[test]
    fn test_massey_error_not_cocycle_and_invalid_boundary() {
        let alg = MasseyTestDga;
        let a = MasseyTestDga::basis(MasseyTestDga::A);
        let b = MasseyTestDga::basis(MasseyTestDga::B);
        let c = MasseyTestDga::basis(MasseyTestDga::C);
        let s = MasseyTestDga::basis(MasseyTestDga::S);
        let t = MasseyTestDga::basis(MasseyTestDga::T);

        // Non-cocycle in each slot (d(s) = ab != 0)
        assert_eq!(
            MasseyProductComputation::compute(&alg, &s, &b, &c, &s, &t).unwrap_err(),
            MasseyError::NotCocycle("a".to_string())
        );
        assert_eq!(
            MasseyProductComputation::compute(&alg, &a, &s, &c, &s, &t).unwrap_err(),
            MasseyError::NotCocycle("b".to_string())
        );
        assert_eq!(
            MasseyProductComputation::compute(&alg, &a, &b, &s, &s, &t).unwrap_err(),
            MasseyError::NotCocycle("c".to_string())
        );

        // Wrong bounding cochain s (ds != a*b)
        assert_eq!(
            MasseyProductComputation::compute(&alg, &a, &b, &c, &t, &t).unwrap_err(),
            MasseyError::InvalidBoundary("ds != a*b".to_string())
        );
        // Wrong bounding cochain t (dt != b*c)
        assert_eq!(
            MasseyProductComputation::compute(&alg, &a, &b, &c, &s, &s).unwrap_err(),
            MasseyError::InvalidBoundary("dt != b*c".to_string())
        );
    }

    #[test]
    fn test_massey_indeterminacy_shift() {
        let alg = MasseyTestDga;
        let a = MasseyTestDga::basis(MasseyTestDga::A);
        let b = MasseyTestDga::basis(MasseyTestDga::B);
        let c = MasseyTestDga::basis(MasseyTestDga::C);
        let z = MasseyTestDga::basis(MasseyTestDga::Z);
        let s = MasseyTestDga::basis(MasseyTestDga::S);
        let t = MasseyTestDga::basis(MasseyTestDga::T);

        let base = MasseyProductComputation::compute(&alg, &a, &b, &c, &s, &t)
            .expect("base Massey product");

        // Shift s -> s' = s + z (dz = 0, so ds' = ab still holds)
        let s_shifted = alg.add(&s, &z);
        let shifted_left = MasseyProductComputation::compute(&alg, &a, &b, &c, &s_shifted, &t)
            .expect("shifted s' Massey product");
        let diff_left = alg.add(&shifted_left.representative, &alg.neg(&base.representative));
        assert_eq!(diff_left, MasseyTestDga::basis(MasseyTestDga::ZC));
        assert!(alg.is_zero(&alg.m1(&shifted_left.representative)));

        // Shift t -> t' = t + z (dz = 0, so dt' = bc still holds), shifts by (-1)^{|a|+1} a*z = az
        let t_shifted = alg.add(&t, &z);
        let shifted_right = MasseyProductComputation::compute(&alg, &a, &b, &c, &s, &t_shifted)
            .expect("shifted t' Massey product");
        let diff_right = alg.add(&shifted_right.representative, &alg.neg(&base.representative));
        assert_eq!(diff_right, MasseyTestDga::basis(MasseyTestDga::AZ));
        assert!(alg.is_zero(&alg.m1(&shifted_right.representative)));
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
            FormalityResult::NoObstructionObserved { checked_up_to, .. } => {
                assert!(checked_up_to >= 3);
            }
            other => {
                panic!("Strict DGA should yield NoObstructionObserved, got {:?}", other);
            }
        }
    }

    #[derive(Clone, Default)]
    struct CubicObstructionAlg;

    impl AInfinityAlgebra<i64> for CubicObstructionAlg {
        type Element = i64;

        fn m1(&self, _a: &i64) -> i64 {
            0
        }
        fn m2(&self, a: &i64, b: &i64) -> i64 {
            a * b
        }
        fn m3(&self, a: &i64, b: &i64, c: &i64) -> i64 {
            a * b * c
        }
        fn m_n(&self, _n: usize, _elements: &[i64]) -> i64 {
            0
        }
        fn zero(&self) -> i64 {
            0
        }
        fn degree(&self, _a: &i64) -> i32 {
            0
        }
        fn add(&self, a: &i64, b: &i64) -> i64 {
            a + b
        }
        fn neg(&self, a: &i64) -> i64 {
            -a
        }
        fn scale(&self, r: &i64, a: &i64) -> i64 {
            r * a
        }
        fn is_zero(&self, a: &i64) -> bool {
            *a == 0
        }
    }

    #[derive(Clone, Default)]
    struct QuarticObstructionAlg;

    impl AInfinityAlgebra<i64> for QuarticObstructionAlg {
        type Element = (i64, i64);

        fn m1(&self, _a: &(i64, i64)) -> (i64, i64) {
            (0, 0)
        }
        fn m2(&self, _a: &(i64, i64), _b: &(i64, i64)) -> (i64, i64) {
            (0, 0)
        }
        fn m3(&self, _a: &(i64, i64), _b: &(i64, i64), _c: &(i64, i64)) -> (i64, i64) {
            (0, 0)
        }
        fn m_n(&self, n: usize, elements: &[(i64, i64)]) -> (i64, i64) {
            if n == 4 && elements.len() == 4 {
                (
                    elements[0].0 * elements[1].0 * elements[2].1 * elements[3].1,
                    0,
                )
            } else {
                (0, 0)
            }
        }
        fn zero(&self) -> (i64, i64) {
            (0, 0)
        }
        fn degree(&self, _a: &(i64, i64)) -> i32 {
            0
        }
        fn add(&self, a: &(i64, i64), b: &(i64, i64)) -> (i64, i64) {
            (a.0 + b.0, a.1 + b.1)
        }
        fn neg(&self, a: &(i64, i64)) -> (i64, i64) {
            (-a.0, -a.1)
        }
        fn scale(&self, r: &i64, a: &(i64, i64)) -> (i64, i64) {
            (r * a.0, r * a.1)
        }
        fn is_zero(&self, a: &(i64, i64)) -> bool {
            *a == (0, 0)
        }
    }

    #[test]
    fn test_formality_single_cocycle_detects_m3_obstruction() {
        let alg = CubicObstructionAlg;
        let result = FormalityChecker::check_vanishing_on_cohomology(&alg, &[1], 3);
        assert!(matches!(
            result,
            FormalityResult::NonzeroHigherOperation { arity: 3, .. }
        ));
    }

    #[test]
    fn test_formality_two_cocycles_detects_m4_aabb_obstruction() {
        let alg = QuarticObstructionAlg;
        let cocycles = vec![(1, 0), (0, 1)];
        let result = FormalityChecker::check_vanishing_on_cohomology(&alg, &cocycles, 5);
        assert!(matches!(
            result,
            FormalityResult::NonzeroHigherOperation { arity: 4, .. }
        ));
    }

    #[test]
    fn test_formality_single_cocycle_formal_control() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let cocycles = vec![TruncatedPolynomial::monomial(1, 1, 4, 2)];
        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 5);
        assert_eq!(
            result,
            FormalityResult::NoObstructionObserved {
                checked_up_to: 5,
                checked_tuples: 3,
            }
        );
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

    #[derive(Clone)]
    struct NonDefaultPolyAlg(TruncatedPolynomialAlgebra<i64>);

    impl AInfinityAlgebra<i64> for NonDefaultPolyAlg {
        type Element = TruncatedPolynomial<i64>;

        fn m1(&self, a: &Self::Element) -> Self::Element {
            self.0.m1(a)
        }
        fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            self.0.m2(a, b)
        }
        fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element {
            self.0.m3(a, b, c)
        }
        fn m_n(&self, n: usize, elements: &[Self::Element]) -> Self::Element {
            self.0.m_n(n, elements)
        }
        fn zero(&self) -> Self::Element {
            self.0.zero()
        }
        fn degree(&self, a: &Self::Element) -> i32 {
            self.0.degree(a)
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            self.0.add(a, b)
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            self.0.neg(a)
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            self.0.scale(r, a)
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            self.0.is_zero(a)
        }
    }

    #[derive(Clone)]
    struct TargetProductMorphism;

    impl<A: AInfinityAlgebra<i64, Element = TruncatedPolynomial<i64>>, B: AInfinityAlgebra<i64, Element = TruncatedPolynomial<i64>>>
        AInfinityMorphism<i64, A, B> for TargetProductMorphism
    {
        fn f1(
            &self,
            _source: &A,
            target: &B,
            a: &TruncatedPolynomial<i64>,
        ) -> TruncatedPolynomial<i64> {
            // Uses target.m2 with target's truncation/degree parameters (fails if B::default() used).
            target.add(a, &target.zero())
        }

        fn f2(
            &self,
            _source: &A,
            target: &B,
            a: &TruncatedPolynomial<i64>,
            b: &TruncatedPolynomial<i64>,
        ) -> TruncatedPolynomial<i64> {
            target.m2(a, b)
        }
    }

    #[test]
    fn test_composed_morphism_preserves_parameterized_and_non_default_intermediate() {
        let a_alg: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let b_alg = NonDefaultPolyAlg(TruncatedPolynomialAlgebra::new(4, 2));
        let c_alg: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);
        let x2 = TruncatedPolynomial::monomial(1, 2, 4, 2);

        let composed = ComposedAInfinityMorphism::with_intermediate(
            TargetProductMorphism,
            TargetProductMorphism,
            b_alg,
        );
        let f1_x = AInfinityMorphism::f1(&composed, &a_alg, &c_alg, &x);
        let f2_xx = AInfinityMorphism::f2(&composed, &a_alg, &c_alg, &x, &x);

        assert_eq!(f1_x, x);
        // (g o f)_2(x, x) = g_1(f_2(x, x)) + g_2(f_1(x), f_1(x)) = x^2 + x^2 = 2 x^2
        assert_eq!(f2_xx, c_alg.add(&x2, &x2));
    }

    #[derive(Clone)]
    struct CubicMorphism;

    impl AInfinityMorphism<i64, CubicObstructionAlg, CubicObstructionAlg> for CubicMorphism {
        fn f1(&self, _source: &CubicObstructionAlg, _target: &CubicObstructionAlg, a: &i64) -> i64 {
            2 * a
        }

        fn f2(
            &self,
            _source: &CubicObstructionAlg,
            _target: &CubicObstructionAlg,
            a: &i64,
            b: &i64,
        ) -> i64 {
            a * b
        }

        fn f_n(
            &self,
            _source: &CubicObstructionAlg,
            _target: &CubicObstructionAlg,
            n: usize,
            elements: &[i64],
        ) -> i64 {
            if n == 3 && elements.len() == 3 {
                elements[0] * elements[1] * elements[2]
            } else {
                0
            }
        }
    }

    #[test]
    fn test_composed_morphism_fn_arity_3_and_4_non_zero() {
        let alg = CubicObstructionAlg;
        let composed = ComposedAInfinityMorphism::with_intermediate(
            CubicMorphism,
            CubicMorphism,
            alg.clone(),
        );

        assert_eq!(AInfinityMorphism::f1(&composed, &alg, &alg, &3), 12);
        assert_eq!(AInfinityMorphism::f2(&composed, &alg, &alg, &2, &3), 36);
        // (g o f)_3(1,1,1) = g_1(f_3(1,1,1)) - g_2(f_2(1,1), f_1(1))
        //                  + g_2(f_1(1), f_2(1,1)) + g_3(f_1(1), f_1(1), f_1(1))
        //                  = 2 - 2 + 2 + 8 = 10
        assert_eq!(
            AInfinityMorphism::f_n(&composed, &alg, &alg, 3, &[1, 1, 1]),
            10
        );
        // (g o f)_4(1,1,1,1):
        //   (2,2): -g2(f2,f2) = -1; (3,1): +g2(f3,f1) = +2; (1,3): +g2(f1,f3) = +2;
        //   (2,1,1): +g3(f2,f1,f1) = +4; (1,2,1): -g3(f1,f2,f1) = -4; (1,1,2): +g3(f1,f1,f2) = +4
        //   => -1 + 2 + 2 + 4 - 4 + 4 = 7.
        assert_eq!(
            AInfinityMorphism::f_n(&composed, &alg, &alg, 4, &[1, 1, 1, 1]),
            7
        );
    }

    #[derive(Clone)]
    struct ExteriorTwistedMorphism {
        twist_idx: usize,
    }

    impl AInfinityMorphism<i64, ExteriorAlgebra<i64>, ExteriorAlgebra<i64>>
        for ExteriorTwistedMorphism
    {
        fn f1(
            &self,
            _source: &ExteriorAlgebra<i64>,
            _target: &ExteriorAlgebra<i64>,
            a: &ExteriorElement<i64>,
        ) -> ExteriorElement<i64> {
            a.clone()
        }

        fn f2(
            &self,
            _source: &ExteriorAlgebra<i64>,
            _target: &ExteriorAlgebra<i64>,
            a: &ExteriorElement<i64>,
            b: &ExteriorElement<i64>,
        ) -> ExteriorElement<i64> {
            let u = ExteriorElement::basis(self.twist_idx, 1);
            u.wedge(a).wedge(b)
        }
    }

    #[derive(Clone)]
    struct DiffStepDga;

    #[derive(Debug, Clone, PartialEq)]
    struct DiffStepElem {
        c0: i64, // deg 0
        c1: i64, // deg 1, d(e0) = e1
        c2: i64, // deg 2
    }

    impl AInfinityAlgebra<i64> for DiffStepDga {
        type Element = DiffStepElem;

        fn m1(&self, a: &Self::Element) -> Self::Element {
            DiffStepElem {
                c0: 0,
                c1: a.c0,
                c2: 0,
            }
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            self.zero()
        }
        fn m3(
            &self,
            _a: &Self::Element,
            _b: &Self::Element,
            _c: &Self::Element,
        ) -> Self::Element {
            self.zero()
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            self.zero()
        }
        fn zero(&self) -> Self::Element {
            DiffStepElem {
                c0: 0,
                c1: 0,
                c2: 0,
            }
        }
        fn degree(&self, a: &Self::Element) -> i32 {
            if a.c2 != 0 {
                2
            } else if a.c1 != 0 {
                1
            } else {
                0
            }
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            DiffStepElem {
                c0: a.c0 + b.c0,
                c1: a.c1 + b.c1,
                c2: a.c2 + b.c2,
            }
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            DiffStepElem {
                c0: -a.c0,
                c1: -a.c1,
                c2: -a.c2,
            }
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            DiffStepElem {
                c0: r * a.c0,
                c1: r * a.c1,
                c2: r * a.c2,
            }
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            a.c0 == 0 && a.c1 == 0 && a.c2 == 0
        }
    }

    #[derive(Clone)]
    struct DiffStepCubicMorphism {
        scale_f3: i64,
        wrong_sign: bool,
    }

    impl AInfinityMorphism<i64, DiffStepDga, DiffStepDga> for DiffStepCubicMorphism {
        fn f1(
            &self,
            _source: &DiffStepDga,
            _target: &DiffStepDga,
            a: &DiffStepElem,
        ) -> DiffStepElem {
            a.clone()
        }

        fn f2(
            &self,
            _source: &DiffStepDga,
            target: &DiffStepDga,
            _a: &DiffStepElem,
            _b: &DiffStepElem,
        ) -> DiffStepElem {
            target.zero()
        }

        fn f_n(
            &self,
            _source: &DiffStepDga,
            target: &DiffStepDga,
            n: usize,
            elements: &[DiffStepElem],
        ) -> DiffStepElem {
            if n == 3 && elements.len() == 3 {
                // f_3(e1, e0, e0) = k*e2, f_3(e0, e1, e0) = -k*e2 (or +k*e2 when wrong_sign=true)
                let (a, b, c) = (&elements[0], &elements[1], &elements[2]);
                let sign = if self.wrong_sign { 1 } else { -1 };
                let val = self.scale_f3 * (a.c1 * b.c0 * c.c0 + sign * a.c0 * b.c1 * c.c0);
                DiffStepElem {
                    c0: 0,
                    c1: 0,
                    c2: val,
                }
            } else {
                target.zero()
            }
        }
    }

    #[test]
    fn test_morphism_relations_n1_n2_n3_and_negative_control() {
        let alg: ExteriorAlgebra<i64> = ExteriorAlgebra::new(5);
        let e0 = ExteriorElement::basis(0, 1); // deg 1 (odd)
        let e1 = ExteriorElement::basis(1, 1); // deg 1 (odd)
        let e01 = e0.wedge(&e1); // deg 2 (even)
        let one = ExteriorElement::scalar(1); // deg 0 (even)

        let f = ExteriorTwistedMorphism { twist_idx: 2 };
        let g = ExteriorTwistedMorphism { twist_idx: 3 };
        let composed = ComposedAInfinityMorphism::with_intermediate(f.clone(), g.clone(), alg.clone());

        assert!(AInfinityRelationChecker::check_morphism_relations(&alg, &alg, &f, &[e0.clone()]));
        assert!(AInfinityRelationChecker::check_morphism_relations(&alg, &alg, &f, &[e0.clone(), e1.clone()]));
        assert!(AInfinityRelationChecker::check_morphism_relations(&alg, &alg, &composed, &[e0.clone(), e1.clone(), e01.clone()]));
        assert!(AInfinityRelationChecker::check_morphism_relations(&alg, &alg, &composed, &[one.clone(), e0.clone(), e1.clone()]));

        // Non-trivial m1 != 0 DGA n=3 morphism check + composed morphism + broken sign negative control
        let dga = DiffStepDga;
        let e0_d = DiffStepElem { c0: 1, c1: 0, c2: 0 };
        let df1 = DiffStepCubicMorphism { scale_f3: 2, wrong_sign: false };
        let df2 = DiffStepCubicMorphism { scale_f3: 3, wrong_sign: false };
        let d_comp = ComposedAInfinityMorphism::with_intermediate(df1.clone(), df2.clone(), dga.clone());

        // f_3(m_1(e0), e0, e0) + f_3(e0, m_1(e0), e0) = 2 e2 - 2 e2 = 0 (and composed gives 5 e2 - 5 e2 = 0)
        assert!(AInfinityRelationChecker::check_morphism_relations(
            &dga,
            &dga,
            &df1,
            &[e0_d.clone(), e0_d.clone(), e0_d.clone()]
        ));
        assert!(AInfinityRelationChecker::check_morphism_relations(
            &dga,
            &dga,
            &d_comp,
            &[e0_d.clone(), e0_d.clone(), e0_d.clone()]
        ));

        // Negative control: wrong sign in f_3 breaks the n=3 morphism relation
        let broken = DiffStepCubicMorphism { scale_f3: 2, wrong_sign: true };
        assert!(!AInfinityRelationChecker::check_morphism_relations(
            &dga,
            &dga,
            &broken,
            &[e0_d.clone(), e0_d.clone(), e0_d]
        ));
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
        assert_eq!(compute_sign(1, 2, 0), 1);
        assert_eq!(compute_sign(1, 1, 0), -1);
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

    // -------------------------------------------------------------------------
    // Regression tests: Formality semantics, tuple budget, and i32 parity safety
    // -------------------------------------------------------------------------

    #[derive(Clone, Default)]
    struct FormalExactM3Countermodel;

    impl AInfinityAlgebra<i64> for FormalExactM3Countermodel {
        // Basis: (x in deg 1, y in deg 1, z in deg 2)
        type Element = (i64, i64, i64);

        fn m1(&self, a: &Self::Element) -> Self::Element {
            // m_1(y) = z, m_1(x) = m_1(z) = 0
            (0, 0, a.1)
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            (0, 0, 0)
        }
        fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element {
            // m_3(x, x, x) = z = m_1(y), multilinear, zero if any factor involves z or y
            (0, 0, a.0 * b.0 * c.0)
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            (0, 0, 0)
        }
        fn zero(&self) -> Self::Element {
            (0, 0, 0)
        }
        fn degree(&self, a: &Self::Element) -> i32 {
            if a.2 != 0 && a.0 == 0 && a.1 == 0 {
                2
            } else {
                1
            }
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            (a.0 + b.0, a.1 + b.1, a.2 + b.2)
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            (-a.0, -a.1, -a.2)
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            (r * a.0, r * a.1, r * a.2)
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == (0, 0, 0)
        }
    }

    #[test]
    fn nonzero_exact_m3_does_not_certify_non_formality() {
        let alg = FormalExactM3Countermodel;
        let x = (1, 0, 0);
        let y = (0, 1, 0);
        let z = (0, 0, 1);

        // Algebra satisfies A-infinity identities with m_3(x, x, x) = m_1(y) = z (exact in H*).
        assert!(alg.verify_differential(&y));
        assert_eq!(alg.m1(&y), z);
        assert_eq!(alg.m3(&x, &x, &x), z);
        assert!(AInfinityRelationChecker::check_n3(&alg, &x, &x, &x));

        let result = FormalityChecker::check_vanishing_on_cohomology(&alg, &[x], 4);
        assert!(
            matches!(
                result,
                FormalityResult::NonzeroHigherOperation { arity: 3, .. }
            ),
            "Exact nonzero m_3 must report NonzeroHigherOperation rather than non-formality: {:?}",
            result
        );
    }

    #[derive(Clone, Default)]
    struct LateCubicWitnessAlg;

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum IndexedBasis {
        Zero,
        C(usize),
        Z,
    }

    impl AInfinityAlgebra<i64> for LateCubicWitnessAlg {
        type Element = IndexedBasis;

        fn m1(&self, _a: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element {
            if *a == IndexedBasis::C(16)
                && *b == IndexedBasis::C(16)
                && *c == IndexedBasis::C(16)
            {
                IndexedBasis::Z
            } else {
                IndexedBasis::Zero
            }
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            IndexedBasis::Zero
        }
        fn zero(&self) -> Self::Element {
            IndexedBasis::Zero
        }
        fn degree(&self, _a: &Self::Element) -> i32 {
            1
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            match (a, b) {
                (IndexedBasis::Zero, other) | (other, IndexedBasis::Zero) => other.clone(),
                _ => IndexedBasis::Z,
            }
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            a.clone()
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            if *r == 0 {
                IndexedBasis::Zero
            } else {
                a.clone()
            }
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == IndexedBasis::Zero
        }
    }

    #[test]
    fn formality_budget_distinguishes_exhaustive_16_cubed_from_truncated_17_cubed() {
        let alg = LateCubicWitnessAlg;
        let exhaustive: Vec<IndexedBasis> = (0..16).map(IndexedBasis::C).collect();
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &exhaustive, 3),
            FormalityResult::NoObstructionObserved {
                checked_up_to: 3,
                checked_tuples: 4096,
            }
        );

        // With 17 cocycles (17^3 = 4913 tuples), m_3(e_16, e_16, e_16) lies past the 4096 cap.
        // The checker must report BudgetExceeded instead of silently returning NoObstructionObserved.
        let truncated: Vec<IndexedBasis> = (0..17).map(IndexedBasis::C).collect();
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &truncated, 3),
            FormalityResult::BudgetExceeded {
                arity: 3,
                checked_tuples: 4096,
                total_tuples: Some(4913),
            }
        );

        // Also check arity 4 boundary: 8^4 = 4096 fits, 9^4 = 6561 exceeds budget.
        let arity4_exact: Vec<IndexedBasis> = (0..8).map(IndexedBasis::C).collect();
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &arity4_exact, 4),
            FormalityResult::NoObstructionObserved {
                checked_up_to: 4,
                checked_tuples: 8usize.pow(3) + 8usize.pow(4),
            }
        );
        let arity4_over: Vec<IndexedBasis> = (0..9).map(IndexedBasis::C).collect();
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &arity4_over, 4),
            FormalityResult::BudgetExceeded {
                arity: 4,
                checked_tuples: 4096,
                total_tuples: Some(6561),
            }
        );
    }

    #[test]
    fn formality_empty_or_low_arity_returns_vacuous_input() {
        let alg = LateCubicWitnessAlg;
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &[], 5),
            FormalityResult::VacuousInput {
                cocycle_count: 0,
                max_n: 5,
            }
        );
        assert_eq!(
            FormalityChecker::check_vanishing_on_cohomology(&alg, &[IndexedBasis::C(0)], 2),
            FormalityResult::VacuousInput {
                cocycle_count: 1,
                max_n: 2,
            }
        );
    }

    #[derive(Clone, Default)]
    struct ExtremeGradeAlg;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct ExtremeElem {
        val: i64,
        deg: i32,
    }

    impl AInfinityAlgebra<i64> for ExtremeGradeAlg {
        type Element = ExtremeElem;

        fn m1(&self, a: &Self::Element) -> Self::Element {
            ExtremeElem { val: 0, deg: a.deg }
        }
        fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            ExtremeElem {
                val: a.val * b.val,
                deg: a.deg.wrapping_add(b.deg),
            }
        }
        fn m3(
            &self,
            _a: &Self::Element,
            _b: &Self::Element,
            _c: &Self::Element,
        ) -> Self::Element {
            ExtremeElem { val: 0, deg: 0 }
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            ExtremeElem { val: 0, deg: 0 }
        }
        fn zero(&self) -> Self::Element {
            ExtremeElem { val: 0, deg: 0 }
        }
        fn degree(&self, a: &Self::Element) -> i32 {
            a.deg
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            ExtremeElem {
                val: a.val + b.val,
                deg: if a.val != 0 { a.deg } else { b.deg },
            }
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            ExtremeElem {
                val: -a.val,
                deg: a.deg,
            }
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            ExtremeElem {
                val: r * a.val,
                deg: a.deg,
            }
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            a.val == 0
        }
    }

    #[derive(Clone)]
    struct IdentityExtremeMorphism;

    impl AInfinityMorphism<i64, ExtremeGradeAlg, ExtremeGradeAlg> for IdentityExtremeMorphism {
        fn f1(
            &self,
            _source: &ExtremeGradeAlg,
            _target: &ExtremeGradeAlg,
            a: &ExtremeElem,
        ) -> ExtremeElem {
            a.clone()
        }
        fn f2(
            &self,
            _source: &ExtremeGradeAlg,
            _target: &ExtremeGradeAlg,
            _a: &ExtremeElem,
            _b: &ExtremeElem,
        ) -> ExtremeElem {
            ExtremeElem { val: 0, deg: 0 }
        }
    }

    #[test]
    fn composition_and_relation_signs_do_not_overflow_extreme_i32_grades() {
        let alg = ExtremeGradeAlg;
        let odd_max = ExtremeElem { val: 2, deg: i32::MAX };
        let even_min = ExtremeElem { val: 3, deg: i32::MIN };
        let odd_small = ExtremeElem { val: 2, deg: 1 };
        let even_small = ExtremeElem { val: 3, deg: 2 };

        assert_eq!(grade_parity(i32::MAX), Parity::Odd);
        assert_eq!(grade_parity(i32::MIN), Parity::Even);

        // Verify parity-based composition sign matches small equivalents with identical mod-2 parities.
        assert_eq!(
            composition_sign_parity(&alg, &[odd_max.clone(), odd_max.clone(), even_min.clone()], &[2, 1]),
            composition_sign_parity(&alg, &[odd_small.clone(), odd_small.clone(), even_small.clone()], &[2, 1]),
        );

        // None of verify_leibniz, check_n3, Massey compute, or check_morphism_relations may overflow on i32 extremes.
        assert!(alg.verify_leibniz(&odd_max, &even_min));
        assert!(AInfinityRelationChecker::check_n3(&alg, &odd_max, &odd_max, &even_min));

        // Massey product with zero product and boundary witnesses (d=0 so ab=0 -> s=0, bc=0 -> t=0)
        let zero_elem = ExtremeElem { val: 0, deg: 0 };
        let zero_a = ExtremeElem { val: 0, deg: i32::MAX };
        let zero_b = ExtremeElem { val: 0, deg: i32::MIN };
        let zero_c = ExtremeElem { val: 0, deg: i32::MAX };
        assert!(MasseyProductComputation::compute(
            &alg, &zero_a, &zero_b, &zero_c, &zero_elem, &zero_elem
        )
        .is_ok());

        let morph = IdentityExtremeMorphism;
        assert!(AInfinityRelationChecker::check_morphism_relations(
            &alg,
            &alg,
            &morph,
            &[odd_max.clone(), odd_max.clone(), even_min.clone()]
        ));
        assert_eq!(
            ComposedAInfinityMorphism::with_intermediate(morph.clone(), morph, alg.clone()).f_n(
                &alg,
                &alg,
                3,
                &[odd_max, odd_small, even_min]
            ),
            ExtremeElem { val: 0, deg: 0 }
        );
    }

    #[derive(Clone)]
    struct TargetedCubicWitnessAlg {
        target: (usize, usize, usize),
    }

    impl AInfinityAlgebra<i64> for TargetedCubicWitnessAlg {
        type Element = IndexedBasis;

        fn m1(&self, _a: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element {
            if let (IndexedBasis::C(i), IndexedBasis::C(j), IndexedBasis::C(k)) = (a, b, c) {
                if (*i, *j, *k) == self.target {
                    return IndexedBasis::Z;
                }
            }
            IndexedBasis::Zero
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            IndexedBasis::Zero
        }
        fn zero(&self) -> Self::Element {
            IndexedBasis::Zero
        }
        fn degree(&self, _a: &Self::Element) -> i32 {
            0
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            match a {
                IndexedBasis::Zero => b.clone(),
                _ => a.clone(),
            }
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            a.clone()
        }
        fn scale(&self, _r: &i64, a: &Self::Element) -> Self::Element {
            a.clone()
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == IndexedBasis::Zero
        }
    }

    #[derive(Clone, Default)]
    struct TupleLogAlg {
        log: std::sync::Arc<std::sync::Mutex<Vec<(usize, Vec<usize>)>>>,
    }

    impl AInfinityAlgebra<i64> for TupleLogAlg {
        type Element = IndexedBasis;

        fn m1(&self, _a: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            IndexedBasis::Zero
        }
        fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element {
            if let (IndexedBasis::C(i), IndexedBasis::C(j), IndexedBasis::C(k)) = (a, b, c) {
                if let Ok(mut guard) = self.log.lock() {
                    guard.push((3, vec![*i, *j, *k]));
                }
            }
            IndexedBasis::Zero
        }
        fn m_n(&self, n: usize, elements: &[Self::Element]) -> Self::Element {
            let tuple: Option<Vec<usize>> = elements
                .iter()
                .map(|e| match e {
                    IndexedBasis::C(idx) => Some(*idx),
                    _ => None,
                })
                .collect();
            if let Some(t) = tuple {
                if let Ok(mut guard) = self.log.lock() {
                    guard.push((n, t));
                }
            }
            IndexedBasis::Zero
        }
        fn zero(&self) -> Self::Element {
            IndexedBasis::Zero
        }
        fn degree(&self, _a: &Self::Element) -> i32 {
            0
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            match a {
                IndexedBasis::Zero => b.clone(),
                _ => a.clone(),
            }
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            a.clone()
        }
        fn scale(&self, _r: &i64, a: &Self::Element) -> Self::Element {
            a.clone()
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == IndexedBasis::Zero
        }
    }

    #[test]
    fn formality_witness_boundary_1st_4096th_and_4097th_tuple() {
        let cocycles: Vec<IndexedBasis> = (0..17).map(IndexedBasis::C).collect();

        // 1st tuple: (0, 0, 0)
        let first = FormalityChecker::observe_higher_operations_on_samples(
            &TargetedCubicWitnessAlg { target: (0, 0, 0) },
            &cocycles,
            3,
        );
        assert!(matches!(first, FormalityResult::NonzeroHigherOperation { arity: 3, .. }));

        // In base 17, zero-based index 4095 (4096th tuple) is 14*289 + 2*17 + 15 = (14, 2, 15).
        let exact_last = FormalityChecker::observe_higher_operations_on_samples(
            &TargetedCubicWitnessAlg { target: (14, 2, 15) },
            &cocycles,
            3,
        );
        assert!(
            matches!(
                exact_last,
                FormalityResult::NonzeroHigherOperation { arity: 3, ref witness } if witness.contains("(14, 2, 15)")
            ),
            "4096th tuple must still be observed before budget expiry: {:?}",
            exact_last
        );

        // Zero-based index 4096 (4097th tuple) is (14, 2, 16) -> must stop at BudgetExceeded.
        let past_cap = FormalityChecker::observe_higher_operations_on_samples(
            &TargetedCubicWitnessAlg { target: (14, 2, 16) },
            &cocycles,
            3,
        );
        assert_eq!(
            past_cap,
            FormalityResult::BudgetExceeded {
                arity: 3,
                checked_tuples: 4096,
                total_tuples: Some(4913),
            }
        );
    }

    #[test]
    fn formality_total_work_and_arity_caps_enforce_bounds() {
        let alg = LateCubicWitnessAlg;
        let four: Vec<IndexedBasis> = (0..4).map(IndexedBasis::C).collect();
        // 4^3 + 4^4 + 4^5 + 4^6 = 64 + 256 + 1024 + 4096 = 5440 <= MAX_FORMALITY_TOTAL_TUPLES (6000)
        assert_eq!(
            FormalityChecker::observe_higher_operations_on_samples(&alg, &four, 6),
            FormalityResult::NoObstructionObserved {
                checked_up_to: 6,
                checked_tuples: 5440,
            }
        );
        // At max_n = 7, arity 7 receives remaining global budget 6000 - 5440 = 560 < 4096.
        assert_eq!(
            FormalityChecker::observe_higher_operations_on_samples(&alg, &four, 7),
            FormalityResult::BudgetExceeded {
                arity: 7,
                checked_tuples: 560,
                total_tuples: Some(16384),
            }
        );

        let one = vec![IndexedBasis::C(0)];
        assert_eq!(
            FormalityChecker::observe_higher_operations_on_samples(&alg, &one, 64),
            FormalityResult::NoObstructionObserved {
                checked_up_to: 64,
                checked_tuples: 62,
            }
        );
        assert_eq!(
            FormalityChecker::observe_higher_operations_on_samples(&alg, &one, 65),
            FormalityResult::BudgetExceeded {
                arity: 65,
                checked_tuples: 0,
                total_tuples: Some(1),
            }
        );
    }

    #[test]
    fn formality_cartesian_odometer_matches_nested_loop_reference_enumeration() {
        let alg = TupleLogAlg::default();
        let three: Vec<IndexedBasis> = (0..3).map(IndexedBasis::C).collect();
        let res = FormalityChecker::observe_higher_operations_on_samples(&alg, &three, 4);
        assert_eq!(
            res,
            FormalityResult::NoObstructionObserved {
                checked_up_to: 4,
                checked_tuples: 27 + 81,
            }
        );
        let mut expected = Vec::with_capacity(27 + 81);
        for i in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    expected.push((3usize, vec![i, j, k]));
                }
            }
        }
        for i in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    for l in 0..3 {
                        expected.push((4usize, vec![i, j, k, l]));
                    }
                }
            }
        }
        let recorded = alg.log.lock().map(|g| g.clone()).unwrap_or_default();
        assert_eq!(recorded, expected);
    }

    #[test]
    fn composition_sign_parity_matches_wide_i128_reference_across_arities_1_to_4() {
        let alg = ExtremeGradeAlg;
        let degrees = [0, 1, -1, 2, i32::MAX, i32::MIN, i32::MIN + 1];

        for n in 1..=4usize {
            let mut partition = Vec::with_capacity(n);
            let mut partitions: Vec<Vec<usize>> = Vec::new();
            for_each_composition(n, &mut partition, &mut |p| partitions.push(p.to_vec()));

            // Enumerate all n-tuples of extreme/mixed degrees from `degrees`.
            let total = degrees.len().pow(n as u32);
            for mut code in 0..total {
                let mut elems = Vec::with_capacity(n);
                for _ in 0..n {
                    let deg = degrees[code % degrees.len()];
                    code /= degrees.len();
                    elems.push(ExtremeElem { val: 1, deg });
                }

                for parts in &partitions {
                    let actual = composition_sign_parity(&alg, &elems, parts);
                    let r = parts.len();
                    let mut exp: i128 = 0;
                    let mut offset = 0usize;
                    for u in 0..r {
                        let one_minus_iu = 1i128 - (parts[u] as i128);
                        exp += ((r - 1 - u) as i128) * one_minus_iu;
                        let block_deg: i128 = elems[offset..offset + parts[u]]
                            .iter()
                            .map(|e| e.deg as i128)
                            .sum();
                        for v in (u + 1)..r {
                            exp += (1i128 - (parts[v] as i128)) * block_deg;
                        }
                        offset += parts[u];
                    }
                    let expected = if exp.rem_euclid(2) == 0 {
                        Parity::Even
                    } else {
                        Parity::Odd
                    };
                    assert_eq!(actual, expected, "parity mismatch for n={n}, parts={parts:?}");
                }
            }
        }
    }
}
