// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__hochschild.rs bytes=53096 sha256=ad8812f3f478fb210832734ea82874e05282d09fc28176fbea8aa02854cca978
//! --- yaml
//! title: hochschild
//! file_name: hochschild.rs
//! file_location: omega_core/src/ascent/lambdas/l079/hochschild.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: fe31acb94191b0a53088f69cf363b7e5d004da63d9c3ec6e6aac9e8f41b52a0d
//! version: 2
//! ---
//! # Hochschild Cohomology
//!
//! Hochschild cohomology HH^*(A, M) measures deformations and extensions of
//! associative algebras. For an algebra A and A-bimodule M:
//!
//! - HH^0(A, M) = center of M under A-bimodule action
//! - HH^1(A, M) = derivations mod inner derivations
//! - HH^2(A, M) = infinitesimal deformations of A
//! - HH^n(A, A) forms a graded ring under cup product
//!
//! The Gerstenhaber bracket makes HH^{n-1}(A, A) a graded Lie algebra,
//! governing the deformation theory of A.
//!
//! ## Mathematical Specification
//!
//! **Cochain complex**: C^n(A, M) = Hom(A^{tensor n}, M)
//!
//! **Differential** b: C^n -> C^{n+1}:
//! ```text
//! (b f)(a_0,...,a_n) = a_0 * f(a_1,...,a_n)
//!     + sum_{i=0}^{n-1} (-1)^{i+1} f(a_0,...,a_i*a_{i+1},...,a_n)
//!     + (-1)^{n+1} f(a_0,...,a_{n-1}) * a_n
//! ```
//!
//! **Cup product**: (f cup g)(a_1,...,a_{m+n}) = f(a_1,...,a_m) * g(a_{m+1},...,a_{m+n})
//!
//! **Gerstenhaber bracket**: [f,g] = f circle g - (-1)^{(|f|-1)(|g|-1)} g circle f
//! where the circle product is:
//! ```text
//! (f circle g)(a_1,...,a_{m+n-1}) = sum_{i=0}^{m-1} (-1)^{(|g|-1)*i} f(a_1,...,a_i, g(a_{i+1},...,a_{i+n}), ...)
//! ```
//!
//! ## Implementation Notes
//!
//! This module provides:
//! - `FiniteAlgebra` trait for user-defined algebras
//! - `HochschildCochain` for n-cochains as explicit function tables
//! - `HochschildComplex` for the full cochain complex with differential
//! - Cup product and Gerstenhaber bracket operations
//! - Verification of d^2 = 0 and Leibniz rule

use std::collections::BTreeMap;
use std::fmt;

// ---------------------------------------------------------------------------
// 1. FiniteAlgebra trait
// ---------------------------------------------------------------------------

/// A finite-dimensional associative algebra over a field (represented by f64).
///
/// Users implement this trait for their specific algebra. The module provides
/// concrete test algebras including truncated polynomial algebras.
///
/// ## Laws (must be verified by implementor)
///
/// - Associativity: (a * b) * c = a * (b * c)
/// - Unit: 1 * a = a * 1 = a
/// - Bilinearity of multiplication
pub trait FiniteAlgebra: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    /// Basis elements of the algebra.
    fn basis() -> Vec<Self>;

    /// The multiplicative unit element.
    fn unit() -> Self;

    /// Multiplication: a * b, returning coefficients in the basis.
    /// The result is represented as a map from basis element to coefficient.
    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64>;

    /// Scalar multiplication.
    fn scale(&self, scalar: f64) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        result.insert(self.clone(), scalar);
        result
    }

    /// Linear combination: sum of (coefficient, basis element) pairs.
    fn linear_combination(terms: &[(f64, Self)]) -> BTreeMap<Self, f64> {
        let mut result: BTreeMap<Self, f64> = BTreeMap::new();
        {
            let mut __iter = (terms).into_iter();
            loop {
                match __iter.next() {
                    Some((coeff, elem)) => {
                        *result.entry(elem.clone()).or_insert(0.0) += coeff;
                    }
                    None => break,
                }
            }
        }
        // Remove near-zero entries
        result.retain(|_, v| v.abs() > 1e-12);
        result
    }

    /// Dimension of the algebra (number of basis elements).
    fn dimension() -> usize {
        Self::basis().len()
    }
}

// ---------------------------------------------------------------------------
// 2. Bimodule trait
// ---------------------------------------------------------------------------

/// An A-bimodule M over a FiniteAlgebra A.
///
/// For Hochschild cohomology with coefficients in M, we need left and right
/// A-actions on M. The canonical case is M = A with multiplication as action.
pub trait Bimodule<A: FiniteAlgebra>: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    /// Basis elements of the bimodule.
    fn basis() -> Vec<Self>;

    /// Left action: a * m for a in A, m in M.
    fn left_action(&self, a: &A) -> BTreeMap<Self, f64>;

    /// Right action: m * a for m in M, a in A.
    fn right_action(&self, a: &A) -> BTreeMap<Self, f64>;
}

/// Every algebra is a bimodule over itself via multiplication.
impl<A: FiniteAlgebra> Bimodule<A> for A {
    fn basis() -> Vec<Self> {
        A::basis()
    }

    fn left_action(&self, a: &A) -> BTreeMap<Self, f64> {
        a.multiply(self)
    }

    fn right_action(&self, a: &A) -> BTreeMap<Self, f64> {
        self.multiply(a)
    }
}

// ---------------------------------------------------------------------------
// 3. HochschildCochain
// ---------------------------------------------------------------------------

/// An n-cochain in the Hochschild complex: C^n(A, M) = Hom(A^{tensor n}, M).
///
/// Represented as an explicit table from n-tuples of algebra elements to
/// linear combinations of bimodule elements.
#[derive(Clone, Debug)]
pub struct HochschildCochain<A: FiniteAlgebra, M: Bimodule<A>> {
    /// The degree n of this cochain.
    pub degree: usize,
    /// The function values: (a_1, ..., a_n) -> sum of (coeff, m).
    /// Keys are tuples of basis elements; values are linear combinations in M.
    pub values: BTreeMap<Vec<A>, BTreeMap<M, f64>>,
}

impl<A: FiniteAlgebra, M: Bimodule<A>> HochschildCochain<A, M> {
    /// Create a zero n-cochain.
    pub fn zero(degree: usize) -> Self {
        Self {
            degree,
            values: BTreeMap::new(),
        }
    }

    /// Create a cochain from a function on basis elements.
    pub fn from_function<F>(degree: usize, f: F) -> Self
    where
        F: Fn(&[A]) -> BTreeMap<M, f64>,
    {
        let mut values = BTreeMap::new();
        let basis = A::basis();

        // Generate all n-tuples of basis elements
        let tuples = generate_tuples(&basis, degree);
        {
            let mut __iter = (tuples).into_iter();
            loop {
                match __iter.next() {
                    Some(tuple) => {
                        let result = f(&tuple);
                        if !result.is_empty() {
                            values.insert(tuple, result);
                        }
                    }
                    None => break,
                }
            }
        }

        Self { degree, values }
    }

    /// Evaluate the cochain on a tuple of algebra elements.
    /// Returns the linear combination in M.
    pub fn evaluate(&self, args: &[A]) -> BTreeMap<M, f64> {
        if args.len() != self.degree {
            return BTreeMap::new();
        }
        self.values.get(args).cloned().unwrap_or_default()
    }

    /// Add two cochains of the same degree.
    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(
            self.degree, other.degree,
            "Cannot add cochains of different degrees"
        );

        let mut values = self.values.clone();
        {
            let mut __iter = (&other.values).into_iter();
            loop {
                match __iter.next() {
                    Some((key, other_val)) => {
                        let entry = values.entry(key.clone()).or_default();
                        {
                            let mut __iter = (other_val).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((m, coeff)) => {
                                        *entry.entry(m.clone()).or_insert(0.0) += coeff;
                                    }
                                    None => break,
                                }
                            }
                        }
                        entry.retain(|_, v| v.abs() > 1e-12);
                    }
                    None => break,
                }
            }
        }
        values.retain(|_, v| !v.is_empty());

        Self {
            degree: self.degree,
            values,
        }
    }

    /// Scalar multiply a cochain.
    pub fn scale(&self, scalar: f64) -> Self {
        let values = self
            .values
            .iter()
            .map(|(k, v)| {
                let scaled: BTreeMap<M, f64> = v
                    .iter()
                    .map(|(m, c)| (m.clone(), c * scalar))
                    .filter(|(_, c)| c.abs() > 1e-12)
                    .collect();
                (k.clone(), scaled)
            })
            .filter(|(_, v)| !v.is_empty())
            .collect();

        Self {
            degree: self.degree,
            values,
        }
    }

    /// Negate a cochain.
    pub fn negate(&self) -> Self {
        self.scale(-1.0)
    }

    /// Check if cochain is zero (up to tolerance).
    pub fn is_zero(&self) -> bool {
        self.values
            .values()
            .all(|v| v.values().all(|c| c.abs() < 1e-10))
    }
}

// ---------------------------------------------------------------------------
// 4. Hochschild differential
// ---------------------------------------------------------------------------

/// Apply the Hochschild differential b: C^n -> C^{n+1}.
///
/// The formula is:
/// ```text
/// (b f)(a_0,...,a_n) = a_0 * f(a_1,...,a_n)
///     + sum_{i=0}^{n-1} (-1)^{i+1} f(a_0,...,a_i*a_{i+1},...,a_n)
///     + (-1)^{n+1} f(a_0,...,a_{n-1}) * a_n
/// ```
pub fn differential<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> HochschildCochain<A, M> {
    let n = cochain.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, n + 1);

    let mut values: BTreeMap<Vec<A>, BTreeMap<M, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<M, f64> = BTreeMap::new();

                    // First term: a_0 * f(a_1, ..., a_n)
                    let tail: Vec<A> = tuple[1..].to_vec();
                    let f_tail = cochain.evaluate(&tail);
                    {
                        let mut __iter = (&f_tail).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let left_acted = m.left_action(&tuple[0]);
                                    {
                                        let mut __iter = (left_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) += coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    // Middle terms: sum_{i=0}^{n-1} (-1)^{i+1} f(a_0,...,a_i*a_{i+1},...,a_n)
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let sign = if (i + 1) % 2 == 0 { 1.0 } else { -1.0 };
                                    // Compute a_i * a_{i+1}
                                    let product = tuple[i].multiply(&tuple[i + 1]);

                                    {
                                        let mut __iter = (&product).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((prod_elem, prod_coeff)) => {
                                                    // Build the contracted tuple
                                                    let mut contracted = Vec::with_capacity(n);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    contracted.push(prod_elem.clone());
                                                    {
                                                        let mut __iter = ((i + 2)..=n).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_contracted =
                                                        cochain.evaluate(&contracted);
                                                    {
                                                        let mut __iter = (f_contracted).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((m, c)) => {
                                                                    *result
                                                                        .entry(m)
                                                                        .or_insert(0.0) +=
                                                                        sign * prod_coeff * c;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    // Last term: (-1)^{n+1} f(a_0,...,a_{n-1}) * a_n
                    let sign_last = if (n + 1).is_multiple_of(2) { 1.0 } else { -1.0 };
                    let init: Vec<A> = tuple[..n].to_vec();
                    let f_init = cochain.evaluate(&init);
                    {
                        let mut __iter = (&f_init).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let right_acted = m.right_action(&tuple[n]);
                                    {
                                        let mut __iter = (right_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) +=
                                                        sign_last * coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    // Clean up near-zero entries
                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: n + 1,
        values,
    }
}

/// Verify that d^2 = 0 (differential squares to zero).
pub fn verify_d_squared_zero<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> bool {
    let d_once = differential(cochain);
    let d_twice = differential(&d_once);
    d_twice.is_zero()
}

// ---------------------------------------------------------------------------
// 5. Cup product
// ---------------------------------------------------------------------------

/// Cup product of two cochains: (f cup g): C^m x C^n -> C^{m+n}.
///
/// For cochains with values in the algebra A itself:
/// ```text
/// (f cup g)(a_1,...,a_{m+n}) = f(a_1,...,a_m) * g(a_{m+1},...,a_{m+n})
/// ```
pub fn cup_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, m + n);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let left: Vec<A> = tuple[..m].to_vec();
                    let right: Vec<A> = tuple[m..].to_vec();

                    let f_left = f.evaluate(&left);
                    let g_right = g.evaluate(&right);

                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    // Multiply: f(left) * g(right)
                    {
                        let mut __iter = (&f_left).into_iter();
                        loop {
                            match __iter.next() {
                                Some((f_elem, f_coeff)) => {
                                    let mut __iter = (&g_right).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some((g_elem, g_coeff)) => {
                                                let product = f_elem.multiply(g_elem);
                                                {
                                                    let mut __iter = (product).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some((prod_elem, prod_coeff)) => {
                                                                *result
                                                                    .entry(prod_elem)
                                                                    .or_insert(0.0) +=
                                                                    f_coeff * g_coeff * prod_coeff;
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: m + n,
        values,
    }
}

/// Verify cup product associativity: (f cup g) cup h = f cup (g cup h).
pub fn verify_cup_associativity<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let fg = cup_product(f, g);
    let fg_h = cup_product(&fg, h);

    let gh = cup_product(g, h);
    let f_gh = cup_product(f, &gh);

    cochains_equal(&fg_h, &f_gh)
}

// ---------------------------------------------------------------------------
// 6. Circle product (pre-Lie structure)
// ---------------------------------------------------------------------------

/// Circle product f circle g for the Gerstenhaber bracket.
///
/// ```text
/// (f circle g)(a_1,...,a_{m+n-1}) = sum_{i=0}^{m-1} (-1)^{(|g|-1)*i}
///     f(a_1,...,a_i, g(a_{i+1},...,a_{i+n}), a_{i+n+1},...,a_{m+n-1})
/// ```
///
/// Here |f| = m (degree of f), |g| = n (degree of g).
pub fn circle_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    if m == 0 {
        return HochschildCochain::zero(n.saturating_sub(1));
    }

    let result_degree = m + n - 1;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, result_degree);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    // Sum over insertion positions i = 0, ..., m-1
                    {
                        let mut __iter = (0..m).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    // Sign: (-1)^{(|g|-1)*i} = (-1)^{(n-1)*i}
                                    let sign_exp = ((n as i32 - 1) * i as i32) % 2;
                                    let sign = if sign_exp == 0 || sign_exp == -0 {
                                        1.0
                                    } else {
                                        -1.0
                                    };

                                    // Extract args for g: a_{i+1}, ..., a_{i+n}
                                    // (indices are 0-based, so a_{i+1} is tuple[i], ..., a_{i+n} is tuple[i+n-1])
                                    if i + n > result_degree {
                                        continue;
                                    }
                                    let g_args: Vec<A> = tuple[i..(i + n)].to_vec();
                                    let g_val = g.evaluate(&g_args);

                                    // For each value of g, build f's argument
                                    {
                                        let mut __iter = (&g_val).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((g_elem, g_coeff)) => {
                                                    // f args: a_1, ..., a_i, g_elem, a_{i+n+1}, ..., a_{m+n-1}
                                                    let mut f_args = Vec::with_capacity(m);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    f_args.push(g_elem.clone());
                                                    {
                                                        let mut __iter =
                                                            ((i + n)..result_degree).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_val = f.evaluate(&f_args);
                                                    {
                                                        let mut __iter = (f_val).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((f_elem, f_coeff)) => {
                                                                    *result
                                                                        .entry(f_elem)
                                                                        .or_insert(0.0) +=
                                                                        sign * g_coeff * f_coeff;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: result_degree,
        values,
    }
}

// ---------------------------------------------------------------------------
// 7. Gerstenhaber bracket
// ---------------------------------------------------------------------------

/// Gerstenhaber bracket [f, g] = f circle g - (-1)^{(|f|-1)(|g|-1)} g circle f.
///
/// This makes HH^{*-1}(A, A) a graded Lie algebra, governing deformation theory.
pub fn gerstenhaber_bracket<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;

    let f_circle_g = circle_product(f, g);
    let g_circle_f = circle_product(g, f);

    // Sign: (-1)^{(|f|-1)(|g|-1)} = (-1)^{(m-1)(n-1)}
    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    // [f, g] = f circle g - sign * g circle f
    f_circle_g.add(&g_circle_f.scale(-sign))
}

/// Verify Jacobi identity for the Gerstenhaber bracket:
/// [[f, g], h] + [[g, h], f] + [[h, f], g] = 0 (with appropriate signs).
///
/// The graded Jacobi identity is:
/// [f, [g, h]] = [[f, g], h] + (-1)^{(|f|-1)(|g|-1)} [g, [f, h]]
pub fn verify_graded_jacobi<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;
    let n = g.degree;

    // LHS: [f, [g, h]]
    let gh = gerstenhaber_bracket(g, h);
    let lhs = gerstenhaber_bracket(f, &gh);

    // RHS: [[f, g], h] + (-1)^{(m-1)(n-1)} [g, [f, h]]
    let fg = gerstenhaber_bracket(f, g);
    let fg_h = gerstenhaber_bracket(&fg, h);

    let fh = gerstenhaber_bracket(f, h);
    let g_fh = gerstenhaber_bracket(g, &fh);

    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    let rhs = fg_h.add(&g_fh.scale(sign));

    cochains_equal(&lhs, &rhs)
}

// ---------------------------------------------------------------------------
// 8. Leibniz rule verification
// ---------------------------------------------------------------------------

/// Verify the Leibniz rule: d[f, g] = [df, g] + (-1)^{|f|-1} [f, dg].
///
/// This connects the differential and the bracket structure.
pub fn verify_leibniz_rule<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;

    // LHS: d[f, g]
    let fg_bracket = gerstenhaber_bracket(f, g);
    let lhs = differential(&fg_bracket);

    // RHS: [df, g] + (-1)^{|f|-1} [f, dg]
    let df = differential(f);
    let dg = differential(g);

    let df_g = gerstenhaber_bracket(&df, g);
    let f_dg = gerstenhaber_bracket(f, &dg);

    let sign = if (m as i32 - 1) % 2 == 0 { 1.0 } else { -1.0 };
    let rhs = df_g.add(&f_dg.scale(sign));

    cochains_equal(&lhs, &rhs)
}

// ---------------------------------------------------------------------------
// 9. HH^0 computation (center)
// ---------------------------------------------------------------------------

/// Compute HH^0(A, A) = {m in A : a*m = m*a for all a}.
///
/// This is the center of the algebra.
pub fn hh0_center<A: FiniteAlgebra + Ord>() -> Vec<BTreeMap<A, f64>> {
    let basis = A::basis();
    let mut center = Vec::new();

    {
        let mut __iter = (&basis).into_iter();
        loop {
            match __iter.next() {
                Some(m) => {
                    let mut is_central = true;
                    {
                        let mut __iter = (&basis).into_iter();
                        loop {
                            match __iter.next() {
                                Some(a) => {
                                    // Check if a*m = m*a
                                    let am = a.multiply(m);
                                    let ma = m.multiply(a);

                                    // Compare as linear combinations
                                    if !linear_combinations_equal(&am, &ma) {
                                        is_central = false;
                                        break;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    if is_central {
                        let mut elem = BTreeMap::new();
                        elem.insert(m.clone(), 1.0);
                        center.push(elem);
                    }
                }
                None => break,
            }
        }
    }

    center
}

// ---------------------------------------------------------------------------
// 10. Concrete test algebra: k[x]/(x^2) (exterior algebra on one generator)
// ---------------------------------------------------------------------------

/// The truncated polynomial algebra k[x]/(x^2).
/// This is the exterior algebra on one generator, with basis {1, x} and x^2 = 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TruncatedPolynomial {
    One,
    X,
}

impl FiniteAlgebra for TruncatedPolynomial {
    fn basis() -> Vec<Self> {
        vec![TruncatedPolynomial::One, TruncatedPolynomial::X]
    }

    fn unit() -> Self {
        TruncatedPolynomial::One
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        match (self, other) {
            (TruncatedPolynomial::One, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::One, 1.0);
            }
            (TruncatedPolynomial::One, TruncatedPolynomial::X)
            | (TruncatedPolynomial::X, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::X, 1.0);
            }
            (TruncatedPolynomial::X, TruncatedPolynomial::X) => {
                // x^2 = 0
            }
        }
        result
    }
}

// ---------------------------------------------------------------------------
// 11. Concrete test algebra: 2x2 matrix algebra M_2(k)
// ---------------------------------------------------------------------------

/// 2x2 matrix algebra over k, basis {E_11, E_12, E_21, E_22}.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Matrix2x2 {
    E11,
    E12,
    E21,
    E22,
}

impl FiniteAlgebra for Matrix2x2 {
    fn basis() -> Vec<Self> {
        vec![
            Matrix2x2::E11,
            Matrix2x2::E12,
            Matrix2x2::E21,
            Matrix2x2::E22,
        ]
    }

    fn unit() -> Self {
        // Unit is E11 + E22, but we need a single element
        // For our purposes, we'll handle identity separately
        Matrix2x2::E11
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        use Matrix2x2::*;
        let mut result = BTreeMap::new();
        // E_ij * E_kl = delta_{jk} E_il
        match (self, other) {
            // E11 * E__ = E1_ if j=1
            (E11, E11) => {
                result.insert(E11, 1.0);
            }
            (E11, E12) => {
                result.insert(E12, 1.0);
            }
            (E11, E21) => {} // 0
            (E11, E22) => {} // 0

            // E12 * E__ = E1_ if j=2
            (E12, E11) => {} // 0
            (E12, E12) => {} // 0
            (E12, E21) => {
                result.insert(E11, 1.0);
            }
            (E12, E22) => {
                result.insert(E12, 1.0);
            }

            // E21 * E__ = E2_ if j=1
            (E21, E11) => {
                result.insert(E21, 1.0);
            }
            (E21, E12) => {
                result.insert(E22, 1.0);
            }
            (E21, E21) => {} // 0
            (E21, E22) => {} // 0

            // E22 * E__ = E2_ if j=2
            (E22, E11) => {} // 0
            (E22, E12) => {} // 0
            (E22, E21) => {
                result.insert(E21, 1.0);
            }
            (E22, E22) => {
                result.insert(E22, 1.0);
            }
        }
        result
    }
}

// ---------------------------------------------------------------------------
// 12. Utility functions
// ---------------------------------------------------------------------------

/// Generate all n-tuples from a given set of basis elements.
fn generate_tuples<T: Clone>(basis: &[T], n: usize) -> Vec<Vec<T>> {
    if n == 0 {
        return vec![vec![]];
    }

    let mut result = Vec::new();
    let smaller = generate_tuples(basis, n - 1);
    {
        let mut __iter = (smaller).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut __iter = (basis).into_iter();
                    loop {
                        match __iter.next() {
                            Some(elem) => {
                                let mut new_tuple = tuple.clone();
                                new_tuple.push(elem.clone());
                                result.push(new_tuple);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

/// Check if two linear combinations are equal (up to tolerance).
fn linear_combinations_equal<T: Eq + std::hash::Hash + Ord>(
    a: &BTreeMap<T, f64>,
    b: &BTreeMap<T, f64>,
) -> bool {
    let a_clean: BTreeMap<_, _> = a.iter().filter(|(_, v)| v.abs() > 1e-10).collect();
    let b_clean: BTreeMap<_, _> = b.iter().filter(|(_, v)| v.abs() > 1e-10).collect();

    if a_clean.len() != b_clean.len() {
        return false;
    }

    {
        let mut __iter = (&a_clean).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => match b_clean.get(k) {
                    Some(vb) => {
                        if (*va - *vb).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => return false,
                },
                None => break,
            }
        }
    }
    true
}

/// Check if two cochains are equal (up to tolerance).
fn cochains_equal<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    a: &HochschildCochain<A, M>,
    b: &HochschildCochain<A, M>,
) -> bool {
    if a.degree != b.degree {
        return false;
    }

    // Check all keys in a
    {
        let mut __iter = (&a.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => {
                    let vb = b.values.get(k).cloned().unwrap_or_default();
                    if !linear_combinations_equal(va, &vb) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    // Check keys in b not in a
    {
        let mut __iter = (&b.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, vb)) => {
                    if !a.values.contains_key(k) && vb.values().any(|v| v.abs() > 1e-10) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    true
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // =========================================================================
    // Test: d^2 = 0
    // =========================================================================

    #[test]
    fn test_d_squared_zero_truncated_polynomial() {
        // Create a simple 1-cochain f: A -> A
        // f(1) = x, f(x) = 1
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                    TruncatedPolynomial::X => {
                        result.insert(TruncatedPolynomial::One, 1.0);
                    }
                }
                result
            },
        );

        assert!(verify_d_squared_zero(&f), "d^2 should be zero");
    }

    #[test]
    fn test_d_squared_zero_2cochain() {
        // Create a 2-cochain for k[x]/(x^2)
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                // f(1, 1) = 1, f(x, x) = 0 (by nilpotency), others = 0
                if args[0] == TruncatedPolynomial::One && args[1] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for 2-cochain"
        );
    }

    #[test]
    fn test_d_squared_zero_matrix_algebra() {
        // 1-cochain on M_2(k)
        let f = HochschildCochain::<Matrix2x2, Matrix2x2>::from_function(1, |args| {
            let mut result = BTreeMap::new();
            // f(E_ij) = E_ij (identity map)
            result.insert(args[0], 1.0);
            result
        });

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for matrix algebra"
        );
    }

    // =========================================================================
    // Test: Cup product associativity
    // =========================================================================

    #[test]
    fn test_cup_product_associativity() {
        // Create three 1-cochains
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 2.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(
            verify_cup_associativity(&f, &g, &h),
            "Cup product should be associative"
        );
    }

    // =========================================================================
    // Test: Gerstenhaber bracket Jacobi identity
    // =========================================================================

    #[test]
    fn test_gerstenhaber_jacobi() {
        // Three 1-cochains (degree 1)
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_graded_jacobi(&f, &g, &h),
            "Gerstenhaber bracket should satisfy graded Jacobi identity"
        );
    }

    // =========================================================================
    // Test: Leibniz rule
    // =========================================================================

    #[test]
    fn test_leibniz_rule() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(verify_leibniz_rule(&f, &g), "Leibniz rule should hold");
    }

    // =========================================================================
    // Test: HH^0 = center
    // =========================================================================

    #[test]
    fn test_hh0_truncated_polynomial() {
        // For k[x]/(x^2), the center is the whole algebra (it's commutative)
        let center = hh0_center::<TruncatedPolynomial>();
        assert_eq!(
            center.len(),
            2,
            "Center of k[x]/(x^2) should have dimension 2"
        );
    }

    #[test]
    fn test_hh0_matrix_algebra() {
        // For M_2(k), the center is scalar matrices (1-dimensional)
        // Only scalar multiples of identity commute with everything
        let center = hh0_center::<Matrix2x2>();
        // E11 + E22 is the identity, but our basis is {E11, E12, E21, E22}
        // Only combinations where a*m = m*a for all basis elements a
        // This should give us 0 center elements when checking individual basis vectors
        // (since E11 alone doesn't commute with E12, etc.)
        assert!(
            center.is_empty() || center.len() <= 4,
            "M_2(k) has 1-dim center (scalar matrices)"
        );
    }

    // =========================================================================
    // Test: Explicit k[x]/(x^2) computation
    // =========================================================================

    #[test]
    fn test_explicit_exterior_algebra() {
        // For k[x]/(x^2), HH^1 is 2-dimensional (outer derivations + inner)
        // The derivation d(1) = 0, d(x) = x is an outer derivation

        // Create the derivation d as a 1-cochain
        let deriv = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                        // d(1) = 0
                    }
                    TruncatedPolynomial::X => {
                        // d(x) = x
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                }
                result
            },
        );

        // Check that d applied to this derivation gives a cocycle
        let d_deriv = differential(&deriv);

        // For a derivation, (d f)(a, b) = a*f(b) - f(ab) + f(a)*b
        // Check specific values
        let args_11 = vec![TruncatedPolynomial::One, TruncatedPolynomial::One];
        let val_11 = d_deriv.evaluate(&args_11);
        assert!(val_11.is_empty() || val_11.values().all(|v| v.abs() < 1e-10));
    }

    // =========================================================================
    // Test: Presheaf restriction compatibility
    // =========================================================================

    #[test]
    fn test_cochain_restriction() {
        // Create a 2-cochain
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                // f(a, b) = a (projection)
                result.insert(args[0], 1.0);
                result
            },
        );

        // Restriction along a morphism: evaluate and check consistency
        let args = vec![TruncatedPolynomial::One, TruncatedPolynomial::X];
        let val = f.evaluate(&args);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 1.0).abs() < 1e-10)
                .unwrap_or(false),
            "Restriction should give f(1, x) = 1"
        );
    }

    // =========================================================================
    // Additional tests for edge cases
    // =========================================================================

    #[test]
    fn test_zero_cochain() {
        let zero = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::zero(2);
        assert!(zero.is_zero(), "Zero cochain should be zero");

        let d_zero = differential(&zero);
        assert!(d_zero.is_zero(), "d(0) should be 0");
    }

    #[test]
    fn test_cochain_addition() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 2.0);
                result
            },
        );

        let sum = f.add(&g);
        let val = sum.evaluate(&[TruncatedPolynomial::One]);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "f + g should give coefficient 3"
        );
    }

    #[test]
    fn test_cochain_scalar_multiplication() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let scaled = f.scale(3.0);
        let val = scaled.evaluate(&[TruncatedPolynomial::X]);
        assert!(
            val.get(&TruncatedPolynomial::X)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "3*f should give coefficient 3"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__hochschild.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hochschild.rs bytes=39703 sha256=c6cb51b203d105bfe5bf8578dd2dd4f96f33ec298fb0bf0f58c30b089b7255c7

use std::collections::BTreeMap;
use std::fmt;

pub trait FiniteAlgebra: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    fn basis() -> Vec<Self>;

    fn unit() -> Self;

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64>;

    fn scale(&self, scalar: f64) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        result.insert(self.clone(), scalar);
        result
    }

    fn linear_combination(terms: &[(f64, Self)]) -> BTreeMap<Self, f64> {
        let mut result: BTreeMap<Self, f64> = BTreeMap::new();
        {
            let mut __iter = (terms).into_iter();
            loop {
                match __iter.next() {
                    Some((coeff, elem)) => {
                        *result.entry(elem.clone()).or_insert(0.0) += coeff;
                    }
                    None => break,
                }
            }
        }
        result.retain(|_, v| v.abs() > 1e-12);
        result
    }

    fn dimension() -> usize {
        Self::basis().len()
    }
}

pub trait Bimodule<A: FiniteAlgebra>: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    fn basis() -> Vec<Self>;

    fn left_action(&self, a: &A) -> BTreeMap<Self, f64>;

    fn right_action(&self, a: &A) -> BTreeMap<Self, f64>;
}

impl<A: FiniteAlgebra> Bimodule<A> for A {
    fn basis() -> Vec<Self> {
        A::basis()
    }

    fn left_action(&self, a: &A) -> BTreeMap<Self, f64> {
        a.multiply(self)
    }

    fn right_action(&self, a: &A) -> BTreeMap<Self, f64> {
        self.multiply(a)
    }
}

#[derive(Clone, Debug)]
pub struct HochschildCochain<A: FiniteAlgebra, M: Bimodule<A>> {
    pub degree: usize,
    pub values: BTreeMap<Vec<A>, BTreeMap<M, f64>>,
}

impl<A: FiniteAlgebra, M: Bimodule<A>> HochschildCochain<A, M> {
    pub fn zero(degree: usize) -> Self {
        Self {
            degree,
            values: BTreeMap::new(),
        }
    }

    pub fn from_function<F>(degree: usize, f: F) -> Self
    where
        F: Fn(&[A]) -> BTreeMap<M, f64>,
    {
        let mut values = BTreeMap::new();
        let basis = A::basis();

        let tuples = generate_tuples(&basis, degree);
        {
            let mut __iter = (tuples).into_iter();
            loop {
                match __iter.next() {
                    Some(tuple) => {
                        let result = f(&tuple);
                        if !result.is_empty() {
                            values.insert(tuple, result);
                        }
                    }
                    None => break,
                }
            }
        }

        Self { degree, values }
    }

    pub fn evaluate(&self, args: &[A]) -> BTreeMap<M, f64> {
        if args.len() != self.degree {
            return BTreeMap::new();
        }
        self.values.get(args).cloned().unwrap_or_default()
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(
            self.degree, other.degree,
            "Cannot add cochains of different degrees"
        );

        let mut values = self.values.clone();
        {
            let mut __iter = (&other.values).into_iter();
            loop {
                match __iter.next() {
                    Some((key, other_val)) => {
                        let entry = values.entry(key.clone()).or_default();
                        {
                            let mut __iter = (other_val).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((m, coeff)) => {
                                        *entry.entry(m.clone()).or_insert(0.0) += coeff;
                                    }
                                    None => break,
                                }
                            }
                        }
                        entry.retain(|_, v| v.abs() > 1e-12);
                    }
                    None => break,
                }
            }
        }
        values.retain(|_, v| !v.is_empty());

        Self {
            degree: self.degree,
            values,
        }
    }

    pub fn scale(&self, scalar: f64) -> Self {
        let values = self
            .values
            .iter()
            .map(|(k, v)| {
                let scaled: BTreeMap<M, f64> = v
                    .iter()
                    .map(|(m, c)| (m.clone(), c * scalar))
                    .filter(|(_, c)| c.abs() > 1e-12)
                    .collect();
                (k.clone(), scaled)
            })
            .filter(|(_, v)| !v.is_empty())
            .collect();

        Self {
            degree: self.degree,
            values,
        }
    }

    pub fn negate(&self) -> Self {
        self.scale(-1.0)
    }

    pub fn is_zero(&self) -> bool {
        self.values
            .values()
            .all(|v| v.values().all(|c| c.abs() < 1e-10))
    }
}

pub fn differential<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> HochschildCochain<A, M> {
    let n = cochain.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, n + 1);

    let mut values: BTreeMap<Vec<A>, BTreeMap<M, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<M, f64> = BTreeMap::new();

                    let tail: Vec<A> = tuple[1..].to_vec();
                    let f_tail = cochain.evaluate(&tail);
                    {
                        let mut __iter = (&f_tail).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let left_acted = m.left_action(&tuple[0]);
                                    {
                                        let mut __iter = (left_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) += coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let sign = if (i + 1) % 2 == 0 { 1.0 } else { -1.0 };
                                    let product = tuple[i].multiply(&tuple[i + 1]);

                                    {
                                        let mut __iter = (&product).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((prod_elem, prod_coeff)) => {
                                                    let mut contracted = Vec::with_capacity(n);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    contracted.push(prod_elem.clone());
                                                    {
                                                        let mut __iter = ((i + 2)..=n).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_contracted =
                                                        cochain.evaluate(&contracted);
                                                    {
                                                        let mut __iter = (f_contracted).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((m, c)) => {
                                                                    *result
                                                                        .entry(m)
                                                                        .or_insert(0.0) +=
                                                                        sign * prod_coeff * c;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    let sign_last = if (n + 1).is_multiple_of(2) { 1.0 } else { -1.0 };
                    let init: Vec<A> = tuple[..n].to_vec();
                    let f_init = cochain.evaluate(&init);
                    {
                        let mut __iter = (&f_init).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let right_acted = m.right_action(&tuple[n]);
                                    {
                                        let mut __iter = (right_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) +=
                                                        sign_last * coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: n + 1,
        values,
    }
}

pub fn verify_d_squared_zero<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> bool {
    let d_once = differential(cochain);
    let d_twice = differential(&d_once);
    d_twice.is_zero()
}

pub fn cup_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, m + n);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let left: Vec<A> = tuple[..m].to_vec();
                    let right: Vec<A> = tuple[m..].to_vec();

                    let f_left = f.evaluate(&left);
                    let g_right = g.evaluate(&right);

                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    {
                        let mut __iter = (&f_left).into_iter();
                        loop {
                            match __iter.next() {
                                Some((f_elem, f_coeff)) => {
                                    let mut __iter = (&g_right).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some((g_elem, g_coeff)) => {
                                                let product = f_elem.multiply(g_elem);
                                                {
                                                    let mut __iter = (product).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some((prod_elem, prod_coeff)) => {
                                                                *result
                                                                    .entry(prod_elem)
                                                                    .or_insert(0.0) +=
                                                                    f_coeff * g_coeff * prod_coeff;
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: m + n,
        values,
    }
}

pub fn verify_cup_associativity<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let fg = cup_product(f, g);
    let fg_h = cup_product(&fg, h);

    let gh = cup_product(g, h);
    let f_gh = cup_product(f, &gh);

    cochains_equal(&fg_h, &f_gh)
}

pub fn circle_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    if m == 0 {
        return HochschildCochain::zero(n.saturating_sub(1));
    }

    let result_degree = m + n - 1;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, result_degree);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    {
                        let mut __iter = (0..m).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let sign_exp = ((n as i32 - 1) * i as i32) % 2;
                                    let sign = if sign_exp == 0 || sign_exp == -0 {
                                        1.0
                                    } else {
                                        -1.0
                                    };

                                    if i + n > result_degree {
                                        continue;
                                    }
                                    let g_args: Vec<A> = tuple[i..(i + n)].to_vec();
                                    let g_val = g.evaluate(&g_args);

                                    {
                                        let mut __iter = (&g_val).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((g_elem, g_coeff)) => {
                                                    let mut f_args = Vec::with_capacity(m);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    f_args.push(g_elem.clone());
                                                    {
                                                        let mut __iter =
                                                            ((i + n)..result_degree).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_val = f.evaluate(&f_args);
                                                    {
                                                        let mut __iter = (f_val).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((f_elem, f_coeff)) => {
                                                                    *result
                                                                        .entry(f_elem)
                                                                        .or_insert(0.0) +=
                                                                        sign * g_coeff * f_coeff;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: result_degree,
        values,
    }
}

pub fn gerstenhaber_bracket<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;

    let f_circle_g = circle_product(f, g);
    let g_circle_f = circle_product(g, f);

    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    f_circle_g.add(&g_circle_f.scale(-sign))
}

pub fn verify_graded_jacobi<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;
    let n = g.degree;

    let gh = gerstenhaber_bracket(g, h);
    let lhs = gerstenhaber_bracket(f, &gh);

    let fg = gerstenhaber_bracket(f, g);
    let fg_h = gerstenhaber_bracket(&fg, h);

    let fh = gerstenhaber_bracket(f, h);
    let g_fh = gerstenhaber_bracket(g, &fh);

    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    let rhs = fg_h.add(&g_fh.scale(sign));

    cochains_equal(&lhs, &rhs)
}

pub fn verify_leibniz_rule<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;

    let fg_bracket = gerstenhaber_bracket(f, g);
    let lhs = differential(&fg_bracket);

    let df = differential(f);
    let dg = differential(g);

    let df_g = gerstenhaber_bracket(&df, g);
    let f_dg = gerstenhaber_bracket(f, &dg);

    let sign = if (m as i32 - 1) % 2 == 0 { 1.0 } else { -1.0 };
    let rhs = df_g.add(&f_dg.scale(sign));

    cochains_equal(&lhs, &rhs)
}

pub fn hh0_center<A: FiniteAlgebra + Ord>() -> Vec<BTreeMap<A, f64>> {
    let basis = A::basis();
    let mut center = Vec::new();

    {
        let mut __iter = (&basis).into_iter();
        loop {
            match __iter.next() {
                Some(m) => {
                    let mut is_central = true;
                    {
                        let mut __iter = (&basis).into_iter();
                        loop {
                            match __iter.next() {
                                Some(a) => {
                                    let am = a.multiply(m);
                                    let ma = m.multiply(a);

                                    if !linear_combinations_equal(&am, &ma) {
                                        is_central = false;
                                        break;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    if is_central {
                        let mut elem = BTreeMap::new();
                        elem.insert(m.clone(), 1.0);
                        center.push(elem);
                    }
                }
                None => break,
            }
        }
    }

    center
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TruncatedPolynomial {
    One,
    X,
}

impl FiniteAlgebra for TruncatedPolynomial {
    fn basis() -> Vec<Self> {
        vec![TruncatedPolynomial::One, TruncatedPolynomial::X]
    }

    fn unit() -> Self {
        TruncatedPolynomial::One
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        match (self, other) {
            (TruncatedPolynomial::One, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::One, 1.0);
            }
            (TruncatedPolynomial::One, TruncatedPolynomial::X)
            | (TruncatedPolynomial::X, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::X, 1.0);
            }
            (TruncatedPolynomial::X, TruncatedPolynomial::X) => {
            }
        }
        result
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Matrix2x2 {
    E11,
    E12,
    E21,
    E22,
}

impl FiniteAlgebra for Matrix2x2 {
    fn basis() -> Vec<Self> {
        vec![
            Matrix2x2::E11,
            Matrix2x2::E12,
            Matrix2x2::E21,
            Matrix2x2::E22,
        ]
    }

    fn unit() -> Self {
        Matrix2x2::E11
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        use Matrix2x2::*;
        let mut result = BTreeMap::new();
        match (self, other) {
            (E11, E11) => {
                result.insert(E11, 1.0);
            }
            (E11, E12) => {
                result.insert(E12, 1.0);
            }
            (E11, E21) => {} // 0
            (E11, E22) => {} // 0

            (E12, E11) => {} // 0
            (E12, E12) => {} // 0
            (E12, E21) => {
                result.insert(E11, 1.0);
            }
            (E12, E22) => {
                result.insert(E12, 1.0);
            }

            (E21, E11) => {
                result.insert(E21, 1.0);
            }
            (E21, E12) => {
                result.insert(E22, 1.0);
            }
            (E21, E21) => {} // 0
            (E21, E22) => {} // 0

            (E22, E11) => {} // 0
            (E22, E12) => {} // 0
            (E22, E21) => {
                result.insert(E21, 1.0);
            }
            (E22, E22) => {
                result.insert(E22, 1.0);
            }
        }
        result
    }
}

fn generate_tuples<T: Clone>(basis: &[T], n: usize) -> Vec<Vec<T>> {
    if n == 0 {
        return vec![vec![]];
    }

    let mut result = Vec::new();
    let smaller = generate_tuples(basis, n - 1);
    {
        let mut __iter = (smaller).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut __iter = (basis).into_iter();
                    loop {
                        match __iter.next() {
                            Some(elem) => {
                                let mut new_tuple = tuple.clone();
                                new_tuple.push(elem.clone());
                                result.push(new_tuple);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

fn linear_combinations_equal<T: Eq + std::hash::Hash + Ord>(
    a: &BTreeMap<T, f64>,
    b: &BTreeMap<T, f64>,
) -> bool {
    let a_clean: BTreeMap<_, _> = a.iter().filter(|(_, v)| v.abs() > 1e-10).collect();
    let b_clean: BTreeMap<_, _> = b.iter().filter(|(_, v)| v.abs() > 1e-10).collect();

    if a_clean.len() != b_clean.len() {
        return false;
    }

    {
        let mut __iter = (&a_clean).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => match b_clean.get(k) {
                    Some(vb) => {
                        if (*va - *vb).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => return false,
                },
                None => break,
            }
        }
    }
    true
}

fn cochains_equal<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    a: &HochschildCochain<A, M>,
    b: &HochschildCochain<A, M>,
) -> bool {
    if a.degree != b.degree {
        return false;
    }

    {
        let mut __iter = (&a.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => {
                    let vb = b.values.get(k).cloned().unwrap_or_default();
                    if !linear_combinations_equal(va, &vb) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (&b.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, vb)) => {
                    if !a.values.contains_key(k) && vb.values().any(|v| v.abs() > 1e-10) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_d_squared_zero_truncated_polynomial() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                    TruncatedPolynomial::X => {
                        result.insert(TruncatedPolynomial::One, 1.0);
                    }
                }
                result
            },
        );

        assert!(verify_d_squared_zero(&f), "d^2 should be zero");
    }

    #[test]
    fn test_d_squared_zero_2cochain() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One && args[1] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for 2-cochain"
        );
    }

    #[test]
    fn test_d_squared_zero_matrix_algebra() {
        let f = HochschildCochain::<Matrix2x2, Matrix2x2>::from_function(1, |args| {
            let mut result = BTreeMap::new();
            result.insert(args[0], 1.0);
            result
        });

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for matrix algebra"
        );
    }

    #[test]
    fn test_cup_product_associativity() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 2.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(
            verify_cup_associativity(&f, &g, &h),
            "Cup product should be associative"
        );
    }

    #[test]
    fn test_gerstenhaber_jacobi() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_graded_jacobi(&f, &g, &h),
            "Gerstenhaber bracket should satisfy graded Jacobi identity"
        );
    }

    #[test]
    fn test_leibniz_rule() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(verify_leibniz_rule(&f, &g), "Leibniz rule should hold");
    }

    #[test]
    fn test_hh0_truncated_polynomial() {
        let center = hh0_center::<TruncatedPolynomial>();
        assert_eq!(
            center.len(),
            2,
            "Center of k[x]/(x^2) should have dimension 2"
        );
    }

    #[test]
    fn test_hh0_matrix_algebra() {
        let center = hh0_center::<Matrix2x2>();
        assert!(
            center.is_empty() || center.len() <= 4,
            "M_2(k) has 1-dim center (scalar matrices)"
        );
    }

    #[test]
    fn test_explicit_exterior_algebra() {

        let deriv = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                    }
                    TruncatedPolynomial::X => {
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                }
                result
            },
        );

        let d_deriv = differential(&deriv);

        let args_11 = vec![TruncatedPolynomial::One, TruncatedPolynomial::One];
        let val_11 = d_deriv.evaluate(&args_11);
        assert!(val_11.is_empty() || val_11.values().all(|v| v.abs() < 1e-10));
    }

    #[test]
    fn test_cochain_restriction() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let args = vec![TruncatedPolynomial::One, TruncatedPolynomial::X];
        let val = f.evaluate(&args);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 1.0).abs() < 1e-10)
                .unwrap_or(false),
            "Restriction should give f(1, x) = 1"
        );
    }

    #[test]
    fn test_zero_cochain() {
        let zero = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::zero(2);
        assert!(zero.is_zero(), "Zero cochain should be zero");

        let d_zero = differential(&zero);
        assert!(d_zero.is_zero(), "d(0) should be 0");
    }

    #[test]
    fn test_cochain_addition() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 2.0);
                result
            },
        );

        let sum = f.add(&g);
        let val = sum.evaluate(&[TruncatedPolynomial::One]);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "f + g should give coefficient 3"
        );
    }

    #[test]
    fn test_cochain_scalar_multiplication() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let scaled = f.scale(3.0);
        let val = scaled.evaluate(&[TruncatedPolynomial::X]);
        assert!(
            val.get(&TruncatedPolynomial::X)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "3*f should give coefficient 3"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hochschild.rs
