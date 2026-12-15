// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__linear.rs bytes=37451 sha256=978587bbacf0ff3e520e33893168169675cde26797f6549013c0a2e77b3fad9d
//! --- yaml
//! title: l097_linear
//! file_name: l097_linear.rs
//! file_location: omega_core/src/ascent/lambdas/l097_linear.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! absorbed_components:
//!   - quantum_master_functor.rs
//!
//! content_hash: 4a7ca8e7fabde032846d3e1e5e788e86fc4d5666f53b0b4c5ceee1b4ce2ae8c8
//! version: 1
//! ---
//! # QuantumToposFunctor
//!
//! Domain-specific functor for quantum mechanics.

use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

pub struct QuantumToposState {
    pub morphisms: f64,
    pub boundary: f64,
}

pub struct QuantumToposFunctor {
    pub scale_factor: f64,
}

impl TopologicalObstruction for QuantumToposFunctor {
    type DomainState = QuantumToposState;

    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        let value = state.morphisms;
        let bound = state.boundary;
        let max_limit = bound * self.scale_factor;
        (value - max_limit).max(0.0)
    }
}

impl QuantumToposFunctor {
    /// Enforces Fermionic Koszul signs natively at the topological level using W-nodes.
    /// Resource-sensitive operations (anti-commutation parity states) belong strictly to Linear Logic.
    pub fn inject_fermionic_crossings(
        diagram: &mut crate::ascent::lambdas::l097::zx::StringDiagram,
        site_nodes: &[Vec<usize>],
        nx: usize,
        ny: usize,
    ) {
        use crate::ascent::lambdas::l097::zx::SpiderType;

        {
            let mut __iter = (0..nx).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        {
                            let mut __iter = (0..ny).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(y) => {
                                        let current = site_nodes[x][y];

                                        // Hopping in +X direction
                                        if x + 1 < nx {
                                            let right = site_nodes[x + 1][y];
                                            let w_node = diagram.add_spider(SpiderType::W, 0.0);
                                            diagram.add_wire(current, w_node);
                                            diagram.add_wire(w_node, right);
                                        }

                                        // Hopping in +Y direction
                                        if y + 1 < ny {
                                            let up = site_nodes[x][y + 1];
                                            let w_node = diagram.add_spider(SpiderType::W, 0.0);
                                            diagram.add_wire(current, w_node);
                                            diagram.add_wire(w_node, up);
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
    }
}

// ===========================================================================
// Grassmann Algebra (absorbed from catkit/grassmann.rs — RULE 028.1)
// ===========================================================================
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Mul, Neg};

// ---------------------------------------------------------------------------
// 1. Parity: Z₂ grading
// ---------------------------------------------------------------------------

/// Z₂ parity — the fundamental grading of super-mathematics.
///
/// Even = bosonic sector, Odd = fermionic sector.
/// Composition is XOR: Odd * Odd = Even (two fermions make a boson).
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize, Default,
)]
pub enum Parity {
    #[default]
    Even,
    Odd,
}

impl Parity {
    #[inline]
    pub fn flip(self) -> Self {
        match self {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        }
    }

    /// Z₂ group operation (XOR).
    #[inline]
    pub fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Parity::Even, Parity::Even) | (Parity::Odd, Parity::Odd) => Parity::Even,
            _ => Parity::Odd,
        }
    }

    /// Sign factor: (-1)^parity.
    #[inline]
    pub fn sign(self) -> i8 {
        match self {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }

    /// From a count: even count → Even, odd count → Odd.
    #[inline]
    pub fn from_count(n: usize) -> Self {
        if n.is_multiple_of(2) {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    /// Koszul sign for swapping two graded elements: (-1)^{|a|·|b|}
    #[inline]
    pub fn koszul_sign(self, other: Parity) -> i8 {
        if self == Parity::Odd && other == Parity::Odd {
            -1
        } else {
            1
        }
    }
}

impl std::ops::Add for Parity {
    type Output = Parity;

    fn add(self, rhs: Self) -> Self::Output {
        self.compose(rhs)
    }
}

impl Mul for Parity {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.compose(rhs)
    }
}

impl fmt::Display for Parity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Parity::Even => write!(f, "Even"),
            Parity::Odd => write!(f, "Odd"),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. GrassmannMonomial — a product of generators with coefficient
// ---------------------------------------------------------------------------

/// A monomial in the Grassmann algebra: `coeff × θ_{i₁} ∧ θ_{i₂} ∧ ... ∧ θ_{iₖ}`.
///
/// **Invariant**: `generators` is sorted ascending with no duplicates.
/// If a generator would appear twice, the monomial is zero (θ² = 0).
/// The sign from sorting unsorted input is folded into `coefficient`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannMonomial {
    /// Coefficient (real-valued; use GrassmannMonomialC for complex).
    pub coefficient: f64,
    /// Sorted, duplicate-free list of generator indices.
    pub generators: Vec<usize>,
}

impl GrassmannMonomial {
    /// Create a monomial from an unsorted list of generators.
    /// Returns `None` if any generator is repeated (θ² = 0).
    pub fn from_generators(coefficient: f64, gens: &[usize]) -> Option<Self> {
        let mut sorted = gens.to_vec();
        sorted.sort();

        // Check for duplicates → θ² = 0.
        {
            let mut __iter = (sorted.windows(2)).into_iter();
            loop {
                match __iter.next() {
                    Some(w) => {
                        if w[0] == w[1] {
                            return None;
                        }
                    }
                    None => break,
                }
            }
        }

        // Count inversions to determine sign.
        let swaps = count_inversions(gens);
        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: coefficient * sign,
            generators: sorted,
        })
    }

    /// Scalar monomial (grade 0, no generators).
    pub fn scalar(c: f64) -> Self {
        Self {
            coefficient: c,
            generators: Vec::new(),
        }
    }

    /// Single generator: `coeff × θ_i`.
    pub fn generator(c: f64, i: usize) -> Self {
        Self {
            coefficient: c,
            generators: vec![i],
        }
    }

    /// Grade (number of generators in the product).
    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    /// Parity of this monomial.
    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

    /// Is this effectively zero?
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Wedge product: `self ∧ other`.
    /// Returns `None` if the result is zero (shared generators).
    pub fn wedge(&self, other: &Self) -> Option<Self> {
        // Check for common generators → zero.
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

        // Merge sorted lists, counting interleaving swaps for sign.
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
                    // Each element from `other` passes over remaining elements in `self`.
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

impl fmt::Display for GrassmannMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            write!(f, "{}", self.coefficient)
        } else {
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
}

// ---------------------------------------------------------------------------
// 3. GrassmannNumber — a full element (sum of monomials)
// ---------------------------------------------------------------------------

/// A Grassmann number: linear combination of monomials.
///
/// Represents: `Σ_k coeff_k × θ_{i₁}^{(k)} ∧ ... ∧ θ_{iₙ}^{(k)}`
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannNumber {
    pub terms: Vec<GrassmannMonomial>,
}

impl GrassmannNumber {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn scalar(c: f64) -> Self {
        Self {
            terms: vec![GrassmannMonomial::scalar(c)],
        }
    }

    pub fn from_monomial(m: GrassmannMonomial) -> Self {
        Self { terms: vec![m] }
    }

    /// Single generator: `c × θ_i`.
    pub fn generator(c: f64, i: usize) -> Self {
        Self::from_monomial(GrassmannMonomial::generator(c, i))
    }

    /// Wedge product of two Grassmann numbers.
    pub fn wedge(&self, other: &Self) -> Self {
        let mut result = Vec::new();
        {
            let mut __iter = (&self.terms).into_iter();
            loop {
                match __iter.next() {
                    Some(m1) => {
                        let mut __iter = (&other.terms).into_iter();
                        loop {
                            match __iter.next() {
                                Some(m2) => {
                                    if let Some(product) = m1.wedge(m2) {
                                        if !product.is_zero() {
                                            result.push(product);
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
        let mut g = Self { terms: result };
        g.simplify();
        g
    }

    /// Simplify by combining monomials with the same generator set.
    pub fn simplify(&mut self) {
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
            .map(|(gens, coeff)| GrassmannMonomial {
                coefficient: coeff,
                generators: gens,
            })
            .collect();

        // Sort by generator set for deterministic output.
        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    /// Extract the scalar part (grade-0 component).
    pub fn scalar_part(&self) -> f64 {
        self.terms
            .iter()
            .filter(|m| m.generators.is_empty())
            .map(|m| m.coefficient)
            .sum()
    }

    /// Berezin integration: extract the top-degree coefficient.
    ///
    /// For `n_vars` Grassmann variables, this extracts the coefficient of
    /// `θ_0 ∧ θ_1 ∧ ... ∧ θ_{n-1}` — the unique top-degree monomial.
    ///
    /// This is the type-level destructor: it **consumes** all Grassmann
    /// variables and produces a scalar.
    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms
            .iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }

    /// Number of terms.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Is this the zero element?
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Decompose into even (body) and odd (soul) parts.
    pub fn decompose(&self) -> (Self, Self) {
        let even: Vec<_> = self
            .terms
            .iter()
            .filter(|m| m.parity() == Parity::Even)
            .cloned()
            .collect();
        let odd: Vec<_> = self
            .terms
            .iter()
            .filter(|m| m.parity() == Parity::Odd)
            .cloned()
            .collect();
        (Self { terms: even }, Self { terms: odd })
    }
}

impl Add for GrassmannNumber {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut terms = self.terms;
        terms.extend(rhs.terms);
        let mut g = Self { terms };
        g.simplify();
        g
    }
}

impl Neg for GrassmannNumber {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            terms: self
                .terms
                .into_iter()
                .map(|m| GrassmannMonomial {
                    coefficient: -m.coefficient,
                    generators: m.generators,
                })
                .collect(),
        }
    }
}

impl Mul for GrassmannNumber {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.wedge(&rhs)
    }
}

impl fmt::Display for GrassmannNumber {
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

// ---------------------------------------------------------------------------
// 4. Fermionic determinant via Grassmann integration
// ---------------------------------------------------------------------------

/// Compute det(K) via Grassmann integration for an n×n matrix K.
///
/// Uses the identity: `det(K) = ∫ ∏ dθ̄_i dθ_i exp(Σ_{ij} θ̄_i K_{ij} θ_j)`
///
/// For small matrices this is exact (no sign problem!). The signs are
/// tracked algebraically through the wedge product.
///
/// Complexity: O(n! × n) — exact but exponential. This is the baseline
/// against which sign-free methods must be compared.
pub fn grassmann_determinant(matrix: &[Vec<f64>]) -> f64 {
    let n = matrix.len();
    if n == 0 {
        return 1.0;
    }

    // Build the Grassmann number: Σ_{ij} θ̄_i K_{ij} θ_j
    // θ̄_i has index i, θ_j has index n + j.
    // We need the top-degree term of the "exponential" (which for
    // Grassmann numbers truncates to a finite polynomial).
    //
    // For the bilinear form θ̄ K θ, the Berezin integral gives det(K).
    // We compute this via permutation expansion.

    let mut det = 0.0;
    let perms = permutations(n);

    {
        let mut __iter = (&perms).into_iter();
        loop {
            match __iter.next() {
                Some(perm) => {
                    let sign = permutation_sign(perm);
                    let mut product = 1.0;
                    {
                        let mut __iter = (perm.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((i, &pi)) => {
                                    product *= matrix[i][pi];
                                }
                                None => break,
                            }
                        }
                    }
                    det += sign as f64 * product;
                }
                None => break,
            }
        }
    }

    det
}

// ---------------------------------------------------------------------------
// 5. Utility: inversion counting, permutations
// ---------------------------------------------------------------------------

/// Count inversions in a slice (number of pairs where earlier > later).
fn count_inversions(arr: &[usize]) -> usize {
    let mut count = 0;
    {
        let mut __iter = (0..arr.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..arr.len()).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if arr[i] > arr[j] {
                                    count += 1;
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
    count
}

/// Sign of a permutation: +1 or -1.
pub fn permutation_sign(perm: &[usize]) -> i8 {
    let inversions = count_inversions(perm);
    if inversions.is_multiple_of(2) {
        1
    } else {
        -1
    }
}

/// Generate all permutations of [0, 1, ..., n-1].
/// Only practical for small n (≤ ~10).
fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut result = Vec::new();
    let mut current: Vec<usize> = (0..n).collect();
    loop {
        result.push(current.clone());
        if !next_permutation(&mut current) {
            break;
        }
    }
    result
}

/// Generate next lexicographic permutation in-place. Returns false if wrapped.
fn next_permutation(arr: &mut [usize]) -> bool {
    let n = arr.len();
    if n <= 1 {
        return false;
    }

    let mut i = n - 1;
    loop {
        if !(i > 0 && arr[i - 1] >= arr[i]) {
            break;
        }
        {
            i -= 1;
        }
    }
    if i == 0 {
        return false;
    }

    let mut j = n - 1;
    loop {
        if !(arr[j] <= arr[i - 1]) {
            break;
        }
        {
            j -= 1;
        }
    }
    arr.swap(i - 1, j);
    arr[i..].reverse();
    true
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_algebra() {
        assert_eq!(Parity::Even * Parity::Even, Parity::Even);
        assert_eq!(Parity::Even * Parity::Odd, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Even, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Odd, Parity::Even);
    }

    #[test]
    fn test_nilpotency() {
        // θ₀ ∧ θ₀ = 0
        assert!(GrassmannMonomial::from_generators(1.0, &[0, 0]).is_none());
    }

    #[test]
    fn test_anticommutativity() {
        // θ₀ ∧ θ₁ = -θ₁ ∧ θ₀
        let m1 = GrassmannMonomial::from_generators(1.0, &[0, 1]).unwrap();
        let m2 = GrassmannMonomial::from_generators(1.0, &[1, 0]).unwrap();

        assert_eq!(m1.generators, vec![0, 1]);
        assert_eq!(m2.generators, vec![0, 1]);
        assert!((m1.coefficient + m2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_product() {
        let a = GrassmannMonomial::generator(2.0, 0);
        let b = GrassmannMonomial::generator(3.0, 1);
        let ab = a.wedge(&b).unwrap();

        assert_eq!(ab.generators, vec![0, 1]);
        assert!((ab.coefficient - 6.0).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_overlap_zero() {
        let a = GrassmannMonomial::generator(1.0, 0);
        let b = GrassmannMonomial::generator(1.0, 0);
        assert!(a.wedge(&b).is_none());
    }

    #[test]
    fn test_grassmann_number_algebra() {
        // (1 + θ₀)(1 + θ₁) = 1 + θ₀ + θ₁ + θ₀θ₁
        let a = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 0);
        let b = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 1);
        let product = a * b;

        assert_eq!(product.terms.len(), 4);
        assert!((product.scalar_part() - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_berezin_integration() {
        // ∫dθ₁dθ₀ (3·θ₀·θ₁ + 5) = 3
        let g = GrassmannNumber::from_monomial(
            GrassmannMonomial::from_generators(3.0, &[0, 1]).unwrap(),
        ) + GrassmannNumber::scalar(5.0);

        assert!((g.berezin_integrate(2) - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_grassmann_determinant_2x2() {
        // det([[a, b], [c, d]]) = ad - bc
        let m = vec![vec![3.0, 1.0], vec![2.0, 4.0]];
        let det = grassmann_determinant(&m);
        assert!((det - 10.0).abs() < 1e-10); // 3*4 - 1*2 = 10
    }

    #[test]
    fn test_grassmann_determinant_3x3() {
        let m = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0], // Not 9, so det != 0.
        ];
        let det = grassmann_determinant(&m);
        // det = 1(50-48) - 2(40-42) + 3(32-35) = 2 + 4 - 9 = -3
        assert!((det - (-3.0)).abs() < 1e-10);
    }

    #[test]
    fn test_permutation_sign() {
        assert_eq!(permutation_sign(&[0, 1, 2]), 1); // identity: even
        assert_eq!(permutation_sign(&[1, 0, 2]), -1); // one swap: odd
        assert_eq!(permutation_sign(&[2, 0, 1]), 1); // cyclic: even
    }

    #[test]
    fn test_grassmann_display() {
        let g = GrassmannNumber::scalar(2.0) + GrassmannNumber::generator(3.0, 1);
        let s = format!("{}", g);
        assert!(!s.is_empty());
    }
}

// ===========================================================================
// Sign Tracker (absorbed from catkit/sign_tracker.rs — RULE 028.1)
// ===========================================================================
// serde already imported above

// Parity is defined above in this same file (Grassmann section)

// ---------------------------------------------------------------------------
// 1. Type-level sign (compile-time)
// ---------------------------------------------------------------------------

/// Type-level positive sign (+1).
pub struct SignPos;

/// Type-level negative sign (-1).
pub struct SignNeg;

/// Sign composition at the type level.
pub trait SignCompose<Rhs> {
    type Output;
}

impl SignCompose<SignPos> for SignPos {
    type Output = SignPos;
}
impl SignCompose<SignNeg> for SignPos {
    type Output = SignNeg;
}
impl SignCompose<SignPos> for SignNeg {
    type Output = SignNeg;
}
impl SignCompose<SignNeg> for SignNeg {
    type Output = SignPos;
}

/// Convert a type-level sign to a runtime value.
pub trait SignValue {
    fn value() -> i8;
}

impl SignValue for SignPos {
    fn value() -> i8 {
        1
    }
}
impl SignValue for SignNeg {
    fn value() -> i8 {
        -1
    }
}

// ---------------------------------------------------------------------------
// 2. SignAccumulator — runtime tracking for dynamic chains
// ---------------------------------------------------------------------------

/// Accumulates signs through a dynamic chain of fermionic operations.
///
/// Used when the composition structure isn't known at compile time
/// (e.g., runtime-constructed pipelines, Monte Carlo sampling).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SignAccumulator {
    /// Current accumulated sign (Z2 ring element).
    sign: Parity,
    /// Number of odd-parity factors incorporated.
    odd_count: u32,
    /// Number of sign flips from Koszul swaps.
    swap_flips: u32,
}

impl SignAccumulator {
    pub fn new() -> Self {
        Self {
            sign: Parity::Even,
            odd_count: 0,
            swap_flips: 0,
        }
    }

    /// Incorporate a factor with the given parity.
    ///
    /// Updates `odd_count` and derives `sign` from the parity of odd factors:
    /// - Even number of odd factors => Positive sign
    /// - Odd number of odd factors => Negative sign
    pub fn multiply(&mut self, parity: Parity) {
        if parity == Parity::Odd {
            self.odd_count += 1;
            // Derive sign from parity of odd_count: even => Even (positive), odd => Odd (negative)
            self.sign = if self.odd_count.is_multiple_of(2) {
                Parity::Even
            } else {
                Parity::Odd
            };
        }
    }

    /// Record a swap between two elements with given parities.
    /// Koszul sign rule: swapping two odd elements introduces a minus sign.
    pub fn record_swap(&mut self, p1: Parity, p2: Parity) {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            self.sign = self.sign.flip();
            self.swap_flips += 1;
        }
    }

    /// Explicit sign flip.
    pub fn flip(&mut self) {
        self.sign = self.sign.flip();
    }

    /// Current accumulated sign.
    pub fn current_sign(&self) -> Parity {
        self.sign
    }

    /// Current parity from odd_count.
    pub fn current_parity(&self) -> Parity {
        Parity::from_count(self.odd_count as usize)
    }

    /// Compose two accumulators.
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            odd_count: self.odd_count + other.odd_count,
            swap_flips: self.swap_flips + other.swap_flips,
        }
    }

    /// Total swap flips recorded.
    pub fn swap_flips(&self) -> u32 {
        self.swap_flips
    }

    /// Reset for a new computation.
    pub fn reset(&mut self) {
        self.sign = Parity::Even;
        self.odd_count = 0;
        self.swap_flips = 0;
    }
}

impl Default for SignAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 3. SignTraceData — integration with EpistemicTrace
// ---------------------------------------------------------------------------

/// Sign tracking metadata suitable for embedding in `EpistemicTrace`.
///
/// Enables detection of sign cancellation patterns (analogous to
/// `ConceptualAttractorLoop` in the epistemic sieve).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTraceData {
    /// Final accumulated sign.
    pub accumulated_sign: Parity,
    /// Number of odd-parity morphisms in the composition chain.
    pub odd_morphism_count: u32,
    /// Number of Koszul sign flips.
    pub koszul_flips: u32,
    /// Per-round sign snapshots.
    pub round_signs: Vec<SignSnapshot>,
}

/// Snapshot of sign state at a particular computation step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignSnapshot {
    pub step: u32,
    pub sign: Parity,
    pub parity: Parity,
    pub cause: String,
}

impl SignTraceData {
    pub fn from_accumulator(acc: &SignAccumulator, rounds: Vec<SignSnapshot>) -> Self {
        Self {
            accumulated_sign: acc.current_sign(),
            odd_morphism_count: acc.odd_count,
            koszul_flips: acc.swap_flips(),
            round_signs: rounds,
        }
    }

    /// Detect sign cancellation patterns.
    ///
    /// High alternation rate (signs flipping back and forth) indicates
    /// the kind of near-cancellation that makes the sign problem hard.
    pub fn cancellation_severity(&self) -> f64 {
        if self.round_signs.len() < 2 {
            return 0.0;
        }

        let alternations: usize = self
            .round_signs
            .windows(2)
            .filter(|w| w[0].sign != w[1].sign)
            .count();

        alternations as f64 / (self.round_signs.len() - 1) as f64
    }

    /// Is the cancellation pattern severe enough to flag?
    pub fn has_cancellation_pattern(&self) -> bool {
        self.cancellation_severity() > 0.6
    }
}

// ---------------------------------------------------------------------------
// 4. SignCancellationSignature — for EpistemicTrace integration
// ---------------------------------------------------------------------------

/// Classification of detected sign cancellation patterns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignCancellationPattern {
    /// High-frequency alternation (+,-,+,-,...).
    HighFrequencyOscillation,
    /// Near-exact cancellation of large terms.
    LargeTermCancellation,
    /// Topological obstruction (from cohomology).
    TopologicalObstruction,
    /// Koszul sign accumulation from operator ordering.
    KoszulAccumulation,
    /// No pattern detected.
    None,
}

/// Signature of a detected sign cancellation pattern.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignCancellationSignature {
    pub pattern: SignCancellationPattern,
    pub severity: f64,
    pub affected_steps: Vec<u32>,
}

impl SignCancellationSignature {
    /// Suggest a mitigation strategy based on the detected pattern.
    pub fn suggest_mitigation(&self) -> &'static str {
        match self.pattern {
            SignCancellationPattern::KoszulAccumulation => {
                "Try reordering operators to minimize swaps"
            }
            SignCancellationPattern::HighFrequencyOscillation => {
                "Consider meron cluster algorithm or sign decomposition"
            }
            SignCancellationPattern::LargeTermCancellation => {
                "Try complex-weight formulation or Lefschetz thimbles"
            }
            SignCancellationPattern::TopologicalObstruction => {
                "Factorize into sign-free subproblems via Mayer-Vietoris"
            }
            SignCancellationPattern::None => "No mitigation needed",
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests_2 {
    use super::*;

    #[test]
    fn test_accumulator_basic() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_sign_accumulator_multiply() {
        let mut acc = SignAccumulator::new();
        // Initial sign should be positive (Even)
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        // After one odd permutation, sign flips to Odd (negative)
        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);

        // After two odd permutations, sign returns to Even (positive)
        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        // Multiplying by Even parity should not change sign
        acc.multiply(Parity::Even);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        // Third odd factor => Odd sign
        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);
    }

    #[test]
    fn test_koszul_sign_rule() {
        let mut acc = SignAccumulator::new();

        // Swapping two odd (fermionic) elements → sign flip.
        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        // Swapping even × odd → no flip.
        acc.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        // Another odd × odd swap → back to positive.
        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_accumulator_compose() {
        let mut a = SignAccumulator::new();
        a.flip();

        let mut b = SignAccumulator::new();
        b.flip();

        let c = a.compose(&b);
        assert_eq!(c.current_sign(), Parity::Even); // Odd × Odd = Even
    }

    #[test]
    fn test_cancellation_detection() {
        let trace = SignTraceData {
            accumulated_sign: Parity::Even,
            odd_morphism_count: 4,
            koszul_flips: 4,
            round_signs: vec![
                SignSnapshot {
                    step: 0,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "init".into(),
                },
                SignSnapshot {
                    step: 1,
                    sign: Parity::Odd,
                    parity: Parity::Odd,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 2,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 3,
                    sign: Parity::Odd,
                    parity: Parity::Odd,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 4,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "swap".into(),
                },
            ],
        };

        assert!(trace.has_cancellation_pattern());
        assert!(trace.cancellation_severity() > 0.9);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__linear.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__linear.rs bytes=27018 sha256=7d67b69144573176d4493a1bcd0e321952f9810473b79527694d6ad2fbbdf4aa

use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

pub struct QuantumToposState {
    pub morphisms: f64,
    pub boundary: f64,
}

pub struct QuantumToposFunctor {
    pub scale_factor: f64,
}

impl TopologicalObstruction for QuantumToposFunctor {
    type DomainState = QuantumToposState;

    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        let value = state.morphisms;
        let bound = state.boundary;
        let max_limit = bound * self.scale_factor;
        (value - max_limit).max(0.0)
    }
}

impl QuantumToposFunctor {
    pub fn inject_fermionic_crossings(
        diagram: &mut crate::ascent::lambdas::l097::zx::StringDiagram,
        site_nodes: &[Vec<usize>],
        nx: usize,
        ny: usize,
    ) {
        use crate::ascent::lambdas::l097::zx::SpiderType;

        {
            let mut __iter = (0..nx).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        {
                            let mut __iter = (0..ny).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(y) => {
                                        let current = site_nodes[x][y];

                                        if x + 1 < nx {
                                            let right = site_nodes[x + 1][y];
                                            let w_node = diagram.add_spider(SpiderType::W, 0.0);
                                            diagram.add_wire(current, w_node);
                                            diagram.add_wire(w_node, right);
                                        }

                                        if y + 1 < ny {
                                            let up = site_nodes[x][y + 1];
                                            let w_node = diagram.add_spider(SpiderType::W, 0.0);
                                            diagram.add_wire(current, w_node);
                                            diagram.add_wire(w_node, up);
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
    }
}

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Mul, Neg};

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize, Default,
)]
pub enum Parity {
    #[default]
    Even,
    Odd,
}

impl Parity {
    #[inline]
    pub fn flip(self) -> Self {
        match self {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        }
    }

    #[inline]
    pub fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Parity::Even, Parity::Even) | (Parity::Odd, Parity::Odd) => Parity::Even,
            _ => Parity::Odd,
        }
    }

    #[inline]
    pub fn sign(self) -> i8 {
        match self {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }

    #[inline]
    pub fn from_count(n: usize) -> Self {
        if n.is_multiple_of(2) {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    #[inline]
    pub fn koszul_sign(self, other: Parity) -> i8 {
        if self == Parity::Odd && other == Parity::Odd {
            -1
        } else {
            1
        }
    }
}

impl std::ops::Add for Parity {
    type Output = Parity;

    fn add(self, rhs: Self) -> Self::Output {
        self.compose(rhs)
    }
}

impl Mul for Parity {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.compose(rhs)
    }
}

impl fmt::Display for Parity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Parity::Even => write!(f, "Even"),
            Parity::Odd => write!(f, "Odd"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannMonomial {
    pub coefficient: f64,
    pub generators: Vec<usize>,
}

impl GrassmannMonomial {
    pub fn from_generators(coefficient: f64, gens: &[usize]) -> Option<Self> {
        let mut sorted = gens.to_vec();
        sorted.sort();

        {
            let mut __iter = (sorted.windows(2)).into_iter();
            loop {
                match __iter.next() {
                    Some(w) => {
                        if w[0] == w[1] {
                            return None;
                        }
                    }
                    None => break,
                }
            }
        }

        let swaps = count_inversions(gens);
        let sign = if swaps.is_multiple_of(2) { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: coefficient * sign,
            generators: sorted,
        })
    }

    pub fn scalar(c: f64) -> Self {
        Self {
            coefficient: c,
            generators: Vec::new(),
        }
    }

    pub fn generator(c: f64, i: usize) -> Self {
        Self {
            coefficient: c,
            generators: vec![i],
        }
    }

    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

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

impl fmt::Display for GrassmannMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            write!(f, "{}", self.coefficient)
        } else {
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
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannNumber {
    pub terms: Vec<GrassmannMonomial>,
}

impl GrassmannNumber {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn scalar(c: f64) -> Self {
        Self {
            terms: vec![GrassmannMonomial::scalar(c)],
        }
    }

    pub fn from_monomial(m: GrassmannMonomial) -> Self {
        Self { terms: vec![m] }
    }

    pub fn generator(c: f64, i: usize) -> Self {
        Self::from_monomial(GrassmannMonomial::generator(c, i))
    }

    pub fn wedge(&self, other: &Self) -> Self {
        let mut result = Vec::new();
        {
            let mut __iter = (&self.terms).into_iter();
            loop {
                match __iter.next() {
                    Some(m1) => {
                        let mut __iter = (&other.terms).into_iter();
                        loop {
                            match __iter.next() {
                                Some(m2) => {
                                    if let Some(product) = m1.wedge(m2) {
                                        if !product.is_zero() {
                                            result.push(product);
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
        let mut g = Self { terms: result };
        g.simplify();
        g
    }

    pub fn simplify(&mut self) {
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
            .map(|(gens, coeff)| GrassmannMonomial {
                coefficient: coeff,
                generators: gens,
            })
            .collect();

        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    pub fn scalar_part(&self) -> f64 {
        self.terms
            .iter()
            .filter(|m| m.generators.is_empty())
            .map(|m| m.coefficient)
            .sum()
    }

    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms
            .iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn decompose(&self) -> (Self, Self) {
        let even: Vec<_> = self
            .terms
            .iter()
            .filter(|m| m.parity() == Parity::Even)
            .cloned()
            .collect();
        let odd: Vec<_> = self
            .terms
            .iter()
            .filter(|m| m.parity() == Parity::Odd)
            .cloned()
            .collect();
        (Self { terms: even }, Self { terms: odd })
    }
}

impl Add for GrassmannNumber {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut terms = self.terms;
        terms.extend(rhs.terms);
        let mut g = Self { terms };
        g.simplify();
        g
    }
}

impl Neg for GrassmannNumber {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            terms: self
                .terms
                .into_iter()
                .map(|m| GrassmannMonomial {
                    coefficient: -m.coefficient,
                    generators: m.generators,
                })
                .collect(),
        }
    }
}

impl Mul for GrassmannNumber {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.wedge(&rhs)
    }
}

impl fmt::Display for GrassmannNumber {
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

pub fn grassmann_determinant(matrix: &[Vec<f64>]) -> f64 {
    let n = matrix.len();
    if n == 0 {
        return 1.0;
    }

    let mut det = 0.0;
    let perms = permutations(n);

    {
        let mut __iter = (&perms).into_iter();
        loop {
            match __iter.next() {
                Some(perm) => {
                    let sign = permutation_sign(perm);
                    let mut product = 1.0;
                    {
                        let mut __iter = (perm.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((i, &pi)) => {
                                    product *= matrix[i][pi];
                                }
                                None => break,
                            }
                        }
                    }
                    det += sign as f64 * product;
                }
                None => break,
            }
        }
    }

    det
}

fn count_inversions(arr: &[usize]) -> usize {
    let mut count = 0;
    {
        let mut __iter = (0..arr.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..arr.len()).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if arr[i] > arr[j] {
                                    count += 1;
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
    count
}

pub fn permutation_sign(perm: &[usize]) -> i8 {
    let inversions = count_inversions(perm);
    if inversions.is_multiple_of(2) {
        1
    } else {
        -1
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut result = Vec::new();
    let mut current: Vec<usize> = (0..n).collect();
    loop {
        result.push(current.clone());
        if !next_permutation(&mut current) {
            break;
        }
    }
    result
}

fn next_permutation(arr: &mut [usize]) -> bool {
    let n = arr.len();
    if n <= 1 {
        return false;
    }

    let mut i = n - 1;
    loop {
        if !(i > 0 && arr[i - 1] >= arr[i]) {
            break;
        }
        {
            i -= 1;
        }
    }
    if i == 0 {
        return false;
    }

    let mut j = n - 1;
    loop {
        if !(arr[j] <= arr[i - 1]) {
            break;
        }
        {
            j -= 1;
        }
    }
    arr.swap(i - 1, j);
    arr[i..].reverse();
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_algebra() {
        assert_eq!(Parity::Even * Parity::Even, Parity::Even);
        assert_eq!(Parity::Even * Parity::Odd, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Even, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Odd, Parity::Even);
    }

    #[test]
    fn test_nilpotency() {
        assert!(GrassmannMonomial::from_generators(1.0, &[0, 0]).is_none());
    }

    #[test]
    fn test_anticommutativity() {
        let m1 = GrassmannMonomial::from_generators(1.0, &[0, 1]).unwrap();
        let m2 = GrassmannMonomial::from_generators(1.0, &[1, 0]).unwrap();

        assert_eq!(m1.generators, vec![0, 1]);
        assert_eq!(m2.generators, vec![0, 1]);
        assert!((m1.coefficient + m2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_product() {
        let a = GrassmannMonomial::generator(2.0, 0);
        let b = GrassmannMonomial::generator(3.0, 1);
        let ab = a.wedge(&b).unwrap();

        assert_eq!(ab.generators, vec![0, 1]);
        assert!((ab.coefficient - 6.0).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_overlap_zero() {
        let a = GrassmannMonomial::generator(1.0, 0);
        let b = GrassmannMonomial::generator(1.0, 0);
        assert!(a.wedge(&b).is_none());
    }

    #[test]
    fn test_grassmann_number_algebra() {
        let a = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 0);
        let b = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 1);
        let product = a * b;

        assert_eq!(product.terms.len(), 4);
        assert!((product.scalar_part() - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_berezin_integration() {
        let g = GrassmannNumber::from_monomial(
            GrassmannMonomial::from_generators(3.0, &[0, 1]).unwrap(),
        ) + GrassmannNumber::scalar(5.0);

        assert!((g.berezin_integrate(2) - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_grassmann_determinant_2x2() {
        let m = vec![vec![3.0, 1.0], vec![2.0, 4.0]];
        let det = grassmann_determinant(&m);
        assert!((det - 10.0).abs() < 1e-10); // 3*4 - 1*2 = 10
    }

    #[test]
    fn test_grassmann_determinant_3x3() {
        let m = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0], // Not 9, so det != 0.
        ];
        let det = grassmann_determinant(&m);
        assert!((det - (-3.0)).abs() < 1e-10);
    }

    #[test]
    fn test_permutation_sign() {
        assert_eq!(permutation_sign(&[0, 1, 2]), 1); // identity: even
        assert_eq!(permutation_sign(&[1, 0, 2]), -1); // one swap: odd
        assert_eq!(permutation_sign(&[2, 0, 1]), 1); // cyclic: even
    }

    #[test]
    fn test_grassmann_display() {
        let g = GrassmannNumber::scalar(2.0) + GrassmannNumber::generator(3.0, 1);
        let s = format!("{}", g);
        assert!(!s.is_empty());
    }
}

pub struct SignPos;

pub struct SignNeg;

pub trait SignCompose<Rhs> {
    type Output;
}

impl SignCompose<SignPos> for SignPos {
    type Output = SignPos;
}
impl SignCompose<SignNeg> for SignPos {
    type Output = SignNeg;
}
impl SignCompose<SignPos> for SignNeg {
    type Output = SignNeg;
}
impl SignCompose<SignNeg> for SignNeg {
    type Output = SignPos;
}

pub trait SignValue {
    fn value() -> i8;
}

impl SignValue for SignPos {
    fn value() -> i8 {
        1
    }
}
impl SignValue for SignNeg {
    fn value() -> i8 {
        -1
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SignAccumulator {
    sign: Parity,
    odd_count: u32,
    swap_flips: u32,
}

impl SignAccumulator {
    pub fn new() -> Self {
        Self {
            sign: Parity::Even,
            odd_count: 0,
            swap_flips: 0,
        }
    }

    pub fn multiply(&mut self, parity: Parity) {
        if parity == Parity::Odd {
            self.odd_count += 1;
            self.sign = if self.odd_count.is_multiple_of(2) {
                Parity::Even
            } else {
                Parity::Odd
            };
        }
    }

    pub fn record_swap(&mut self, p1: Parity, p2: Parity) {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            self.sign = self.sign.flip();
            self.swap_flips += 1;
        }
    }

    pub fn flip(&mut self) {
        self.sign = self.sign.flip();
    }

    pub fn current_sign(&self) -> Parity {
        self.sign
    }

    pub fn current_parity(&self) -> Parity {
        Parity::from_count(self.odd_count as usize)
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            odd_count: self.odd_count + other.odd_count,
            swap_flips: self.swap_flips + other.swap_flips,
        }
    }

    pub fn swap_flips(&self) -> u32 {
        self.swap_flips
    }

    pub fn reset(&mut self) {
        self.sign = Parity::Even;
        self.odd_count = 0;
        self.swap_flips = 0;
    }
}

impl Default for SignAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTraceData {
    pub accumulated_sign: Parity,
    pub odd_morphism_count: u32,
    pub koszul_flips: u32,
    pub round_signs: Vec<SignSnapshot>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignSnapshot {
    pub step: u32,
    pub sign: Parity,
    pub parity: Parity,
    pub cause: String,
}

impl SignTraceData {
    pub fn from_accumulator(acc: &SignAccumulator, rounds: Vec<SignSnapshot>) -> Self {
        Self {
            accumulated_sign: acc.current_sign(),
            odd_morphism_count: acc.odd_count,
            koszul_flips: acc.swap_flips(),
            round_signs: rounds,
        }
    }

    pub fn cancellation_severity(&self) -> f64 {
        if self.round_signs.len() < 2 {
            return 0.0;
        }

        let alternations: usize = self
            .round_signs
            .windows(2)
            .filter(|w| w[0].sign != w[1].sign)
            .count();

        alternations as f64 / (self.round_signs.len() - 1) as f64
    }

    pub fn has_cancellation_pattern(&self) -> bool {
        self.cancellation_severity() > 0.6
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignCancellationPattern {
    HighFrequencyOscillation,
    LargeTermCancellation,
    TopologicalObstruction,
    KoszulAccumulation,
    None,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignCancellationSignature {
    pub pattern: SignCancellationPattern,
    pub severity: f64,
    pub affected_steps: Vec<u32>,
}

impl SignCancellationSignature {
    pub fn suggest_mitigation(&self) -> &'static str {
        match self.pattern {
            SignCancellationPattern::KoszulAccumulation => {
                "Try reordering operators to minimize swaps"
            }
            SignCancellationPattern::HighFrequencyOscillation => {
                "Consider meron cluster algorithm or sign decomposition"
            }
            SignCancellationPattern::LargeTermCancellation => {
                "Try complex-weight formulation or Lefschetz thimbles"
            }
            SignCancellationPattern::TopologicalObstruction => {
                "Factorize into sign-free subproblems via Mayer-Vietoris"
            }
            SignCancellationPattern::None => "No mitigation needed",
        }
    }
}

#[cfg(test)]
mod tests_2 {
    use super::*;

    #[test]
    fn test_accumulator_basic() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_sign_accumulator_multiply() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Even);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);
    }

    #[test]
    fn test_koszul_sign_rule() {
        let mut acc = SignAccumulator::new();

        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_accumulator_compose() {
        let mut a = SignAccumulator::new();
        a.flip();

        let mut b = SignAccumulator::new();
        b.flip();

        let c = a.compose(&b);
        assert_eq!(c.current_sign(), Parity::Even); // Odd × Odd = Even
    }

    #[test]
    fn test_cancellation_detection() {
        let trace = SignTraceData {
            accumulated_sign: Parity::Even,
            odd_morphism_count: 4,
            koszul_flips: 4,
            round_signs: vec![
                SignSnapshot {
                    step: 0,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "init".into(),
                },
                SignSnapshot {
                    step: 1,
                    sign: Parity::Odd,
                    parity: Parity::Odd,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 2,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 3,
                    sign: Parity::Odd,
                    parity: Parity::Odd,
                    cause: "swap".into(),
                },
                SignSnapshot {
                    step: 4,
                    sign: Parity::Even,
                    parity: Parity::Even,
                    cause: "swap".into(),
                },
            ],
        };

        assert!(trace.has_cancellation_pattern());
        assert!(trace.cancellation_severity() > 0.9);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__linear.rs
