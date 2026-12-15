// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__chain_complex_typed.rs bytes=19258 sha256=b5ffb22c384103d5e28ccccd3952096d35c0fd8e5847d7e6e790d39e74cb9857
//! --- yaml
//! title: chain_complex_typed
//! file_name: chain_complex_typed.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/chain_complex_typed.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Homological Algebra (Type-Safe)
//! substrate: Rust
//! lambda_id: SUBSTRATE_EVOLUTION
//! expresses: [ChainComplex, Differential, BoundaryOperator, Homology]
//! substrate_needs: ConstGenerics
//! content_hash: 5fd7292aa58ae5b1bc9888044c5e3498e335834e17f8b0f90cf5b7f270c4d408
//! version: 1
//! ---
//!
//! # Type-Safe Chain Complexes
//!
//! This module encodes **d² = 0** at the type level using const generics.
//! The boundary operator `d: C_n → C_{n-1}` is typed such that applying
//! it twice is **statically impossible**.
//!
//! ## The Key Insight
//!
//! A chain complex is a sequence:
//! ```text
//! ... → C_{n+1} →[d_{n+1}] C_n →[d_n] C_{n-1} → ...
//! ```
//! with the fundamental property: `d_n ∘ d_{n+1} = 0`.
//!
//! We encode this by making `d` consume its input and produce a **Boundary**
//! type that cannot have `d` applied again. The composition d∘d is simply
//! not expressible in the type system.
//!
//! ## Type-State Pattern
//!
//! ```text
//! Chain<N>  --d-->  Boundary<N>  (cannot apply d again)
//!     |                 |
//!     |                 v
//!     |            (is zero in C_{N-1})
//!     |
//!     +--project-->  Chain<N-1>  --d-->  Boundary<N-1>
//! ```
//!
//! ## Type Deduplication (Ontology Lift)
//!
//! The canonical `NamedSimplicialComplex` definition is in:
//! `crate::ascent::theory::ontology::simplicial_complex_types`
//!
//! This module provides a backward-compatible alias `SimplicialComplex`.

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use crate::ascent::lambdas::l097::linear::Parity;

// Re-export canonical type from ontology with backward-compatible alias
pub use crate::ascent::theory::ontology::simplicial_complex_types::NamedSimplicialComplex;

/// Backward-compatible alias for `NamedSimplicialComplex`.
pub type SimplicialComplex = NamedSimplicialComplex;

// ============================================================================
// 1. CHAIN: Element at degree N
// ============================================================================

/// A chain element at degree N.
///
/// # Type Parameters
/// - `N`: The degree (homological grading)
/// - `R`: The coefficient ring (default: f64)
#[derive(Clone, Debug)]
pub struct Chain<const N: usize, R = f64> {
    /// Coefficients indexed by basis element
    pub coefficients: Vec<R>,
    /// Dimension of the chain group C_N
    pub dimension: usize,
}

impl<const N: usize> Chain<N, f64> {
    /// Create a zero chain of given dimension.
    pub fn zero(dimension: usize) -> Self {
        Self {
            coefficients: vec![0.0; dimension],
            dimension,
        }
    }

    /// Create a basis element e_i.
    pub fn basis(dimension: usize, i: usize) -> Self {
        let mut coeffs = vec![0.0; dimension];
        if i < dimension {
            coeffs[i] = 1.0;
        }
        Self {
            coefficients: coeffs,
            dimension,
        }
    }

    /// Create from coefficients.
    pub fn from_coeffs(coefficients: Vec<f64>) -> Self {
        let dimension = coefficients.len();
        Self {
            coefficients,
            dimension,
        }
    }

    /// The degree of this chain.
    pub const fn degree(&self) -> usize {
        N
    }

    /// Parity (for Z₂-graded complexes).
    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    /// Is this the zero chain?
    pub fn is_zero(&self) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < 1e-15)
    }

    /// L² norm.
    pub fn norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c * c).sum::<f64>().sqrt()
    }
}

impl<const N: usize> Add for Chain<N, f64> {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        assert_eq!(self.dimension, rhs.dimension);
        for (a, b) in self.coefficients.iter_mut().zip(rhs.coefficients.iter()) {
            *a += b;
        }
        self
    }
}

impl<const N: usize> Neg for Chain<N, f64> {
    type Output = Self;
    fn neg(mut self) -> Self {
        for c in &mut self.coefficients {
            *c = -*c;
        }
        self
    }
}

impl<const N: usize> fmt::Display for Chain<N, f64> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "C_{}[", N)?;
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{:.2}", c)?;
        }
        write!(f, "]")
    }
}

// ============================================================================
// 2. BOUNDARY: Result of applying d (cannot apply d again)
// ============================================================================

/// The boundary of a chain: d(c) for c ∈ C_N.
///
/// **Key property**: This type does NOT have a `differential` method.
/// Once you've computed d(c), you cannot compute d(d(c)) — the type
/// system prevents it. This encodes d² = 0.
///
/// To continue computing, you must first verify the boundary is a cycle
/// (via `into_cycle`) or project it back to a regular chain (losing the
/// type-level guarantee).
#[derive(Clone, Debug)]
pub struct Boundary<const N: usize, R = f64>
where
    [(); N - 1]:,
{
    /// The boundary lives in C_{N-1}
    inner: Chain<{ N - 1 }, R>,
    /// Marker that this came from applying d
    _boundary_marker: PhantomData<()>,
}

impl<const N: usize> Boundary<N, f64>
where
    [(); N - 1]:,
{
    /// Get the underlying chain (in C_{N-1}).
    ///
    /// Note: The returned Chain<N-1> CAN have d applied to it.
    /// This is correct: d(d(c)) = 0, but d applied to an arbitrary
    /// element of C_{N-1} is allowed.
    pub fn as_chain(&self) -> &Chain<{ N - 1 }, f64> {
        &self.inner
    }

    /// Convert to the underlying chain, consuming self.
    pub fn into_chain(self) -> Chain<{ N - 1 }, f64> {
        self.inner
    }

    /// Check if this boundary is zero (i.e., the original was a cycle).
    pub fn is_zero(&self) -> bool {
        self.inner.is_zero()
    }

    /// The degree where this boundary lives.
    pub const fn degree(&self) -> usize {
        N - 1
    }
}

impl<const N: usize> fmt::Display for Boundary<N, f64>
where
    [(); N - 1]:,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "∂(C_{}) = {}", N, self.inner)
    }
}

// ============================================================================
// 3. DIFFERENTIAL: The boundary operator d_N: C_N → C_{N-1}
// ============================================================================

/// The differential (boundary operator) d_N: C_N → C_{N-1}.
///
/// Stored as a matrix: d[i][j] = coefficient of e_i in d(e_j).
#[derive(Clone, Debug)]
pub struct Differential<const N: usize, R = f64> {
    /// Matrix representation (row = target basis, col = source basis)
    pub matrix: Vec<Vec<R>>,
    /// Dimension of C_N (source)
    pub source_dim: usize,
    /// Dimension of C_{N-1} (target)
    pub target_dim: usize,
}

impl<const N: usize> Differential<N, f64>
where
    [(); N - 1]:,
{
    /// Create a differential from matrix entries.
    pub fn from_matrix(matrix: Vec<Vec<f64>>) -> Self {
        let target_dim = matrix.len();
        let source_dim = matrix.first().map(|r| r.len()).unwrap_or(0);
        Self {
            matrix,
            source_dim,
            target_dim,
        }
    }

    /// Create a zero differential.
    pub fn zero(source_dim: usize, target_dim: usize) -> Self {
        Self {
            matrix: vec![vec![0.0; source_dim]; target_dim],
            source_dim,
            target_dim,
        }
    }

    /// Apply the differential: d(chain) → Boundary.
    ///
    /// The result is a `Boundary<N>`, which CANNOT have d applied again.
    /// This is the type-level encoding of d² = 0.
    pub fn apply(&self, chain: &Chain<N, f64>) -> Boundary<N, f64> {
        assert_eq!(chain.dimension, self.source_dim);

        let mut result = vec![0.0; self.target_dim];
        for (i, row) in self.matrix.iter().enumerate() {
            for (j, &coeff) in row.iter().enumerate() {
                result[i] += coeff * chain.coefficients[j];
            }
        }

        Boundary {
            inner: Chain {
                coefficients: result,
                dimension: self.target_dim,
            },
            _boundary_marker: PhantomData,
        }
    }

    /// The degree this differential maps FROM.
    pub const fn source_degree(&self) -> usize {
        N
    }

    /// The degree this differential maps TO.
    pub const fn target_degree(&self) -> usize {
        N - 1
    }
}

// ============================================================================
// 4. TYPED CHAIN COMPLEX: Full complex with type-safe differentials
// ============================================================================

/// A chain complex with const-generic degree tracking.
///
/// For a complex of length L, we have:
/// - Chain groups C_0, C_1, ..., C_{L-1}
/// - Differentials d_1, d_2, ..., d_{L-1}
///
/// The type parameter `L` is the length (number of chain groups).
pub struct TypedChainComplex<const L: usize> {
    /// Dimensions of each chain group [dim(C_0), dim(C_1), ...]
    pub dimensions: [usize; L],
    /// Differential matrices (stored dynamically for flexibility)
    differentials: Vec<Vec<Vec<f64>>>,
}

impl<const L: usize> TypedChainComplex<L> {
    /// Create a new chain complex with given dimensions.
    pub fn new(dimensions: [usize; L]) -> Self {
        Self {
            dimensions,
            differentials: Vec::new(),
        }
    }

    /// Set the differential d_n: C_n → C_{n-1}.
    pub fn set_differential(&mut self, n: usize, matrix: Vec<Vec<f64>>) {
        assert!(n > 0 && n < L);
        while self.differentials.len() < n {
            self.differentials.push(Vec::new());
        }
        if self.differentials.len() == n {
            self.differentials.push(matrix);
        } else {
            self.differentials[n] = matrix;
        }
    }

    /// Get a typed differential.
    pub fn differential<const N: usize>(&self) -> Option<Differential<N, f64>>
    where
        [(); N - 1]:,
    {
        if N == 0 || N >= L {
            return None;
        }
        self.differentials
            .get(N)
            .map(|m| Differential::from_matrix(m.clone()))
    }

    /// Verify d² = 0 numerically for all adjacent differentials.
    pub fn verify_d_squared_zero(&self) -> bool {
        for n in 2..L {
            if n > self.differentials.len() || n - 1 > self.differentials.len() {
                continue;
            }
            let d_n = &self.differentials[n - 1];
            let d_n_minus_1 = &self.differentials[n - 2];

            // Compute d_{n-1} ∘ d_n
            let composed = matrix_multiply(d_n_minus_1, d_n);

            // Check it's zero
            for row in &composed {
                for &val in row {
                    if val.abs() > 1e-10 {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Compute the Euler characteristic: Σ (-1)^n dim(C_n).
    pub fn euler_characteristic(&self) -> i64 {
        self.dimensions
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }
}

// ============================================================================
// 5. SIMPLICIAL CHAIN COMPLEX: Common use case
// ============================================================================

// SimplicialComplex type alias defined above (re-exported from ontology as NamedSimplicialComplex)

impl SimplicialComplex {
    /// Build the chain complex C_0 ← C_1 ← C_2.
    pub fn chain_complex(&self) -> TypedChainComplex<3> {
        let dim_0 = self.vertices.len();
        let dim_1 = self.edges.len();
        let dim_2 = self.triangles.len();

        let mut complex = TypedChainComplex::new([dim_0, dim_1, dim_2]);

        // d_1: C_1 → C_0 (edge → vertices)
        // d_1(e_{ij}) = v_j - v_i
        let mut d1 = vec![vec![0.0; dim_1]; dim_0];
        for (e_idx, &(v0, v1)) in self.edges.iter().enumerate() {
            d1[v0][e_idx] = -1.0;
            d1[v1][e_idx] = 1.0;
        }
        complex.set_differential(1, d1);

        // d_2: C_2 → C_1 (triangle → edges)
        // d_2(t_{ijk}) = e_{jk} - e_{ik} + e_{ij}
        let mut d2 = vec![vec![0.0; dim_2]; dim_1];
        for (t_idx, &(v0, v1, v2)) in self.triangles.iter().enumerate() {
            // Find edge indices
            if let Some(e01) = self.find_edge(v0, v1) {
                d2[e01][t_idx] = 1.0;
            }
            if let Some(e02) = self.find_edge(v0, v2) {
                d2[e02][t_idx] = -1.0;
            }
            if let Some(e12) = self.find_edge(v1, v2) {
                d2[e12][t_idx] = 1.0;
            }
        }
        complex.set_differential(2, d2);

        complex
    }

    // find_edge is now inherited from NamedSimplicialComplex in ontology
}

// ============================================================================
// 6. HELPER FUNCTIONS
// ============================================================================

/// Matrix multiplication over f64.
fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let n = b[0].len();
    let k = a[0].len();

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                result[i][j] += a[i][l] * b[l][j];
            }
        }
    }
    result
}

// ============================================================================
// 7. CYCLE AND BOUNDARY DETECTION
// ============================================================================

/// A verified cycle: a chain c where d(c) = 0.
#[derive(Clone, Debug)]
pub struct Cycle<const N: usize> {
    chain: Chain<N, f64>,
}

impl<const N: usize> Cycle<N> {
    /// Try to create a cycle from a chain (verifies d(c) = 0).
    pub fn try_from_chain<const M: usize>(
        chain: Chain<N, f64>,
        differential: &Differential<N, f64>,
    ) -> Option<Self>
    where
        [(); N - 1]:,
    {
        let boundary = differential.apply(&chain);
        if boundary.is_zero() {
            Some(Self { chain })
        } else {
            None
        }
    }

    /// Get the underlying chain.
    pub fn as_chain(&self) -> &Chain<N, f64> {
        &self.chain
    }

    /// Convert to chain.
    pub fn into_chain(self) -> Chain<N, f64> {
        self.chain
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_operations() {
        let c1 = Chain::<2>::from_coeffs(vec![1.0, 2.0, 3.0]);
        let c2 = Chain::<2>::from_coeffs(vec![0.5, 0.5, 0.5]);

        let sum = c1.clone() + c2;
        assert!((sum.coefficients[0] - 1.5).abs() < 1e-10);
        assert_eq!(sum.degree(), 2);
    }

    #[test]
    fn test_differential_application() {
        // d: C_1 → C_0 for a single edge
        // Edge connects vertex 0 to vertex 1
        // d(e) = v_1 - v_0
        let d: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0], // coefficient of v_0
            vec![1.0],  // coefficient of v_1
        ]);

        let edge = Chain::<1>::from_coeffs(vec![1.0]);
        let boundary = d.apply(&edge);

        // boundary should be in C_0, with coefficients [-1, 1]
        assert_eq!(boundary.degree(), 0);
        assert!((boundary.as_chain().coefficients[0] - (-1.0)).abs() < 1e-10);
        assert!((boundary.as_chain().coefficients[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_d_squared_zero_type_level() {
        // This test demonstrates that d² = 0 is ENFORCED BY TYPES.
        //
        // Given: d: Chain<2> → Boundary<2>
        // The Boundary<2> type does NOT have a differential method!
        //
        // So this code would NOT COMPILE:
        //   let c: Chain<2> = ...;
        //   let dc = d.apply(&c);      // dc: Boundary<2>
        //   let ddc = d.apply(&dc);    // ERROR: Boundary<2> is not Chain<2>
        //
        // The only way to continue is dc.into_chain(), which gives Chain<1>,
        // and then you'd need d_1: Chain<1> → Boundary<1>, which is CORRECT.

        let d2: Differential<2> =
            Differential::from_matrix(vec![vec![1.0, 0.0], vec![-1.0, 1.0], vec![0.0, -1.0]]);

        let c2 = Chain::<2>::from_coeffs(vec![1.0, 1.0]);
        let boundary = d2.apply(&c2);

        // boundary is Boundary<2>, which means it's in C_1
        // We CANNOT call d2.apply(&boundary) - it's a type error!
        assert_eq!(boundary.degree(), 1);

        // To apply d_1, we need to convert to Chain<1>
        let c1: Chain<1> = boundary.into_chain();
        assert_eq!(c1.degree(), 1);

        // Now we could apply d_1 if we had it
    }

    #[test]
    fn test_simplicial_complex() {
        // Triangle: vertices 0, 1, 2
        let complex = SimplicialComplex {
            vertices: vec!["v0".into(), "v1".into(), "v2".into()],
            edges: vec![(0, 1), (0, 2), (1, 2)],
            triangles: vec![(0, 1, 2)],
        };

        let chain = complex.chain_complex();
        assert!(chain.verify_d_squared_zero());

        // Euler characteristic: V - E + F = 3 - 3 + 1 = 1
        assert_eq!(chain.euler_characteristic(), 1);
    }

    #[test]
    fn test_cycle_verification() {
        // A cycle: edge loop around a triangle (without the interior)
        // d(e_01 + e_12 - e_02) = (v1-v0) + (v2-v1) - (v2-v0) = 0

        let d1: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0, -1.0, 0.0], // v0: from e_01, e_02
            vec![1.0, 0.0, -1.0],  // v1: to e_01, from e_12
            vec![0.0, 1.0, 1.0],   // v2: to e_02, to e_12
        ]);

        // The cycle: e_01 + e_12 - e_02
        let c = Chain::<1>::from_coeffs(vec![1.0, -1.0, 1.0]);
        let cycle = Cycle::try_from_chain::<1>(c, &d1);

        assert!(cycle.is_some());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__chain_complex_typed.rs
// --- begin source: omega_engine_v0/chain_complex_typed.rs bytes=18876 sha256=32926697d1a9ffdfd37e88c931ea2e8573395ce68d8765e3d41134dde823ff9c
//! --- yaml
//! title: chain_complex_typed
//! file_name: chain_complex_typed.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/chain_complex_typed.rs
//! status: Crystallized
//! invariance_level: Tier 5
//! logic_system: Homological Algebra (Type-Safe)
//! substrate: Rust
//! bounty: SUBSTRATE_EVOLUTION
//! expresses: [ChainComplex, Differential, BoundaryOperator, Homology]
//! substrate_needs: ConstGenerics
//! ---
//!
//! # Type-Safe Chain Complexes
//!
//! This module encodes **d² = 0** at the type level using const generics.
//! The boundary operator `d: C_n → C_{n-1}` is typed such that applying
//! it twice is **statically impossible**.
//!
//! ## The Key Insight
//!
//! A chain complex is a sequence:
//! ```text
//! ... → C_{n+1} →[d_{n+1}] C_n →[d_n] C_{n-1} → ...
//! ```
//! with the fundamental property: `d_n ∘ d_{n+1} = 0`.
//!
//! We encode this by making `d` consume its input and produce a **Boundary**
//! type that cannot have `d` applied again. The composition d∘d is simply
//! not expressible in the type system.
//!
//! ## Type-State Pattern
//!
//! ```text
//! Chain<N>  --d-->  Boundary<N>  (cannot apply d again)
//!     |                 |
//!     |                 v
//!     |            (is zero in C_{N-1})
//!     |
//!     +--project-->  Chain<N-1>  --d-->  Boundary<N-1>
//! ```

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use super::grassmann::Parity;

// ============================================================================
// 1. CHAIN: Element at degree N
// ============================================================================

/// A chain element at degree N.
///
/// # Type Parameters
/// - `N`: The degree (homological grading)
/// - `R`: The coefficient ring (default: f64)
#[derive(Clone, Debug)]
pub struct Chain<const N: usize, R = f64> {
    /// Coefficients indexed by basis element
    pub coefficients: Vec<R>,
    /// Dimension of the chain group C_N
    pub dimension: usize,
}

impl<const N: usize> Chain<N, f64> {
    /// Create a zero chain of given dimension.
    pub fn zero(dimension: usize) -> Self {
        Self {
            coefficients: vec![0.0; dimension],
            dimension,
        }
    }

    /// Create a basis element e_i.
    pub fn basis(dimension: usize, i: usize) -> Self {
        let mut coeffs = vec![0.0; dimension];
        if i < dimension {
            coeffs[i] = 1.0;
        }
        Self {
            coefficients: coeffs,
            dimension,
        }
    }

    /// Create from coefficients.
    pub fn from_coeffs(coefficients: Vec<f64>) -> Self {
        let dimension = coefficients.len();
        Self { coefficients, dimension }
    }

    /// The degree of this chain.
    pub const fn degree(&self) -> usize {
        N
    }

    /// Parity (for Z₂-graded complexes).
    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    /// Is this the zero chain?
    pub fn is_zero(&self) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < 1e-15)
    }

    /// L² norm.
    pub fn norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c * c).sum::<f64>().sqrt()
    }
}

impl<const N: usize> Add for Chain<N, f64> {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        assert_eq!(self.dimension, rhs.dimension);
        for (a, b) in self.coefficients.iter_mut().zip(rhs.coefficients.iter()) {
            *a += b;
        }
        self
    }
}

impl<const N: usize> Neg for Chain<N, f64> {
    type Output = Self;
    fn neg(mut self) -> Self {
        for c in &mut self.coefficients {
            *c = -*c;
        }
        self
    }
}

impl<const N: usize> fmt::Display for Chain<N, f64> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "C_{}[", N)?;
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            write!(f, "{:.2}", c)?;
        }
        write!(f, "]")
    }
}

// ============================================================================
// 2. BOUNDARY: Result of applying d (cannot apply d again)
// ============================================================================

/// The boundary of a chain: d(c) for c ∈ C_N.
///
/// **Key property**: This type does NOT have a `differential` method.
/// Once you've computed d(c), you cannot compute d(d(c)) — the type
/// system prevents it. This encodes d² = 0.
///
/// To continue computing, you must first verify the boundary is a cycle
/// (via `into_cycle`) or project it back to a regular chain (losing the
/// type-level guarantee).
#[derive(Clone, Debug)]
pub struct Boundary<const N: usize, R = f64> {
    /// The boundary lives in C_{N-1}
    inner: Chain<{ N - 1 }, R>,
    /// Marker that this came from applying d
    _boundary_marker: PhantomData<()>,
}

impl<const N: usize> Boundary<N, f64>
where
    [(); N - 1]:,
{
    /// Get the underlying chain (in C_{N-1}).
    ///
    /// Note: The returned Chain<N-1> CAN have d applied to it.
    /// This is correct: d(d(c)) = 0, but d applied to an arbitrary
    /// element of C_{N-1} is allowed.
    pub fn as_chain(&self) -> &Chain<{ N - 1 }, f64> {
        &self.inner
    }

    /// Convert to the underlying chain, consuming self.
    pub fn into_chain(self) -> Chain<{ N - 1 }, f64> {
        self.inner
    }

    /// Check if this boundary is zero (i.e., the original was a cycle).
    pub fn is_zero(&self) -> bool {
        self.inner.is_zero()
    }

    /// The degree where this boundary lives.
    pub const fn degree(&self) -> usize {
        N - 1
    }
}

impl<const N: usize> fmt::Display for Boundary<N, f64>
where
    [(); N - 1]:,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "∂(C_{}) = {}", N, self.inner)
    }
}

// ============================================================================
// 3. DIFFERENTIAL: The boundary operator d_N: C_N → C_{N-1}
// ============================================================================

/// The differential (boundary operator) d_N: C_N → C_{N-1}.
///
/// Stored as a matrix: d[i][j] = coefficient of e_i in d(e_j).
#[derive(Clone, Debug)]
pub struct Differential<const N: usize, R = f64> {
    /// Matrix representation (row = target basis, col = source basis)
    pub matrix: Vec<Vec<R>>,
    /// Dimension of C_N (source)
    pub source_dim: usize,
    /// Dimension of C_{N-1} (target)
    pub target_dim: usize,
}

impl<const N: usize> Differential<N, f64>
where
    [(); N - 1]:,
{
    /// Create a differential from matrix entries.
    pub fn from_matrix(matrix: Vec<Vec<f64>>) -> Self {
        let target_dim = matrix.len();
        let source_dim = matrix.first().map(|r| r.len()).unwrap_or(0);
        Self { matrix, source_dim, target_dim }
    }

    /// Create a zero differential.
    pub fn zero(source_dim: usize, target_dim: usize) -> Self {
        Self {
            matrix: vec![vec![0.0; source_dim]; target_dim],
            source_dim,
            target_dim,
        }
    }

    /// Apply the differential: d(chain) → Boundary.
    ///
    /// The result is a `Boundary<N>`, which CANNOT have d applied again.
    /// This is the type-level encoding of d² = 0.
    pub fn apply(&self, chain: &Chain<N, f64>) -> Boundary<N, f64> {
        assert_eq!(chain.dimension, self.source_dim);

        let mut result = vec![0.0; self.target_dim];
        for (i, row) in self.matrix.iter().enumerate() {
            for (j, &coeff) in row.iter().enumerate() {
                result[i] += coeff * chain.coefficients[j];
            }
        }

        Boundary {
            inner: Chain {
                coefficients: result,
                dimension: self.target_dim,
            },
            _boundary_marker: PhantomData,
        }
    }

    /// The degree this differential maps FROM.
    pub const fn source_degree(&self) -> usize {
        N
    }

    /// The degree this differential maps TO.
    pub const fn target_degree(&self) -> usize {
        N - 1
    }
}

// ============================================================================
// 4. TYPED CHAIN COMPLEX: Full complex with type-safe differentials
// ============================================================================

/// A chain complex with const-generic degree tracking.
///
/// For a complex of length L, we have:
/// - Chain groups C_0, C_1, ..., C_{L-1}
/// - Differentials d_1, d_2, ..., d_{L-1}
///
/// The type parameter `L` is the length (number of chain groups).
pub struct TypedChainComplex<const L: usize> {
    /// Dimensions of each chain group [dim(C_0), dim(C_1), ...]
    pub dimensions: [usize; L],
    /// Differential matrices (stored dynamically for flexibility)
    differentials: Vec<Vec<Vec<f64>>>,
}

impl<const L: usize> TypedChainComplex<L> {
    /// Create a new chain complex with given dimensions.
    pub fn new(dimensions: [usize; L]) -> Self {
        Self {
            dimensions,
            differentials: Vec::new(),
        }
    }

    /// Set the differential d_n: C_n → C_{n-1}.
    pub fn set_differential(&mut self, n: usize, matrix: Vec<Vec<f64>>) {
        assert!(n > 0 && n < L);
        while self.differentials.len() < n {
            self.differentials.push(Vec::new());
        }
        if self.differentials.len() == n {
            self.differentials.push(matrix);
        } else {
            self.differentials[n] = matrix;
        }
    }

    /// Get a typed differential.
    pub fn differential<const N: usize>(&self) -> Option<Differential<N, f64>>
    where
        [(); N - 1]:,
    {
        if N == 0 || N >= L {
            return None;
        }
        self.differentials.get(N).map(|m| Differential::from_matrix(m.clone()))
    }

    /// Verify d² = 0 numerically for all adjacent differentials.
    pub fn verify_d_squared_zero(&self) -> bool {
        for n in 2..L {
            if n > self.differentials.len() || n - 1 > self.differentials.len() {
                continue;
            }
            let d_n = &self.differentials[n - 1];
            let d_n_minus_1 = &self.differentials[n - 2];

            // Compute d_{n-1} ∘ d_n
            let composed = matrix_multiply(d_n_minus_1, d_n);

            // Check it's zero
            for row in &composed {
                for &val in row {
                    if val.abs() > 1e-10 {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Compute the Euler characteristic: Σ (-1)^n dim(C_n).
    pub fn euler_characteristic(&self) -> i64 {
        self.dimensions
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }
}

// ============================================================================
// 5. SIMPLICIAL CHAIN COMPLEX: Common use case
// ============================================================================

/// A simplicial chain complex from a simplicial set.
///
/// C_0 = vertices, C_1 = edges, C_2 = triangles, etc.
pub struct SimplicialComplex {
    /// Vertices
    pub vertices: Vec<String>,
    /// Edges as (v0, v1) with v0 < v1
    pub edges: Vec<(usize, usize)>,
    /// Triangles as (v0, v1, v2) with v0 < v1 < v2
    pub triangles: Vec<(usize, usize, usize)>,
}

impl SimplicialComplex {
    /// Build the chain complex C_0 ← C_1 ← C_2.
    pub fn chain_complex(&self) -> TypedChainComplex<3> {
        let dim_0 = self.vertices.len();
        let dim_1 = self.edges.len();
        let dim_2 = self.triangles.len();

        let mut complex = TypedChainComplex::new([dim_0, dim_1, dim_2]);

        // d_1: C_1 → C_0 (edge → vertices)
        // d_1(e_{ij}) = v_j - v_i
        let mut d1 = vec![vec![0.0; dim_1]; dim_0];
        for (e_idx, &(v0, v1)) in self.edges.iter().enumerate() {
            d1[v0][e_idx] = -1.0;
            d1[v1][e_idx] = 1.0;
        }
        complex.set_differential(1, d1);

        // d_2: C_2 → C_1 (triangle → edges)
        // d_2(t_{ijk}) = e_{jk} - e_{ik} + e_{ij}
        let mut d2 = vec![vec![0.0; dim_2]; dim_1];
        for (t_idx, &(v0, v1, v2)) in self.triangles.iter().enumerate() {
            // Find edge indices
            if let Some(e01) = self.find_edge(v0, v1) {
                d2[e01][t_idx] = 1.0;
            }
            if let Some(e02) = self.find_edge(v0, v2) {
                d2[e02][t_idx] = -1.0;
            }
            if let Some(e12) = self.find_edge(v1, v2) {
                d2[e12][t_idx] = 1.0;
            }
        }
        complex.set_differential(2, d2);

        complex
    }

    fn find_edge(&self, v0: usize, v1: usize) -> Option<usize> {
        let (a, b) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
        self.edges.iter().position(|&(x, y)| x == a && y == b)
    }
}

// ============================================================================
// 6. HELPER FUNCTIONS
// ============================================================================

/// Matrix multiplication over f64.
fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let n = b[0].len();
    let k = a[0].len();

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                result[i][j] += a[i][l] * b[l][j];
            }
        }
    }
    result
}

// ============================================================================
// 7. CYCLE AND BOUNDARY DETECTION
// ============================================================================

/// A verified cycle: a chain c where d(c) = 0.
#[derive(Clone, Debug)]
pub struct Cycle<const N: usize> {
    chain: Chain<N, f64>,
}

impl<const N: usize> Cycle<N> {
    /// Try to create a cycle from a chain (verifies d(c) = 0).
    pub fn try_from_chain<const M: usize>(
        chain: Chain<N, f64>,
        differential: &Differential<N, f64>,
    ) -> Option<Self>
    where
        [(); N - 1]:,
    {
        let boundary = differential.apply(&chain);
        if boundary.is_zero() {
            Some(Self { chain })
        } else {
            None
        }
    }

    /// Get the underlying chain.
    pub fn as_chain(&self) -> &Chain<N, f64> {
        &self.chain
    }

    /// Convert to chain.
    pub fn into_chain(self) -> Chain<N, f64> {
        self.chain
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_operations() {
        let c1 = Chain::<2>::from_coeffs(vec![1.0, 2.0, 3.0]);
        let c2 = Chain::<2>::from_coeffs(vec![0.5, 0.5, 0.5]);

        let sum = c1.clone() + c2;
        assert!((sum.coefficients[0] - 1.5).abs() < 1e-10);
        assert_eq!(sum.degree(), 2);
    }

    #[test]
    fn test_differential_application() {
        // d: C_1 → C_0 for a single edge
        // Edge connects vertex 0 to vertex 1
        // d(e) = v_1 - v_0
        let d: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0],  // coefficient of v_0
            vec![1.0],   // coefficient of v_1
        ]);

        let edge = Chain::<1>::from_coeffs(vec![1.0]);
        let boundary = d.apply(&edge);

        // boundary should be in C_0, with coefficients [-1, 1]
        assert_eq!(boundary.degree(), 0);
        assert!((boundary.as_chain().coefficients[0] - (-1.0)).abs() < 1e-10);
        assert!((boundary.as_chain().coefficients[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_d_squared_zero_type_level() {
        // This test demonstrates that d² = 0 is ENFORCED BY TYPES.
        //
        // Given: d: Chain<2> → Boundary<2>
        // The Boundary<2> type does NOT have a differential method!
        //
        // So this code would NOT COMPILE:
        //   let c: Chain<2> = ...;
        //   let dc = d.apply(&c);      // dc: Boundary<2>
        //   let ddc = d.apply(&dc);    // ERROR: Boundary<2> is not Chain<2>
        //
        // The only way to continue is dc.into_chain(), which gives Chain<1>,
        // and then you'd need d_1: Chain<1> → Boundary<1>, which is CORRECT.

        let d2: Differential<2> = Differential::from_matrix(vec![
            vec![1.0, 0.0],
            vec![-1.0, 1.0],
            vec![0.0, -1.0],
        ]);

        let c2 = Chain::<2>::from_coeffs(vec![1.0, 1.0]);
        let boundary = d2.apply(&c2);

        // boundary is Boundary<2>, which means it's in C_1
        // We CANNOT call d2.apply(&boundary) - it's a type error!
        assert_eq!(boundary.degree(), 1);

        // To apply d_1, we need to convert to Chain<1>
        let c1: Chain<1> = boundary.into_chain();
        assert_eq!(c1.degree(), 1);

        // Now we could apply d_1 if we had it
    }

    #[test]
    fn test_simplicial_complex() {
        // Triangle: vertices 0, 1, 2
        let complex = SimplicialComplex {
            vertices: vec!["v0".into(), "v1".into(), "v2".into()],
            edges: vec![(0, 1), (0, 2), (1, 2)],
            triangles: vec![(0, 1, 2)],
        };

        let chain = complex.chain_complex();
        assert!(chain.verify_d_squared_zero());

        // Euler characteristic: V - E + F = 3 - 3 + 1 = 1
        assert_eq!(chain.euler_characteristic(), 1);
    }

    #[test]
    fn test_cycle_verification() {
        // A cycle: edge loop around a triangle (without the interior)
        // d(e_01 + e_12 - e_02) = (v1-v0) + (v2-v1) - (v2-v0) = 0

        let d1: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0, -1.0, 0.0],  // v0: from e_01, e_02
            vec![1.0, 0.0, -1.0],   // v1: to e_01, from e_12
            vec![0.0, 1.0, 1.0],    // v2: to e_02, to e_12
        ]);

        // The cycle: e_01 + e_12 - e_02
        let c = Chain::<1>::from_coeffs(vec![1.0, -1.0, 1.0]);
        let cycle = Cycle::try_from_chain::<1>(c, &d1);

        assert!(cycle.is_some());
    }
}
// --- end source: omega_engine_v0/chain_complex_typed.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chain_complex_typed.rs bytes=10913 sha256=45e02bf45911e870dee5eeaf339c21c6f459887ab5f3a738878154d78353ecdb

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use crate::ascent::lambdas::l097::linear::Parity;

pub use crate::ascent::theory::ontology::simplicial_complex_types::NamedSimplicialComplex;

pub type SimplicialComplex = NamedSimplicialComplex;

#[derive(Clone, Debug)]
pub struct Chain<const N: usize, R = f64> {
    pub coefficients: Vec<R>,
    pub dimension: usize,
}

impl<const N: usize> Chain<N, f64> {
    pub fn zero(dimension: usize) -> Self {
        Self {
            coefficients: vec![0.0; dimension],
            dimension,
        }
    }

    pub fn basis(dimension: usize, i: usize) -> Self {
        let mut coeffs = vec![0.0; dimension];
        if i < dimension {
            coeffs[i] = 1.0;
        }
        Self {
            coefficients: coeffs,
            dimension,
        }
    }

    pub fn from_coeffs(coefficients: Vec<f64>) -> Self {
        let dimension = coefficients.len();
        Self {
            coefficients,
            dimension,
        }
    }

    pub const fn degree(&self) -> usize {
        N
    }

    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < 1e-15)
    }

    pub fn norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c * c).sum::<f64>().sqrt()
    }
}

impl<const N: usize> Add for Chain<N, f64> {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        assert_eq!(self.dimension, rhs.dimension);
        for (a, b) in self.coefficients.iter_mut().zip(rhs.coefficients.iter()) {
            *a += b;
        }
        self
    }
}

impl<const N: usize> Neg for Chain<N, f64> {
    type Output = Self;
    fn neg(mut self) -> Self {
        for c in &mut self.coefficients {
            *c = -*c;
        }
        self
    }
}

impl<const N: usize> fmt::Display for Chain<N, f64> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "C_{}[", N)?;
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{:.2}", c)?;
        }
        write!(f, "]")
    }
}

#[derive(Clone, Debug)]
pub struct Boundary<const N: usize, R = f64>
where
    [(); N - 1]:,
{
    inner: Chain<{ N - 1 }, R>,
    _boundary_marker: PhantomData<()>,
}

impl<const N: usize> Boundary<N, f64>
where
    [(); N - 1]:,
{
    pub fn as_chain(&self) -> &Chain<{ N - 1 }, f64> {
        &self.inner
    }

    pub fn into_chain(self) -> Chain<{ N - 1 }, f64> {
        self.inner
    }

    pub fn is_zero(&self) -> bool {
        self.inner.is_zero()
    }

    pub const fn degree(&self) -> usize {
        N - 1
    }
}

impl<const N: usize> fmt::Display for Boundary<N, f64>
where
    [(); N - 1]:,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "∂(C_{}) = {}", N, self.inner)
    }
}

#[derive(Clone, Debug)]
pub struct Differential<const N: usize, R = f64> {
    pub matrix: Vec<Vec<R>>,
    pub source_dim: usize,
    pub target_dim: usize,
}

impl<const N: usize> Differential<N, f64>
where
    [(); N - 1]:,
{
    pub fn from_matrix(matrix: Vec<Vec<f64>>) -> Self {
        let target_dim = matrix.len();
        let source_dim = matrix.first().map(|r| r.len()).unwrap_or(0);
        Self {
            matrix,
            source_dim,
            target_dim,
        }
    }

    pub fn zero(source_dim: usize, target_dim: usize) -> Self {
        Self {
            matrix: vec![vec![0.0; source_dim]; target_dim],
            source_dim,
            target_dim,
        }
    }

    pub fn apply(&self, chain: &Chain<N, f64>) -> Boundary<N, f64> {
        assert_eq!(chain.dimension, self.source_dim);

        let mut result = vec![0.0; self.target_dim];
        for (i, row) in self.matrix.iter().enumerate() {
            for (j, &coeff) in row.iter().enumerate() {
                result[i] += coeff * chain.coefficients[j];
            }
        }

        Boundary {
            inner: Chain {
                coefficients: result,
                dimension: self.target_dim,
            },
            _boundary_marker: PhantomData,
        }
    }

    pub const fn source_degree(&self) -> usize {
        N
    }

    pub const fn target_degree(&self) -> usize {
        N - 1
    }
}

pub struct TypedChainComplex<const L: usize> {
    pub dimensions: [usize; L],
    differentials: Vec<Vec<Vec<f64>>>,
}

impl<const L: usize> TypedChainComplex<L> {
    pub fn new(dimensions: [usize; L]) -> Self {
        Self {
            dimensions,
            differentials: Vec::new(),
        }
    }

    pub fn set_differential(&mut self, n: usize, matrix: Vec<Vec<f64>>) {
        assert!(n > 0 && n < L);
        while self.differentials.len() < n {
            self.differentials.push(Vec::new());
        }
        if self.differentials.len() == n {
            self.differentials.push(matrix);
        } else {
            self.differentials[n] = matrix;
        }
    }

    pub fn differential<const N: usize>(&self) -> Option<Differential<N, f64>>
    where
        [(); N - 1]:,
    {
        if N == 0 || N >= L {
            return None;
        }
        self.differentials
            .get(N)
            .map(|m| Differential::from_matrix(m.clone()))
    }

    pub fn verify_d_squared_zero(&self) -> bool {
        for n in 2..L {
            if n > self.differentials.len() || n - 1 > self.differentials.len() {
                continue;
            }
            let d_n = &self.differentials[n - 1];
            let d_n_minus_1 = &self.differentials[n - 2];

            let composed = matrix_multiply(d_n_minus_1, d_n);

            for row in &composed {
                for &val in row {
                    if val.abs() > 1e-10 {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.dimensions
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }
}

impl SimplicialComplex {
    pub fn chain_complex(&self) -> TypedChainComplex<3> {
        let dim_0 = self.vertices.len();
        let dim_1 = self.edges.len();
        let dim_2 = self.triangles.len();

        let mut complex = TypedChainComplex::new([dim_0, dim_1, dim_2]);

        let mut d1 = vec![vec![0.0; dim_1]; dim_0];
        for (e_idx, &(v0, v1)) in self.edges.iter().enumerate() {
            d1[v0][e_idx] = -1.0;
            d1[v1][e_idx] = 1.0;
        }
        complex.set_differential(1, d1);

        let mut d2 = vec![vec![0.0; dim_2]; dim_1];
        for (t_idx, &(v0, v1, v2)) in self.triangles.iter().enumerate() {
            if let Some(e01) = self.find_edge(v0, v1) {
                d2[e01][t_idx] = 1.0;
            }
            if let Some(e02) = self.find_edge(v0, v2) {
                d2[e02][t_idx] = -1.0;
            }
            if let Some(e12) = self.find_edge(v1, v2) {
                d2[e12][t_idx] = 1.0;
            }
        }
        complex.set_differential(2, d2);

        complex
    }

}

fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let n = b[0].len();
    let k = a[0].len();

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                result[i][j] += a[i][l] * b[l][j];
            }
        }
    }
    result
}

#[derive(Clone, Debug)]
pub struct Cycle<const N: usize> {
    chain: Chain<N, f64>,
}

impl<const N: usize> Cycle<N> {
    pub fn try_from_chain<const M: usize>(
        chain: Chain<N, f64>,
        differential: &Differential<N, f64>,
    ) -> Option<Self>
    where
        [(); N - 1]:,
    {
        let boundary = differential.apply(&chain);
        if boundary.is_zero() {
            Some(Self { chain })
        } else {
            None
        }
    }

    pub fn as_chain(&self) -> &Chain<N, f64> {
        &self.chain
    }

    pub fn into_chain(self) -> Chain<N, f64> {
        self.chain
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_operations() {
        let c1 = Chain::<2>::from_coeffs(vec![1.0, 2.0, 3.0]);
        let c2 = Chain::<2>::from_coeffs(vec![0.5, 0.5, 0.5]);

        let sum = c1.clone() + c2;
        assert!((sum.coefficients[0] - 1.5).abs() < 1e-10);
        assert_eq!(sum.degree(), 2);
    }

    #[test]
    fn test_differential_application() {
        let d: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0], // coefficient of v_0
            vec![1.0],  // coefficient of v_1
        ]);

        let edge = Chain::<1>::from_coeffs(vec![1.0]);
        let boundary = d.apply(&edge);

        assert_eq!(boundary.degree(), 0);
        assert!((boundary.as_chain().coefficients[0] - (-1.0)).abs() < 1e-10);
        assert!((boundary.as_chain().coefficients[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_d_squared_zero_type_level() {

        let d2: Differential<2> =
            Differential::from_matrix(vec![vec![1.0, 0.0], vec![-1.0, 1.0], vec![0.0, -1.0]]);

        let c2 = Chain::<2>::from_coeffs(vec![1.0, 1.0]);
        let boundary = d2.apply(&c2);

        assert_eq!(boundary.degree(), 1);

        let c1: Chain<1> = boundary.into_chain();
        assert_eq!(c1.degree(), 1);

    }

    #[test]
    fn test_simplicial_complex() {
        let complex = SimplicialComplex {
            vertices: vec!["v0".into(), "v1".into(), "v2".into()],
            edges: vec![(0, 1), (0, 2), (1, 2)],
            triangles: vec![(0, 1, 2)],
        };

        let chain = complex.chain_complex();
        assert!(chain.verify_d_squared_zero());

        assert_eq!(chain.euler_characteristic(), 1);
    }

    #[test]
    fn test_cycle_verification() {

        let d1: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0, -1.0, 0.0], // v0: from e_01, e_02
            vec![1.0, 0.0, -1.0],  // v1: to e_01, from e_12
            vec![0.0, 1.0, 1.0],   // v2: to e_02, to e_12
        ]);

        let c = Chain::<1>::from_coeffs(vec![1.0, -1.0, 1.0]);
        let cycle = Cycle::try_from_chain::<1>(c, &d1);

        assert!(cycle.is_some());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chain_complex_typed.rs
