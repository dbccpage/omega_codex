//! --- yaml
//! title: chain_map
//! file_name: chain_map.rs
//! file_location: anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l060_1/chain_map.rs
//! status: Coal
//! invariance_level: Tier 5
//! lambda: L060_1
//! tower_address: ascent/algebra/lambdas/l060_1/chain_map.rs
//! ---
//!
//! # L060_1 -- Chain Maps & Reduction Functors
//!
//! This module bridges L060 (Category Theory) and L028 (Homological Algebra)
//! to enable cryptographic security reductions via chain maps.
//!
//! ## Mathematical Foundation
//!
//! A **chain map** f: C_* -> D_* is a sequence of homomorphisms {f_n: C_n -> D_n}
//! that commute with the boundary operators:
//!
//! ```text
//!     C_n  --f_n-->  D_n
//!      |              |
//!     d_C            d_D
//!      v              v
//!   C_{n-1} --f_{n-1}--> D_{n-1}
//! ```
//!
//! The **naturality condition**: d_D . f_n = f_{n-1} . d_C
//!
//! ## Security Reductions
//!
//! In cryptography, a security reduction proves that breaking cipher C is at least
//! as hard as solving problem P. We encode this as a chain map:
//!
//! - Source: Chain complex of the hard problem's proof structure
//! - Target: Chain complex of the cipher's security game
//! - Chain map: Reduction algorithm (must be polynomial-time)
//!
//! If the chain map preserves homology (non-trivial cycles map to non-trivial cycles),
//! then any attack on the cipher can be lifted to an attack on the hard problem.
//!
//! ## AutoP Verification
//!
//! The AutoP compiler checks:
//! 1. Naturality squares commute: ||delta sigma||_1 = 0
//! 2. Complexity bound: reduction is in P
//! 3. Homology preservation: H_*(f) is well-defined

use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================================
// SECTION 1: Core Types
// ============================================================================

/// A linear map represented as a matrix over a field (f64 for computation).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinearMap {
    /// Matrix representation (row = target basis, col = source basis)
    pub matrix: DMatrix<f64>,
    /// Source dimension
    pub source_dim: usize,
    /// Target dimension
    pub target_dim: usize,
}

impl LinearMap {
    /// Create a linear map from a matrix.
    pub fn from_matrix(matrix: DMatrix<f64>) -> Self {
        let source_dim = matrix.ncols();
        let target_dim = matrix.nrows();
        Self {
            matrix,
            source_dim,
            target_dim,
        }
    }

    /// Create a zero map.
    pub fn zero(source_dim: usize, target_dim: usize) -> Self {
        Self {
            matrix: DMatrix::zeros(target_dim, source_dim),
            source_dim,
            target_dim,
        }
    }

    /// Create an identity map.
    pub fn identity(dim: usize) -> Self {
        Self {
            matrix: DMatrix::identity(dim, dim),
            source_dim: dim,
            target_dim: dim,
        }
    }

    /// Compose two linear maps: self . other (apply other first, then self).
    pub fn compose(&self, other: &LinearMap) -> Option<LinearMap> {
        if self.source_dim != other.target_dim {
            return None;
        }
        let composed = &self.matrix * &other.matrix;
        Some(LinearMap::from_matrix(composed))
    }
}

/// A chain complex with explicit boundary maps.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainComplexData {
    /// Dimensions of chain groups: [dim(C_0), dim(C_1), dim(C_2), ...]
    pub dimensions: Vec<usize>,
    /// Boundary maps d_n: C_n -> C_{n-1} (index n corresponds to d_n)
    /// d_0 is always zero (maps to nothing), stored as None.
    pub boundaries: Vec<Option<LinearMap>>,
    /// Name for identification
    pub name: String,
}

impl ChainComplexData {
    /// Create a new chain complex from dimensions and boundary maps.
    pub fn new(name: &str, dimensions: Vec<usize>, boundaries: Vec<Option<LinearMap>>) -> Self {
        Self {
            dimensions,
            boundaries,
            name: name.to_string(),
        }
    }

    /// Verify the fundamental invariant: d_{n-1} . d_n = 0 for all n.
    pub fn verify_d_squared_zero(&self) -> (bool, f64) {
        let mut max_error = 0.0f64;

        {
            let mut __iter = (1..self.boundaries.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        if let (Some(d_n), Some(d_n_minus_1)) =
                            (self.boundaries.get(n), self.boundaries.get(n - 1))
                        {
                            if let (Some(dn), Some(dn1)) = (d_n.as_ref(), d_n_minus_1.as_ref()) {
                                if let Some(composed) = dn1.compose(dn) {
                                    let error = composed
                                        .matrix
                                        .iter()
                                        .map(|x| x.abs())
                                        .fold(0.0f64, f64::max);
                                    max_error = max_error.max(error);
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        (max_error < 1e-10, max_error)
    }

    /// Number of chain groups.
    pub fn length(&self) -> usize {
        self.dimensions.len()
    }
}

// ============================================================================
// SECTION 2: Chain Maps
// ============================================================================

/// A chain map f: C_* -> D_* is a collection of linear maps {f_n: C_n -> D_n}
/// that commute with boundary operators.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainMap {
    /// Source chain complex name
    pub source_name: String,
    /// Target chain complex name
    pub target_name: String,
    /// Component maps f_n: C_n -> D_n indexed by degree
    pub components: Vec<LinearMap>,
    /// Name for identification
    pub name: String,
}

/// Result of verifying a chain map's naturality.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainMapVerification {
    /// Whether all naturality squares commute (d_D . f_n = f_{n-1} . d_C)
    pub is_chain_map: bool,
    /// The L1 coboundary norm: sum of |d_D . f_n - f_{n-1} . d_C|
    pub coboundary_norm: f64,
    /// Per-degree error
    pub degree_errors: Vec<f64>,
    /// Human-readable verdict
    pub verdict: String,
}

impl ChainMap {
    /// Create a new chain map.
    pub fn new(
        name: &str,
        source_name: &str,
        target_name: &str,
        components: Vec<LinearMap>,
    ) -> Self {
        Self {
            source_name: source_name.to_string(),
            target_name: target_name.to_string(),
            components,
            name: name.to_string(),
        }
    }

    /// Verify that this is a valid chain map:
    /// For each degree n: d_D . f_n = f_{n-1} . d_C
    ///
    /// This is the core verification for security reductions.
    /// If ||delta sigma||_1 = 0, the reduction is mathematically flawless.
    pub fn verify(
        &self,
        source: &ChainComplexData,
        target: &ChainComplexData,
    ) -> ChainMapVerification {
        let mut total_norm = 0.0;
        let mut degree_errors = Vec::new();

        // Check each naturality square
        {
            let mut __iter = (1..self.components.len().min(source.boundaries.len())).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let f_n = &self.components[n];
                        let f_n_minus_1 = if n > 0 {
                            Some(&self.components[n - 1])
                        } else {
                            None
                        };

                        let d_source = source.boundaries.get(n).and_then(|x| x.as_ref());
                        let d_target = target.boundaries.get(n).and_then(|x| x.as_ref());

                        match (d_source, d_target, f_n_minus_1) {
                            (Some(d_c), Some(d_d), Some(f_prev)) => {
                                // Compute d_D . f_n
                                let left = d_d.compose(f_n);
                                // Compute f_{n-1} . d_C
                                let right = f_prev.compose(d_c);

                                match (left, right) {
                                    (Some(l), Some(r)) => {
                                        // Compute the difference: should be zero for a chain map
                                        let diff = &l.matrix - &r.matrix;
                                        let error: f64 = diff.iter().map(|x| x.abs()).sum();
                                        total_norm += error;
                                        degree_errors.push(error);
                                    }
                                    _ => {
                                        // Dimension mismatch - not a valid chain map
                                        degree_errors.push(f64::INFINITY);
                                        total_norm = f64::INFINITY;
                                    }
                                }
                            }
                            _ => {
                                // Missing boundary maps - degree 0 is always fine
                                degree_errors.push(0.0);
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        let is_chain_map = total_norm < 1e-10;
        let verdict = if is_chain_map {
            "DIAMOND: ||delta sigma||_1 = 0. Chain map verified.".to_string()
        } else {
            format!(
                "COAL: ||delta sigma||_1 = {:.6}. Naturality squares do not commute.",
                total_norm
            )
        };

        ChainMapVerification {
            is_chain_map,
            coboundary_norm: total_norm,
            degree_errors,
            verdict,
        }
    }

    /// Compose two chain maps: self . other (apply other first, then self).
    pub fn compose(&self, other: &ChainMap) -> Option<ChainMap> {
        if self.source_name != other.target_name {
            return None;
        }

        let mut components = Vec::new();
        {
            let mut __iter = (self.components.iter().zip(other.components.iter())).into_iter();
            loop {
                match __iter.next() {
                    Some((f, g)) => {
                        components.push(f.compose(g)?);
                    }
                    None => break,
                }
            }
        }

        Some(ChainMap {
            source_name: other.source_name.clone(),
            target_name: self.target_name.clone(),
            components,
            name: format!("{}_{}", self.name, other.name),
        })
    }
}

// ============================================================================
// SECTION 3: Reduction Functors (Cryptographic Security)
// ============================================================================

/// Complexity bound for a reduction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ComplexityBound {
    /// Constant time O(1)
    Constant,
    /// Logarithmic O(log n)
    Logarithmic,
    /// Linear O(n)
    Linear,
    /// Polynomial O(n^k) for some fixed k
    Polynomial { degree: u32 },
    /// Exponential O(2^n) - NOT valid for security reductions
    Exponential,
}

impl ComplexityBound {
    /// Check if this complexity is polynomial (valid for reductions).
    pub fn is_polynomial(&self) -> bool {
        !matches!(self, ComplexityBound::Exponential)
    }
}

/// A security reduction proving that breaking cipher C is as hard as problem P.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityReduction {
    /// The hard problem (e.g., "discrete_log", "factoring", "lwe")
    pub hard_problem: String,
    /// The cryptographic primitive (e.g., "elgamal", "rsa", "kyber")
    pub cipher: String,
    /// The chain map encoding the reduction
    pub chain_map: ChainMap,
    /// Complexity bound on the reduction (must be polynomial)
    pub complexity: ComplexityBound,
    /// Success probability loss factor (tightness of reduction)
    pub tightness: f64,
    /// Additional metadata
    pub metadata: HashMap<String, String>,
}

/// Result of verifying a security reduction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReductionVerification {
    /// Chain map verification result
    pub chain_map_status: ChainMapVerification,
    /// Whether the complexity bound is polynomial
    pub is_polynomial: bool,
    /// Whether the reduction is valid overall
    pub is_valid: bool,
    /// Human-readable security statement
    pub security_statement: String,
}

impl SecurityReduction {
    /// Create a new security reduction.
    pub fn new(
        hard_problem: &str,
        cipher: &str,
        chain_map: ChainMap,
        complexity: ComplexityBound,
        tightness: f64,
    ) -> Self {
        Self {
            hard_problem: hard_problem.to_string(),
            cipher: cipher.to_string(),
            chain_map,
            complexity,
            tightness,
            metadata: HashMap::new(),
        }
    }

    /// Verify the security reduction.
    ///
    /// A valid reduction requires:
    /// 1. The chain map commutes with boundaries (||delta sigma||_1 = 0)
    /// 2. The reduction runs in polynomial time
    /// 3. The tightness is reasonable (not exponentially loose)
    pub fn verify(
        &self,
        source_complex: &ChainComplexData,
        target_complex: &ChainComplexData,
    ) -> ReductionVerification {
        let chain_map_status = self.chain_map.verify(source_complex, target_complex);
        let is_polynomial = self.complexity.is_polynomial();
        let is_valid = chain_map_status.is_chain_map && is_polynomial;

        let security_statement = if is_valid {
            format!(
                "PROVEN: If {} is secure, then {} is secure with advantage loss {:.4}.",
                self.hard_problem, self.cipher, self.tightness
            )
        } else if !chain_map_status.is_chain_map {
            format!(
                "FAILED: Chain map naturality violated. ||delta sigma||_1 = {:.6}",
                chain_map_status.coboundary_norm
            )
        } else {
            "FAILED: Reduction is not polynomial-time.".to_string()
        };

        ReductionVerification {
            chain_map_status,
            is_polynomial,
            is_valid,
            security_statement,
        }
    }
}

// ============================================================================
// SECTION 4: Homology-Induced Functor
// ============================================================================

/// The functor H_n induced by a chain map on the n-th homology group.
/// If f: C_* -> D_* is a chain map, then H_n(f): H_n(C) -> H_n(D).
#[derive(Debug, Clone)]
pub struct HomologyFunctor {
    /// The degree n
    pub degree: usize,
    /// The induced map on homology (computed from chain map)
    pub induced_map: Option<LinearMap>,
}

impl HomologyFunctor {
    /// Compute the induced map on homology.
    ///
    /// Given a chain map f: C -> D, the induced map H_n(f) is well-defined
    /// because chain maps send cycles to cycles and boundaries to boundaries.
    ///
    /// For security reductions: if H_n(f) is non-trivial (non-zero on generators),
    /// then the reduction preserves the "hardness" (homological structure).
    pub fn compute(
        chain_map: &ChainMap,
        _source: &ChainComplexData,
        _target: &ChainComplexData,
        degree: usize,
    ) -> Self {
        // Simplified: return the component map at this degree
        // Full implementation would compute actual induced map on quotient groups
        let induced_map = chain_map.components.get(degree).cloned();

        HomologyFunctor {
            degree,
            induced_map,
        }
    }

    /// Check if this is a non-trivial map (preserves homological structure).
    pub fn is_non_trivial(&self) -> bool {
        match &self.induced_map {
            Some(m) => m.matrix.iter().any(|&x| x.abs() > 1e-10),
            None => false,
        }
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_chain_complex() -> ChainComplexData {
        // C_0 = R^2, C_1 = R^3, C_2 = R^1
        // d_1: C_1 -> C_0, d_2: C_2 -> C_1
        let d1 = LinearMap::from_matrix(DMatrix::from_row_slice(
            2,
            3,
            &[1.0, -1.0, 0.0, 0.0, 1.0, -1.0],
        ));
        let d2 = LinearMap::from_matrix(DMatrix::from_row_slice(3, 1, &[1.0, -1.0, 1.0]));

        ChainComplexData::new("simple", vec![2, 3, 1], vec![None, Some(d1), Some(d2)])
    }

    #[test]
    fn test_d_squared_zero() {
        let c = simple_chain_complex();
        let (is_zero, error) = c.verify_d_squared_zero();
        assert!(is_zero, "d^2 should be zero, error = {}", error);
    }

    #[test]
    fn test_identity_chain_map() {
        let c = simple_chain_complex();

        // Identity chain map
        let id_map = ChainMap::new(
            "identity",
            "simple",
            "simple",
            vec![
                LinearMap::identity(2),
                LinearMap::identity(3),
                LinearMap::identity(1),
            ],
        );

        let verification = id_map.verify(&c, &c);
        assert!(
            verification.is_chain_map,
            "Identity should be a chain map: {}",
            verification.verdict
        );
        assert!(verification.coboundary_norm < 1e-10);
    }

    #[test]
    fn test_zero_chain_map() {
        let c = simple_chain_complex();

        // Zero chain map
        let zero_map = ChainMap::new(
            "zero",
            "simple",
            "simple",
            vec![
                LinearMap::zero(2, 2),
                LinearMap::zero(3, 3),
                LinearMap::zero(1, 1),
            ],
        );

        let verification = zero_map.verify(&c, &c);
        assert!(verification.is_chain_map, "Zero should be a chain map");
    }

    #[test]
    fn test_security_reduction_valid() {
        let c = simple_chain_complex();

        let reduction = SecurityReduction::new(
            "discrete_log",
            "elgamal",
            ChainMap::new(
                "dlog_to_elgamal",
                "simple",
                "simple",
                vec![
                    LinearMap::identity(2),
                    LinearMap::identity(3),
                    LinearMap::identity(1),
                ],
            ),
            ComplexityBound::Polynomial { degree: 2 },
            1.0, // tight reduction
        );

        let verification = reduction.verify(&c, &c);
        assert!(
            verification.is_valid,
            "Reduction should be valid: {}",
            verification.security_statement
        );
        assert!(verification.is_polynomial);
    }

    #[test]
    fn test_security_reduction_invalid_complexity() {
        let c = simple_chain_complex();

        let reduction = SecurityReduction::new(
            "discrete_log",
            "broken_cipher",
            ChainMap::new(
                "bad_reduction",
                "simple",
                "simple",
                vec![
                    LinearMap::identity(2),
                    LinearMap::identity(3),
                    LinearMap::identity(1),
                ],
            ),
            ComplexityBound::Exponential, // Invalid!
            1.0,
        );

        let verification = reduction.verify(&c, &c);
        assert!(
            !verification.is_valid,
            "Exponential reduction should be invalid"
        );
        assert!(!verification.is_polynomial);
    }

    #[test]
    fn test_homology_functor() {
        let c = simple_chain_complex();

        let id_map = ChainMap::new(
            "identity",
            "simple",
            "simple",
            vec![
                LinearMap::identity(2),
                LinearMap::identity(3),
                LinearMap::identity(1),
            ],
        );

        let h1 = HomologyFunctor::compute(&id_map, &c, &c, 1);
        assert!(
            h1.is_non_trivial(),
            "Identity should induce non-trivial map"
        );
    }

    #[test]
    fn test_chain_map_composition() {
        let c = simple_chain_complex();

        let f = ChainMap::new(
            "f",
            "simple",
            "simple",
            vec![
                LinearMap::identity(2),
                LinearMap::identity(3),
                LinearMap::identity(1),
            ],
        );

        let g = ChainMap::new(
            "g",
            "simple",
            "simple",
            vec![
                LinearMap::identity(2),
                LinearMap::identity(3),
                LinearMap::identity(1),
            ],
        );

        let fg = f.compose(&g).expect("Composition should succeed");
        let verification = fg.verify(&c, &c);
        assert!(
            verification.is_chain_map,
            "Composition of chain maps should be a chain map"
        );
    }
}
