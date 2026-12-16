// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__jordan.rs bytes=12904 sha256=5d52edac035cf370d3326d207a290f5062f4b22aff442ae3e98d77222f2c274e
//! --- yaml
//! title: jordan
//! file_name: jordan.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l013/jordan.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Linear Algebra
//! substrate: Rust
//! version: 1
//! ---
//! # L013 Jordan — Jordan Normal Form and Invariant Subspaces
//!
//! Test 14: Extract invariant subspaces from eigendecomposition of a defective
//! 4x4 complex matrix, confirming the Jordan normal form.
//!
//! Mathematical foundation:
//!   A defective matrix has fewer eigenvectors than dimension.
//!   Jordan form: J = P^{-1} A P where J has Jordan blocks.
//!   Invariant subspace: AV subset V for subspace V.
//!   Generalized eigenvectors: (A - lambda*I)^k v = 0 for some k.
//!
//! Tower bridges:
//!   down -> l009 (complex arithmetic)
//!   lateral -> l013/linalg, l013/hilbert (spectral methods)
//!   up -> l026 (representation theory), l053 (spectral theory)

use crate::ascent::lambdas::l097::sbe::complex::C64;

// ============================================================================
// Complex Matrix Operations
// ============================================================================

/// Complex matrix as vector of rows.
#[derive(Debug, Clone)]
pub struct CMatrix {
    pub rows: Vec<Vec<C64>>,
    pub n: usize,
}

impl CMatrix {
    pub fn new(n: usize) -> Self {
        let zero = C64 { re: 0.0, im: 0.0 };
        Self {
            rows: vec![vec![zero; n]; n],
            n,
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::new(n);
        for i in 0..n {
            m.rows[i][i] = C64 { re: 1.0, im: 0.0 };
        }
        m
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        self.rows[i][j]
    }

    pub fn set(&mut self, i: usize, j: usize, val: C64) {
        self.rows[i][j] = val;
    }

    /// Matrix-vector multiplication: A * v
    pub fn apply(&self, v: &[C64]) -> Vec<C64> {
        (0..self.n)
            .map(|i| {
                let mut sum = C64 { re: 0.0, im: 0.0 };
                for j in 0..self.n {
                    sum = sum + self.rows[i][j] * v[j];
                }
                sum
            })
            .collect()
    }

    /// A - lambda * I
    pub fn subtract_scalar(&self, lambda: C64) -> Self {
        let mut result = self.clone();
        for i in 0..self.n {
            result.rows[i][i] = result.rows[i][i] - lambda;
        }
        result
    }

    /// Matrix multiplication: A * B
    pub fn mul(&self, other: &CMatrix) -> Self {
        let mut result = Self::new(self.n);
        for i in 0..self.n {
            for j in 0..self.n {
                let mut sum = C64 { re: 0.0, im: 0.0 };
                for k in 0..self.n {
                    sum = sum + self.rows[i][k] * other.rows[k][j];
                }
                result.rows[i][j] = sum;
            }
        }
        result
    }
}

// ============================================================================
// Jordan Form Detection
// ============================================================================

/// Jordan block of size k with eigenvalue lambda.
#[derive(Debug, Clone)]
pub struct JordanBlock {
    pub eigenvalue: C64,
    pub size: usize,
}

/// Result of Jordan analysis.
#[derive(Debug)]
pub struct JordanResult {
    pub blocks: Vec<JordanBlock>,
    pub is_defective: bool,
    pub algebraic_multiplicities: Vec<(C64, usize)>,
    pub geometric_multiplicities: Vec<(C64, usize)>,
}

/// Create example defective 4x4 matrix.
/// A has eigenvalue 2 with algebraic multiplicity 4 but geometric multiplicity 2.
/// Jordan form: J = [[2,1,0,0], [0,2,0,0], [0,0,2,1], [0,0,0,2]]
/// Two 2x2 Jordan blocks.
pub fn example_defective_4x4() -> CMatrix {
    // A = [[2,1,0,0], [0,2,0,0], [0,0,2,1], [0,0,0,2]] in basis that reveals structure
    // We'll create a similar matrix:
    // A' = P * J * P^{-1} where P is some invertible matrix
    // For simplicity, we use the Jordan form directly as our example.

    let mut m = CMatrix::new(4);
    let two = C64 { re: 2.0, im: 0.0 };
    let one = C64 { re: 1.0, im: 0.0 };

    // Jordan form with two 2x2 blocks for eigenvalue 2
    m.set(0, 0, two);
    m.set(0, 1, one);
    m.set(1, 1, two);
    m.set(2, 2, two);
    m.set(2, 3, one);
    m.set(3, 3, two);

    m
}

/// Create a more interesting defective matrix with distinct eigenvalues.
/// Eigenvalues: 1 (multiplicity 2, geometric 1), 3 (multiplicity 2, geometric 1)
pub fn example_defective_distinct() -> CMatrix {
    let mut m = CMatrix::new(4);
    let one = C64 { re: 1.0, im: 0.0 };
    let three = C64 { re: 3.0, im: 0.0 };
    let unit = C64 { re: 1.0, im: 0.0 };

    // Jordan form: diag(J_2(1), J_2(3))
    m.set(0, 0, one);
    m.set(0, 1, unit);
    m.set(1, 1, one);
    m.set(2, 2, three);
    m.set(2, 3, unit);
    m.set(3, 3, three);

    m
}

/// Compute nullity of (A - lambda*I)^k (dimension of kernel).
/// This helps determine Jordan block sizes.
fn nullity_power(a: &CMatrix, lambda: C64, k: usize) -> usize {
    // Compute (A - lambda*I)^k
    let a_minus_lambda = a.subtract_scalar(lambda);
    let mut power = CMatrix::identity(a.n);

    for _ in 0..k {
        power = power.mul(&a_minus_lambda);
    }

    // Count approximately zero columns (simplified approach)
    // In practice, you'd use rank computation
    let mut null_dim = 0;
    for j in 0..a.n {
        let col_norm: f64 = (0..a.n).map(|i| power.get(i, j).norm()).sum();
        if col_norm < 1e-10 {
            null_dim += 1;
        }
    }

    null_dim
}

/// Analyze Jordan structure of a matrix.
/// Returns information about Jordan blocks.
pub fn analyze_jordan(a: &CMatrix, eigenvalues: &[C64]) -> JordanResult {
    let mut blocks = Vec::new();
    let mut alg_mults = Vec::new();
    let mut geo_mults = Vec::new();

    // For each distinct eigenvalue
    let mut seen: Vec<C64> = Vec::new();
    for &lambda in eigenvalues {
        // Check if already processed
        if seen.iter().any(|&s| (s - lambda).norm() < 1e-10) {
            continue;
        }
        seen.push(lambda);

        // Count algebraic multiplicity
        let alg_mult = eigenvalues
            .iter()
            .filter(|&&e| (e - lambda).norm() < 1e-10)
            .count();

        // Geometric multiplicity = nullity(A - lambda*I)
        let geo_mult = nullity_power(a, lambda, 1).max(1);

        alg_mults.push((lambda, alg_mult));
        geo_mults.push((lambda, geo_mult));

        // Determine block structure from nullity sequence
        // nullity((A-lambda*I)^k) - nullity((A-lambda*I)^{k-1}) = # blocks of size >= k
        let num_blocks = geo_mult;

        // For simplicity, if alg_mult > geo_mult, we have defective structure
        if num_blocks > 0 {
            let block_size = alg_mult / num_blocks;
            for _ in 0..num_blocks {
                blocks.push(JordanBlock {
                    eigenvalue: lambda,
                    size: block_size,
                });
            }
        }
    }

    let is_defective = blocks.iter().any(|b| b.size > 1);

    JordanResult {
        blocks,
        is_defective,
        algebraic_multiplicities: alg_mults,
        geometric_multiplicities: geo_mults,
    }
}

/// Extract invariant subspace for eigenvalue lambda.
/// Returns basis vectors spanning the generalized eigenspace.
pub fn invariant_subspace(a: &CMatrix, lambda: C64) -> Vec<Vec<C64>> {
    // Find vectors v such that (A - lambda*I)^n * v = 0
    let a_minus_lambda = a.subtract_scalar(lambda);
    let power = a_minus_lambda
        .mul(&a_minus_lambda)
        .mul(&a_minus_lambda)
        .mul(&a_minus_lambda);

    // Look for vectors in kernel of power
    // Simplified: find standard basis vectors that map to near-zero
    let mut basis = Vec::new();
    for j in 0..a.n {
        let mut ej = vec![C64 { re: 0.0, im: 0.0 }; a.n];
        ej[j] = C64 { re: 1.0, im: 0.0 };

        let image = power.apply(&ej);
        let norm: f64 = image.iter().map(|c| c.norm()).sum();

        if norm < 1e-8 {
            basis.push(ej);
        }
    }

    basis
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_matrix_identity() {
        let id = CMatrix::identity(3);
        let v = vec![
            C64 { re: 1.0, im: 2.0 },
            C64 { re: 3.0, im: 4.0 },
            C64 { re: 5.0, im: 6.0 },
        ];

        let result = id.apply(&v);
        for (a, b) in v.iter().zip(result.iter()) {
            assert!((a.re - b.re).abs() < 1e-10);
            assert!((a.im - b.im).abs() < 1e-10);
        }
    }

    #[test]
    fn test_matrix_subtract_scalar() {
        let mut m = CMatrix::new(2);
        m.set(0, 0, C64 { re: 5.0, im: 0.0 });
        m.set(1, 1, C64 { re: 3.0, im: 0.0 });

        let m_minus_2 = m.subtract_scalar(C64 { re: 2.0, im: 0.0 });

        assert!((m_minus_2.get(0, 0).re - 3.0).abs() < 1e-10);
        assert!((m_minus_2.get(1, 1).re - 1.0).abs() < 1e-10);
    }

    /// Test 14: Jordan normal form extraction from defective matrix
    #[test]
    fn test_14_jordan_invariant_subspaces() {
        let a = example_defective_4x4();

        // Known eigenvalues: all 2 with algebraic multiplicity 4
        let eigenvalues = vec![
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&a, &eigenvalues);

        // Should be defective
        assert!(
            jordan.is_defective,
            "Test 14 FAILED: Matrix should be defective (alg mult > geo mult)"
        );

        // Check algebraic multiplicity
        assert_eq!(
            jordan.algebraic_multiplicities.len(),
            1,
            "Should have exactly one distinct eigenvalue"
        );
        assert_eq!(
            jordan.algebraic_multiplicities[0].1, 4,
            "Algebraic multiplicity should be 4"
        );

        // Extract invariant subspace
        let lambda = C64 { re: 2.0, im: 0.0 };
        let subspace = invariant_subspace(&a, lambda);

        // Verify invariance: A * v in span(subspace) for v in subspace
        for v in &subspace {
            let av = a.apply(v);

            // av should be in the generalized eigenspace
            // For Jordan block with eigenvalue 2, (A-2I)^2 * v = 0
            let a_minus_lambda = a.subtract_scalar(lambda);
            let av_shifted = a_minus_lambda.apply(&av);

            // Second application
            let av_shifted2 = a_minus_lambda.apply(&av_shifted);
            let norm: f64 = av_shifted2.iter().map(|c| c.norm()).sum();

            assert!(
                norm < 1e-6,
                "Test 14: Invariant subspace property violated, ||(A-lambda*I)^2 * Av|| = {}",
                norm
            );
        }

        // Verify Jordan block structure: should have blocks of size 2
        assert!(
            jordan.blocks.iter().all(|b| b.size <= 2),
            "Jordan blocks should have size <= 2 for this matrix"
        );
    }

    #[test]
    fn test_jordan_distinct_eigenvalues() {
        let a = example_defective_distinct();

        // Eigenvalues: 1, 1, 3, 3
        let eigenvalues = vec![
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 3.0, im: 0.0 },
            C64 { re: 3.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&a, &eigenvalues);

        assert!(jordan.is_defective, "Should be defective");
        assert_eq!(
            jordan.algebraic_multiplicities.len(),
            2,
            "Should have 2 distinct eigenvalues"
        );
    }

    #[test]
    fn test_diagonalizable_matrix() {
        // Non-defective: identity matrix
        let id = CMatrix::identity(3);
        let eigenvalues = vec![
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&id, &eigenvalues);

        // Identity is diagonalizable (not defective in Jordan sense)
        // All blocks have size 1
        assert!(
            jordan.blocks.iter().all(|b| b.size == 1),
            "Identity matrix should have 1x1 Jordan blocks"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__jordan.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__jordan.rs bytes=8615 sha256=84c7793793516e88794b51c6f837cf3250d2dc41d356183183ff1382e9371a4f

use crate::ascent::lambdas::l097::sbe::complex::C64;

#[derive(Debug, Clone)]
pub struct CMatrix {
    pub rows: Vec<Vec<C64>>,
    pub n: usize,
}

impl CMatrix {
    pub fn new(n: usize) -> Self {
        let zero = C64 { re: 0.0, im: 0.0 };
        Self {
            rows: vec![vec![zero; n]; n],
            n,
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::new(n);
        for i in 0..n {
            m.rows[i][i] = C64 { re: 1.0, im: 0.0 };
        }
        m
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        self.rows[i][j]
    }

    pub fn set(&mut self, i: usize, j: usize, val: C64) {
        self.rows[i][j] = val;
    }

    pub fn apply(&self, v: &[C64]) -> Vec<C64> {
        (0..self.n)
            .map(|i| {
                let mut sum = C64 { re: 0.0, im: 0.0 };
                for j in 0..self.n {
                    sum = sum + self.rows[i][j] * v[j];
                }
                sum
            })
            .collect()
    }

    pub fn subtract_scalar(&self, lambda: C64) -> Self {
        let mut result = self.clone();
        for i in 0..self.n {
            result.rows[i][i] = result.rows[i][i] - lambda;
        }
        result
    }

    pub fn mul(&self, other: &CMatrix) -> Self {
        let mut result = Self::new(self.n);
        for i in 0..self.n {
            for j in 0..self.n {
                let mut sum = C64 { re: 0.0, im: 0.0 };
                for k in 0..self.n {
                    sum = sum + self.rows[i][k] * other.rows[k][j];
                }
                result.rows[i][j] = sum;
            }
        }
        result
    }
}

#[derive(Debug, Clone)]
pub struct JordanBlock {
    pub eigenvalue: C64,
    pub size: usize,
}

#[derive(Debug)]
pub struct JordanResult {
    pub blocks: Vec<JordanBlock>,
    pub is_defective: bool,
    pub algebraic_multiplicities: Vec<(C64, usize)>,
    pub geometric_multiplicities: Vec<(C64, usize)>,
}

pub fn example_defective_4x4() -> CMatrix {

    let mut m = CMatrix::new(4);
    let two = C64 { re: 2.0, im: 0.0 };
    let one = C64 { re: 1.0, im: 0.0 };

    m.set(0, 0, two);
    m.set(0, 1, one);
    m.set(1, 1, two);
    m.set(2, 2, two);
    m.set(2, 3, one);
    m.set(3, 3, two);

    m
}

pub fn example_defective_distinct() -> CMatrix {
    let mut m = CMatrix::new(4);
    let one = C64 { re: 1.0, im: 0.0 };
    let three = C64 { re: 3.0, im: 0.0 };
    let unit = C64 { re: 1.0, im: 0.0 };

    m.set(0, 0, one);
    m.set(0, 1, unit);
    m.set(1, 1, one);
    m.set(2, 2, three);
    m.set(2, 3, unit);
    m.set(3, 3, three);

    m
}

fn nullity_power(a: &CMatrix, lambda: C64, k: usize) -> usize {
    let a_minus_lambda = a.subtract_scalar(lambda);
    let mut power = CMatrix::identity(a.n);

    for _ in 0..k {
        power = power.mul(&a_minus_lambda);
    }

    let mut null_dim = 0;
    for j in 0..a.n {
        let col_norm: f64 = (0..a.n).map(|i| power.get(i, j).norm()).sum();
        if col_norm < 1e-10 {
            null_dim += 1;
        }
    }

    null_dim
}

pub fn analyze_jordan(a: &CMatrix, eigenvalues: &[C64]) -> JordanResult {
    let mut blocks = Vec::new();
    let mut alg_mults = Vec::new();
    let mut geo_mults = Vec::new();

    let mut seen: Vec<C64> = Vec::new();
    for &lambda in eigenvalues {
        if seen.iter().any(|&s| (s - lambda).norm() < 1e-10) {
            continue;
        }
        seen.push(lambda);

        let alg_mult = eigenvalues
            .iter()
            .filter(|&&e| (e - lambda).norm() < 1e-10)
            .count();

        let geo_mult = nullity_power(a, lambda, 1).max(1);

        alg_mults.push((lambda, alg_mult));
        geo_mults.push((lambda, geo_mult));

        let num_blocks = geo_mult;

        if num_blocks > 0 {
            let block_size = alg_mult / num_blocks;
            for _ in 0..num_blocks {
                blocks.push(JordanBlock {
                    eigenvalue: lambda,
                    size: block_size,
                });
            }
        }
    }

    let is_defective = blocks.iter().any(|b| b.size > 1);

    JordanResult {
        blocks,
        is_defective,
        algebraic_multiplicities: alg_mults,
        geometric_multiplicities: geo_mults,
    }
}

pub fn invariant_subspace(a: &CMatrix, lambda: C64) -> Vec<Vec<C64>> {
    let a_minus_lambda = a.subtract_scalar(lambda);
    let power = a_minus_lambda
        .mul(&a_minus_lambda)
        .mul(&a_minus_lambda)
        .mul(&a_minus_lambda);

    let mut basis = Vec::new();
    for j in 0..a.n {
        let mut ej = vec![C64 { re: 0.0, im: 0.0 }; a.n];
        ej[j] = C64 { re: 1.0, im: 0.0 };

        let image = power.apply(&ej);
        let norm: f64 = image.iter().map(|c| c.norm()).sum();

        if norm < 1e-8 {
            basis.push(ej);
        }
    }

    basis
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_matrix_identity() {
        let id = CMatrix::identity(3);
        let v = vec![
            C64 { re: 1.0, im: 2.0 },
            C64 { re: 3.0, im: 4.0 },
            C64 { re: 5.0, im: 6.0 },
        ];

        let result = id.apply(&v);
        for (a, b) in v.iter().zip(result.iter()) {
            assert!((a.re - b.re).abs() < 1e-10);
            assert!((a.im - b.im).abs() < 1e-10);
        }
    }

    #[test]
    fn test_matrix_subtract_scalar() {
        let mut m = CMatrix::new(2);
        m.set(0, 0, C64 { re: 5.0, im: 0.0 });
        m.set(1, 1, C64 { re: 3.0, im: 0.0 });

        let m_minus_2 = m.subtract_scalar(C64 { re: 2.0, im: 0.0 });

        assert!((m_minus_2.get(0, 0).re - 3.0).abs() < 1e-10);
        assert!((m_minus_2.get(1, 1).re - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_14_jordan_invariant_subspaces() {
        let a = example_defective_4x4();

        let eigenvalues = vec![
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
            C64 { re: 2.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&a, &eigenvalues);

        assert!(
            jordan.is_defective,
            "Test 14 FAILED: Matrix should be defective (alg mult > geo mult)"
        );

        assert_eq!(
            jordan.algebraic_multiplicities.len(),
            1,
            "Should have exactly one distinct eigenvalue"
        );
        assert_eq!(
            jordan.algebraic_multiplicities[0].1, 4,
            "Algebraic multiplicity should be 4"
        );

        let lambda = C64 { re: 2.0, im: 0.0 };
        let subspace = invariant_subspace(&a, lambda);

        for v in &subspace {
            let av = a.apply(v);

            let a_minus_lambda = a.subtract_scalar(lambda);
            let av_shifted = a_minus_lambda.apply(&av);

            let av_shifted2 = a_minus_lambda.apply(&av_shifted);
            let norm: f64 = av_shifted2.iter().map(|c| c.norm()).sum();

            assert!(
                norm < 1e-6,
                "Test 14: Invariant subspace property violated, ||(A-lambda*I)^2 * Av|| = {}",
                norm
            );
        }

        assert!(
            jordan.blocks.iter().all(|b| b.size <= 2),
            "Jordan blocks should have size <= 2 for this matrix"
        );
    }

    #[test]
    fn test_jordan_distinct_eigenvalues() {
        let a = example_defective_distinct();

        let eigenvalues = vec![
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 3.0, im: 0.0 },
            C64 { re: 3.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&a, &eigenvalues);

        assert!(jordan.is_defective, "Should be defective");
        assert_eq!(
            jordan.algebraic_multiplicities.len(),
            2,
            "Should have 2 distinct eigenvalues"
        );
    }

    #[test]
    fn test_diagonalizable_matrix() {
        let id = CMatrix::identity(3);
        let eigenvalues = vec![
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
            C64 { re: 1.0, im: 0.0 },
        ];

        let jordan = analyze_jordan(&id, &eigenvalues);

        assert!(
            jordan.blocks.iter().all(|b| b.size == 1),
            "Identity matrix should have 1x1 Jordan blocks"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__jordan.rs
