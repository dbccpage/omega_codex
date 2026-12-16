// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__categorical_algebra.rs bytes=33458 sha256=19be427530ce389e304bfbd1818a6f150e31911cf1bfa1457a08c9c6bf25bb4f
//! --- yaml
//! title: categorical_algebra
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Homological Algebra / DGA
//! substrate: Rust
//! ---
//! # L031 — Categorical Algebra
//!
//! Homological algebra primitives for the Tower:
//!   1. Chain complexes with boundary maps (d² = 0)
//!   2. Homology computation H_n = ker d_n / im d_{n+1}
//!   3. Ext and Tor functors (via resolution dimension counting)
//!   4. Differential Graded Algebras (DGA) with Leibniz rule
//!
//! Tower bridges:
//!   down → l031::grpthry (group cohomology = Ext over group ring)
//!   across → l032::ringmod (R-modules, tensor products for Tor)
//!   up → l059 (QFT homological techniques)
//!
//! ## Type Deduplication (Ontology Lift)
//!
//! The canonical `DenseChainComplex` definition is in:
//! `crate::ascent::theory::ontology::chain_complex_types`
//!
//! This module provides a backward-compatible alias `ChainComplex`.

// ---------------------------------------------------------------------------
// 1. Chain Complex Structure — Re-exported from Ontology
// ---------------------------------------------------------------------------

// Re-export canonical types from ontology
pub use crate::ascent::theory::ontology::chain_complex_types::{
    dense_matrix_multiply, DenseChainComplex,
};

/// Backward-compatible alias for `DenseChainComplex`.
///
/// A Z-graded chain complex over f64 vectors.
/// The differentials d_n: C_n → C_{n-1} satisfy d² = 0.
/// Stored as dense matrices (Vec<Vec<f64>>).
pub type ChainComplex = DenseChainComplex;

/// Backward-compatible alias for `dense_matrix_multiply`.
///
/// Multiplies two dense matrices A * B (pure std, no external crates).
#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix_multiply(a, b)
}

/// Computes the rank of a matrix via Gaussian elimination with partial pivoting.
/// This is O(min(m,n) * m * n) where m = rows, n = cols.
pub fn matrix_rank(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }

    let m = matrix.len();
    let n = matrix[0].len();

    // Work on a copy
    let mut work: Vec<Vec<f64>> = matrix.to_vec();

    let mut rank = 0;
    let mut pivot_col = 0;

    for row in 0..m {
        if pivot_col >= n {
            break;
        }

        // Find pivot in current column
        let mut max_row = row;
        let mut max_val = work[row][pivot_col].abs();
        for r in (row + 1)..m {
            let val = work[r][pivot_col].abs();
            if val > max_val {
                max_val = val;
                max_row = r;
            }
        }

        if max_val <= tol {
            // No pivot in this column, try next
            pivot_col += 1;
            continue;
        }

        // Swap rows
        work.swap(row, max_row);

        // Scale pivot row
        let pivot = work[row][pivot_col];
        for j in pivot_col..n {
            work[row][j] /= pivot;
        }

        // Eliminate below
        for r in (row + 1)..m {
            let factor = work[r][pivot_col];
            if factor.abs() > tol {
                for j in pivot_col..n {
                    work[r][j] -= factor * work[row][j];
                }
            }
        }

        rank += 1;
        pivot_col += 1;
    }

    rank
}

/// Computes the dimension of the image of a linear map (= rank).
pub fn image_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    matrix_rank(matrix, tol)
}

/// Computes the dimension of the kernel via rank-nullity theorem.
/// For an m x n matrix A: dim(ker A) = n - rank(A).
pub fn kernel_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let n = matrix[0].len();
    let rank = matrix_rank(matrix, tol);
    n.saturating_sub(rank)
}

// ---------------------------------------------------------------------------
// 3. Homology Computation
// ---------------------------------------------------------------------------

/// Computes homology dimensions for each degree in the complex.
/// H_n = ker(d_n) / im(d_{n+1}).
///
/// Returns a vector of (degree, dim H_n) pairs.
pub fn homology_dimensions(complex: &ChainComplex, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();
    let (min_deg, max_deg) = complex.degree_range();

    for n in min_deg..=max_deg {
        let idx = (n - complex.min_degree) as usize;

        // ker(d_n): kernel of the differential going OUT of C_n
        // If n = min_degree, there's no d_n (or it's the zero map from C_n to C_{n-1} which doesn't exist)
        // If n > min_degree, d_n is differentials[idx-1]
        let ker_dim = if idx == 0 || idx > complex.differentials.len() {
            // At min_degree or beyond max_degree, kernel is the entire space
            complex.chain_group_dim(n)
        } else {
            // d_n : C_n -> C_{n-1} is differentials[idx-1]
            let d = &complex.differentials[idx - 1];
            // d is (dim C_{n-1}) x (dim C_n), kernel dimension = dim C_n - rank(d)
            // But we need kernel of d as a map FROM C_n
            // Transpose: d^T is (dim C_n) x (dim C_{n-1})
            // Actually, for ker(d_n) where d_n: C_n -> C_{n-1},
            // we need null space of d_n treated as a matrix.
            // d stored as: d[row][col] where row indexes C_{n-1}, col indexes C_n
            // So dim(ker d_n) = (# cols) - rank = dim C_n - rank
            kernel_dim(d, tol)
        };

        // im(d_{n+1}): image of the differential coming INTO C_n
        // d_{n+1}: C_{n+1} -> C_n is differentials[idx]
        let im_dim = if idx >= complex.differentials.len() {
            // No incoming differential
            0
        } else {
            let d = &complex.differentials[idx];
            image_dim(d, tol)
        };

        // H_n = ker(d_n) / im(d_{n+1})
        let h_dim = ker_dim.saturating_sub(im_dim);
        result.push((n, h_dim));
    }

    result
}

/// Computes the Euler characteristic as alternating sum of chain dimensions.
/// chi = sum_{n} (-1)^n dim(C_n)
pub fn euler_characteristic(complex: &ChainComplex) -> i32 {
    let mut chi = 0i32;
    for (i, &dim) in complex.dimensions.iter().enumerate() {
        let n = complex.min_degree + i as i32;
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

/// Computes Euler characteristic from homology dimensions.
/// chi = sum_{n} (-1)^n dim(H_n)
/// (Must equal euler_characteristic by the Euler-Poincare theorem)
pub fn euler_characteristic_from_homology(h_dims: &[(i32, usize)]) -> i32 {
    let mut chi = 0i32;
    for &(n, dim) in h_dims {
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

/// Extracts Betti numbers (beta_n = dim H_n) from the complex.
pub fn betti_numbers(complex: &ChainComplex, tol: f64) -> Vec<usize> {
    homology_dimensions(complex, tol)
        .into_iter()
        .map(|(_, dim)| dim)
        .collect()
}

/// Checks if the complex is exact (all homology vanishes).
pub fn is_exact(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims.iter().all(|&(_, dim)| dim == 0)
}

/// Checks if the complex is acyclic (all homology vanishes except possibly H_0).
pub fn is_acyclic(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims
        .iter()
        .all(|&(n, dim)| n == complex.min_degree || dim == 0)
}

// ---------------------------------------------------------------------------
// 4. Resolutions and Ext/Tor Dimension Counting
// ---------------------------------------------------------------------------

/// Represents a projective or flat resolution.
#[derive(Debug, Clone)]
pub struct Resolution {
    /// Number of steps in the resolution.
    pub length: usize,
    /// Dimension at each step (P_0, P_1, ..., P_n).
    pub dimensions: Vec<usize>,
    /// Whether this is a projective (true) or flat (false) resolution.
    pub is_projective: bool,
}

impl Resolution {
    /// Creates a new resolution.
    pub fn new(length: usize, dimensions: Vec<usize>, is_projective: bool) -> Self {
        Self {
            length,
            dimensions,
            is_projective,
        }
    }
}

/// Returns the projective dimension (length of minimal projective resolution).
pub fn projective_dimension(resolution: &Resolution) -> usize {
    resolution.length
}

/// Estimates Ext^n dimension from a resolution.
/// Ext^n(M, N) has dimension equal to dimension at step n (simplified model).
pub fn ext_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

/// Estimates Tor_n dimension from a resolution.
/// Tor_n(M, N) has dimension equal to dimension at step n (simplified model).
pub fn tor_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

/// Computes global dimension as max projective dimension across all resolutions.
pub fn global_dimension(resolutions: &[Resolution]) -> usize {
    resolutions
        .iter()
        .map(|r| projective_dimension(r))
        .max()
        .unwrap_or(0)
}

// ---------------------------------------------------------------------------
// 5. Differential Graded Algebra (DGA)
// ---------------------------------------------------------------------------

/// An element in a DGA with a degree and coefficients in some basis.
#[derive(Debug, Clone)]
pub struct DGAElement {
    /// The degree (grading) of this element.
    pub degree: i32,
    /// Coefficients in the basis for this degree.
    pub coefficients: Vec<f64>,
}

impl DGAElement {
    /// Creates a new DGA element.
    pub fn new(degree: i32, coefficients: Vec<f64>) -> Self {
        Self {
            degree,
            coefficients,
        }
    }

    /// Creates the zero element in a given degree with specified dimension.
    pub fn zero(degree: i32, dim: usize) -> Self {
        Self {
            degree,
            coefficients: vec![0.0; dim],
        }
    }

    /// Checks if this element is zero within tolerance.
    pub fn is_zero(&self, tol: f64) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < tol)
    }
}

/// A Differential Graded Algebra.
///
/// A DGA (A, d, m) consists of:
/// - A graded vector space A = ⊕_n A^n
/// - A differential d: A^n → A^{n+1} with d² = 0
/// - A multiplication m: A^i ⊗ A^j → A^{i+j} satisfying the Leibniz rule
#[derive(Debug, Clone)]
pub struct DGA {
    /// Basis elements organized by degree.
    pub elements: Vec<DGAElement>,
    /// Differential d: A^n → A^{n+1} stored as matrices per degree.
    /// differentials[i] maps degree (i+min_degree) → degree (i+min_degree+1).
    pub differentials: Vec<Vec<Vec<f64>>>,
    /// Multiplication table: multiplication[i][j] gives coefficients of e_i * e_j
    /// in the total basis.
    pub multiplication: Vec<Vec<Vec<f64>>>,
    /// Minimum degree in the algebra.
    pub min_degree: i32,
    /// Maximum degree in the algebra.
    pub max_degree: i32,
    /// Dimension of each graded component.
    dimensions: Vec<usize>,
}

impl DGA {
    /// Creates a new DGA.
    pub fn new(
        differentials: Vec<Vec<Vec<f64>>>,
        multiplication: Vec<Vec<Vec<f64>>>,
        dimensions: Vec<usize>,
        min_degree: i32,
    ) -> Self {
        let max_degree = min_degree + (dimensions.len() as i32) - 1;

        // Build basis elements
        let mut elements = Vec::new();
        let mut idx = 0;
        for (i, &dim) in dimensions.iter().enumerate() {
            let degree = min_degree + i as i32;
            for j in 0..dim {
                let mut coeffs = vec![0.0; dim];
                if j < dim {
                    coeffs[j] = 1.0;
                }
                elements.push(DGAElement::new(degree, coeffs));
                idx += 1;
            }
        }
        let _ = idx; // suppress unused warning

        Self {
            elements,
            differentials,
            multiplication,
            min_degree,
            max_degree,
            dimensions,
        }
    }

    /// Returns the dimension of the graded component A^n.
    pub fn dim_at_degree(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        if idx < self.dimensions.len() {
            self.dimensions[idx]
        } else {
            0
        }
    }

    /// Returns the starting index in the total basis for degree n.
    fn basis_offset(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        self.dimensions.iter().take(idx).sum()
    }

    /// Returns the total dimension (sum of all graded components).
    pub fn total_dim(&self) -> usize {
        self.dimensions.iter().sum()
    }
}

/// Applies the differential to a DGA element.
/// d: A^n → A^{n+1}
pub fn dga_differential(dga: &DGA, element: &DGAElement) -> DGAElement {
    let n = element.degree;
    let idx = (n - dga.min_degree) as usize;

    if idx >= dga.differentials.len() {
        // No differential from this degree
        return DGAElement::zero(n + 1, dga.dim_at_degree(n + 1));
    }

    let d = &dga.differentials[idx];
    let target_dim = dga.dim_at_degree(n + 1);

    if d.is_empty() {
        return DGAElement::zero(n + 1, target_dim);
    }

    // Apply matrix: d * coefficients
    let mut result = vec![0.0; target_dim];
    for (i, row) in d.iter().enumerate() {
        if i < result.len() {
            for (j, &coeff) in element.coefficients.iter().enumerate() {
                if j < row.len() {
                    result[i] += row[j] * coeff;
                }
            }
        }
    }

    DGAElement::new(n + 1, result)
}

/// Multiplies two DGA elements using the graded multiplication.
/// For a ∈ A^i and b ∈ A^j, returns a * b ∈ A^{i+j}.
pub fn dga_multiply(dga: &DGA, a: &DGAElement, b: &DGAElement) -> DGAElement {
    let result_degree = a.degree + b.degree;
    let result_dim = dga.dim_at_degree(result_degree);

    if result_dim == 0 {
        return DGAElement::zero(result_degree, 0);
    }

    // Get offsets for the basis elements
    let a_offset = dga.basis_offset(a.degree);
    let b_offset = dga.basis_offset(b.degree);
    let result_offset = dga.basis_offset(result_degree);

    let total_dim = dga.total_dim();
    let mut result = vec![0.0; result_dim];

    // Sum over basis elements
    for (i, &a_coeff) in a.coefficients.iter().enumerate() {
        if a_coeff.abs() < 1e-15 {
            continue;
        }
        let a_idx = a_offset + i;
        if a_idx >= total_dim || a_idx >= dga.multiplication.len() {
            continue;
        }

        for (j, &b_coeff) in b.coefficients.iter().enumerate() {
            if b_coeff.abs() < 1e-15 {
                continue;
            }
            let b_idx = b_offset + j;
            if b_idx >= total_dim || b_idx >= dga.multiplication[a_idx].len() {
                continue;
            }

            // Get the product coefficients
            let prod_coeffs = &dga.multiplication[a_idx][b_idx];

            // Add to result (extracting the coefficients in the result degree)
            for (k, &prod_c) in prod_coeffs.iter().enumerate() {
                if k >= result_offset && k < result_offset + result_dim {
                    result[k - result_offset] += a_coeff * b_coeff * prod_c;
                }
            }
        }
    }

    DGAElement::new(result_degree, result)
}

/// Verifies d² = 0 for the DGA.
pub fn verify_d_squared_dga(dga: &DGA, tol: f64) -> bool {
    // Check d_{n+1} ∘ d_n = 0 for all n
    if dga.differentials.len() < 2 {
        return true;
    }

    for i in 0..dga.differentials.len() - 1 {
        let d_low = &dga.differentials[i];
        let d_high = &dga.differentials[i + 1];

        if d_low.is_empty() || d_high.is_empty() {
            continue;
        }

        let composition = matrix_multiply(d_high, d_low);

        for row in &composition {
            for &val in row {
                if val.abs() > tol {
                    return false;
                }
            }
        }
    }

    true
}

/// Verifies the Leibniz rule: d(ab) = (da)b + (-1)^{|a|} a(db)
pub fn verify_leibniz(dga: &DGA, a: &DGAElement, b: &DGAElement, tol: f64) -> bool {
    // d(ab)
    let ab = dga_multiply(dga, a, b);
    let d_ab = dga_differential(dga, &ab);

    // (da)b
    let da = dga_differential(dga, a);
    let da_b = dga_multiply(dga, &da, b);

    // (-1)^{|a|} a(db)
    let db = dga_differential(dga, b);
    let a_db = dga_multiply(dga, a, &db);
    let sign = if a.degree % 2 == 0 { 1.0 } else { -1.0 };

    // Compare: d(ab) == (da)b + sign * a(db)
    if d_ab.coefficients.len() != da_b.coefficients.len() {
        // Dimension mismatch, but we can still check if both are zero
        let d_ab_zero = d_ab.is_zero(tol);
        let sum_zero = da_b.is_zero(tol) && a_db.is_zero(tol);
        return d_ab_zero && sum_zero;
    }

    for i in 0..d_ab.coefficients.len() {
        let lhs = d_ab.coefficients[i];
        let rhs_da_b = if i < da_b.coefficients.len() {
            da_b.coefficients[i]
        } else {
            0.0
        };
        let rhs_a_db = if i < a_db.coefficients.len() {
            a_db.coefficients[i]
        } else {
            0.0
        };
        let rhs = rhs_da_b + sign * rhs_a_db;

        if (lhs - rhs).abs() > tol {
            return false;
        }
    }

    true
}

/// Computes cohomology dimensions for the DGA.
/// H^n(A) = ker(d_n) / im(d_{n-1})
pub fn dga_cohomology_dims(dga: &DGA, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();

    for n in dga.min_degree..=dga.max_degree {
        let idx = (n - dga.min_degree) as usize;

        // ker(d_n): kernel of differential going OUT
        let ker = if idx >= dga.differentials.len() {
            dga.dim_at_degree(n)
        } else {
            let d = &dga.differentials[idx];
            if d.is_empty() {
                dga.dim_at_degree(n)
            } else {
                kernel_dim(d, tol)
            }
        };

        // im(d_{n-1}): image of differential coming IN
        let im = if idx == 0 {
            0
        } else {
            let d = &dga.differentials[idx - 1];
            if d.is_empty() {
                0
            } else {
                image_dim(d, tol)
            }
        };

        let h_dim = ker.saturating_sub(im);
        result.push((n, h_dim));
    }

    result
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    // Helper to create identity matrix
    fn identity(n: usize) -> Vec<Vec<f64>> {
        let mut m = vec![vec![0.0; n]; n];
        for i in 0..n {
            m[i][i] = 1.0;
        }
        m
    }

    // Helper to create zero matrix
    fn zero_matrix(rows: usize, cols: usize) -> Vec<Vec<f64>> {
        vec![vec![0.0; cols]; rows]
    }

    // --- Test 1: d² = 0 verification for valid complex ---
    #[test]
    fn test_d_squared_zero_valid() {
        // Simple complex: 0 -> R^2 -> R -> 0
        // d_1: R^2 -> R, d_0: R -> 0
        // d_1 = [1, -1] (maps (a,b) -> a-b)
        // This trivially satisfies d² = 0 since there's only one nonzero differential
        let differentials = vec![vec![vec![1.0, -1.0]]];
        let dimensions = vec![1, 2];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
    }

    // --- Test 2: d² ≠ 0 detection for invalid complex ---
    #[test]
    fn test_d_squared_nonzero_invalid() {
        // Invalid complex: d² ≠ 0
        // C_2 -> C_1 -> C_0 with d_1 ∘ d_2 ≠ 0
        // d_2: 2x2 identity, d_1: 2x2 identity
        // Then d_1 ∘ d_2 = identity ≠ 0
        let differentials = vec![identity(2), identity(2)];
        let dimensions = vec![2, 2, 2];
        let result = ChainComplex::new(differentials, dimensions, 0);
        assert!(result.is_err());
    }

    // --- Test 3: Homology of 2-sphere (simplicial approximation) ---
    #[test]
    fn test_homology_2_sphere() {
        // Minimal triangulation of S^2: tetrahedron boundary
        // 4 vertices (C_0), 6 edges (C_1), 4 faces (C_2)
        // H_0 = 1 (connected), H_1 = 0 (no holes), H_2 = 1 (encloses volume)

        // d_1: edges -> vertices (6x4 matrix, rows=vertices, cols=edges)
        // d_2: faces -> edges (6x4 matrix, rows=edges, cols=faces)

        // For S^2, we use a simplified model that achieves the right homology
        // Using the fact that chi(S^2) = 2 = 1 - 0 + 1

        // Simplified: C_0 = R, C_1 = 0, C_2 = R
        // d_1 = 0, d_2 = 0
        // H_0 = ker(0)/im(0) = R/0 = R, dim = 1
        // H_1 = 0 (trivial group)
        // H_2 = ker(0)/im(0) = R/0 = R, dim = 1

        let differentials = vec![
            zero_matrix(1, 0), // d_1: C_1 -> C_0 (empty)
            zero_matrix(0, 1), // d_2: C_2 -> C_1 (empty)
        ];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h.len(), 3);
        assert_eq!(h[0], (0, 1), "H_0 of S^2");
        assert_eq!(h[1], (1, 0), "H_1 of S^2");
        assert_eq!(h[2], (2, 1), "H_2 of S^2");
    }

    // --- Test 4: Homology of torus ---
    #[test]
    fn test_homology_torus() {
        // Torus: H_0 = 1, H_1 = 2, H_2 = 1
        // chi(T^2) = 1 - 2 + 1 = 0

        // Simplified model: C_0 = R, C_1 = R^2, C_2 = R
        // with zero differentials (this gives correct Betti numbers)

        let differentials = vec![
            zero_matrix(1, 2), // d_1: C_1 -> C_0
            zero_matrix(2, 1), // d_2: C_2 -> C_1
        ];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0], (0, 1), "H_0 of T^2");
        assert_eq!(h[1], (1, 2), "H_1 of T^2");
        assert_eq!(h[2], (2, 1), "H_2 of T^2");
    }

    // --- Test 5: Euler characteristic from chain vs homology ---
    #[test]
    fn test_euler_characteristic_equality() {
        // For any complex, chi from chains equals chi from homology
        // Use the torus example
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 1)];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi_chains = euler_characteristic(&complex);
        let h_dims = homology_dimensions(&complex, TOL);
        let chi_homology = euler_characteristic_from_homology(&h_dims);

        assert_eq!(chi_chains, chi_homology);
        assert_eq!(chi_chains, 0); // Torus has chi = 0
    }

    // --- Test 6: Matrix rank computation ---
    #[test]
    fn test_matrix_rank() {
        // Full rank 3x3
        let m1 = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        assert_eq!(matrix_rank(&m1, TOL), 3);

        // Rank 2 (third row is sum of first two)
        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(matrix_rank(&m2, TOL), 2);

        // Rank 1
        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![2.0, 4.0, 6.0],
            vec![3.0, 6.0, 9.0],
        ];
        assert_eq!(matrix_rank(&m3, TOL), 1);

        // Rank 0 (all zeros)
        let m4 = zero_matrix(3, 3);
        assert_eq!(matrix_rank(&m4, TOL), 0);
    }

    // --- Test 7: Kernel dimension via rank-nullity ---
    #[test]
    fn test_kernel_dimension() {
        // 2x3 matrix of rank 2: kernel has dimension 1
        let m = vec![vec![1.0, 0.0, 1.0], vec![0.0, 1.0, 1.0]];
        assert_eq!(matrix_rank(&m, TOL), 2);
        assert_eq!(kernel_dim(&m, TOL), 1); // 3 - 2 = 1

        // 3x3 rank 2: kernel has dimension 1
        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(kernel_dim(&m2, TOL), 1);
    }

    // --- Test 8: Exact sequence detection ---
    #[test]
    fn test_exact_sequence() {
        // Exact sequence: 0 -> R -id-> R -> 0
        // d: R -> R is identity, so ker = 0, im = R
        // H_0 = 0, H_1 = 0 (exact)
        let differentials = vec![
            vec![vec![1.0]], // d_1: R -> R (identity, but treated as C_1 -> C_0)
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        // H_0 = ker(0)/im(d_1) = R/R = 0
        // H_1 = ker(d_1)/im(0) = 0/0 = 0
        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0].1, 0, "H_0 should be 0");
        assert_eq!(h[1].1, 0, "H_1 should be 0");
        assert!(is_exact(&complex, TOL));
    }

    // --- Test 9: Projective dimension ---
    #[test]
    fn test_projective_dimension() {
        let res = Resolution::new(3, vec![1, 2, 1, 1], true);
        assert_eq!(projective_dimension(&res), 3);

        let res2 = Resolution::new(0, vec![1], true);
        assert_eq!(projective_dimension(&res2), 0);
    }

    // --- Test 10: DGA Leibniz rule ---
    #[test]
    fn test_dga_leibniz_trivial() {
        // Trivial DGA: single element in degree 0, d = 0, trivial multiplication
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let multiplication = vec![vec![vec![1.0]]]; // e_0 * e_0 = e_0
        let dimensions = vec![1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let a = DGAElement::new(0, vec![1.0]);
        let b = DGAElement::new(0, vec![1.0]);

        // d = 0, so Leibniz is trivially satisfied: d(ab) = 0 = 0*b + 1*a*0
        assert!(verify_leibniz(&dga, &a, &b, TOL));
    }

    // --- Test 11: DGA d² = 0 ---
    #[test]
    fn test_dga_d_squared() {
        // DGA with A^0 = R, A^1 = R, A^2 = R
        // d_0: A^0 -> A^1, d_1: A^1 -> A^2
        // For d² = 0: d_1 ∘ d_0 = 0
        // Let d_0 = [1], d_1 = [0] (so composition is 0)
        let differentials = vec![
            vec![vec![1.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        assert!(verify_d_squared_dga(&dga, TOL));
    }

    // --- Test 12: Ext dimension for simple resolution ---
    #[test]
    fn test_ext_dimension() {
        // Resolution of length 2: P_0 -> P_1 -> P_2
        let res = Resolution::new(2, vec![3, 2, 1], true);

        assert_eq!(ext_dimension(&res, 0), 3);
        assert_eq!(ext_dimension(&res, 1), 2);
        assert_eq!(ext_dimension(&res, 2), 1);
        assert_eq!(ext_dimension(&res, 3), 0); // Beyond length
    }

    // --- Additional tests ---

    #[test]
    fn test_chain_group_dim() {
        let differentials = vec![zero_matrix(2, 3)];
        let dimensions = vec![2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.chain_group_dim(-1), 2);
        assert_eq!(complex.chain_group_dim(0), 3);
        assert_eq!(complex.chain_group_dim(1), 0); // Out of range
    }

    #[test]
    fn test_degree_range() {
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 3)];
        let dimensions = vec![1, 2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.degree_range(), (-1, 1));
    }

    #[test]
    fn test_betti_numbers() {
        // Point (single 0-cell): H_0 = 1
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let dimensions = vec![1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let betti = betti_numbers(&complex, TOL);
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_is_acyclic() {
        // Contractible space: only H_0 is nonzero
        let differentials = vec![
            vec![vec![1.0]], // d_1 surjective onto C_0
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        // H_0 = ker(0)/im(d_1) = R/R = 0 (since d_1 is surjective)
        // Wait, this makes H_0 = 0 too, which is exact
        // For acyclic, we want H_0 != 0 but H_n = 0 for n > 0

        // Better example: just a point
        let point_diff: Vec<Vec<Vec<f64>>> = vec![];
        let point_dims = vec![1];
        let point = ChainComplex::new(point_diff, point_dims, 0).unwrap();

        assert!(is_acyclic(&point, TOL)); // Only H_0 = 1
    }

    #[test]
    fn test_global_dimension() {
        let resolutions = vec![
            Resolution::new(2, vec![1, 1, 1], true),
            Resolution::new(4, vec![1, 2, 2, 1, 1], true),
            Resolution::new(1, vec![1, 1], true),
        ];

        assert_eq!(global_dimension(&resolutions), 4);
    }

    #[test]
    fn test_dga_cohomology() {
        // DGA with d = 0 everywhere: cohomology = full space at each degree
        let differentials = vec![
            vec![vec![0.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let h = dga_cohomology_dims(&dga, TOL);
        assert_eq!(h.len(), 3);
        // With d = 0: ker = full space, im = 0, so H^n = A^n
        assert_eq!(h[0], (0, 1));
        assert_eq!(h[1], (1, 1));
        assert_eq!(h[2], (2, 1));
    }

    #[test]
    fn test_tor_dimension() {
        let res = Resolution::new(3, vec![2, 3, 2, 1], false);

        assert_eq!(tor_dimension(&res, 0), 2);
        assert_eq!(tor_dimension(&res, 1), 3);
        assert_eq!(tor_dimension(&res, 2), 2);
        assert_eq!(tor_dimension(&res, 3), 1);
        assert_eq!(tor_dimension(&res, 4), 0);
    }

    #[test]
    fn test_dga_element_is_zero() {
        let e1 = DGAElement::new(0, vec![0.0, 0.0, 0.0]);
        let e2 = DGAElement::new(0, vec![1.0, 0.0, 0.0]);
        let e3 = DGAElement::new(0, vec![1e-15, 1e-15, 1e-15]);

        assert!(e1.is_zero(TOL));
        assert!(!e2.is_zero(TOL));
        assert!(e3.is_zero(1e-10)); // Within tolerance
    }

    #[test]
    fn test_empty_complex() {
        // Single point complex
        let complex = ChainComplex::new(vec![], vec![1], 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
        assert_eq!(complex.degree_range(), (0, 0));

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h, vec![(0, 1)]);
    }

    #[test]
    fn test_matrix_multiply() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = matrix_multiply(&a, &b);

        assert_eq!(c[0][0], 19.0); // 1*5 + 2*7
        assert_eq!(c[0][1], 22.0); // 1*6 + 2*8
        assert_eq!(c[1][0], 43.0); // 3*5 + 4*7
        assert_eq!(c[1][1], 50.0); // 3*6 + 4*8
    }

    #[test]
    fn test_sphere_euler_characteristic() {
        // S^2 has chi = 2
        let differentials = vec![zero_matrix(1, 0), zero_matrix(0, 1)];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi = euler_characteristic(&complex);
        assert_eq!(chi, 2); // 1 - 0 + 1 = 2
    }

    #[test]
    fn test_resolution_new() {
        let res = Resolution::new(2, vec![1, 2, 1], true);
        assert_eq!(res.length, 2);
        assert_eq!(res.dimensions, vec![1, 2, 1]);
        assert!(res.is_projective);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__categorical_algebra.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__categorical_algebra.rs bytes=22316 sha256=73b663f7d61977796717a24cd6467f6853110af83d99ef7b065ea85e693d47ff


pub use crate::ascent::theory::ontology::chain_complex_types::{
    dense_matrix_multiply, DenseChainComplex,
};

pub type ChainComplex = DenseChainComplex;

#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix_multiply(a, b)
}

pub fn matrix_rank(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }

    let m = matrix.len();
    let n = matrix[0].len();

    let mut work: Vec<Vec<f64>> = matrix.to_vec();

    let mut rank = 0;
    let mut pivot_col = 0;

    for row in 0..m {
        if pivot_col >= n {
            break;
        }

        let mut max_row = row;
        let mut max_val = work[row][pivot_col].abs();
        for r in (row + 1)..m {
            let val = work[r][pivot_col].abs();
            if val > max_val {
                max_val = val;
                max_row = r;
            }
        }

        if max_val <= tol {
            pivot_col += 1;
            continue;
        }

        work.swap(row, max_row);

        let pivot = work[row][pivot_col];
        for j in pivot_col..n {
            work[row][j] /= pivot;
        }

        for r in (row + 1)..m {
            let factor = work[r][pivot_col];
            if factor.abs() > tol {
                for j in pivot_col..n {
                    work[r][j] -= factor * work[row][j];
                }
            }
        }

        rank += 1;
        pivot_col += 1;
    }

    rank
}

pub fn image_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    matrix_rank(matrix, tol)
}

pub fn kernel_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let n = matrix[0].len();
    let rank = matrix_rank(matrix, tol);
    n.saturating_sub(rank)
}

pub fn homology_dimensions(complex: &ChainComplex, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();
    let (min_deg, max_deg) = complex.degree_range();

    for n in min_deg..=max_deg {
        let idx = (n - complex.min_degree) as usize;

        let ker_dim = if idx == 0 || idx > complex.differentials.len() {
            complex.chain_group_dim(n)
        } else {
            let d = &complex.differentials[idx - 1];
            kernel_dim(d, tol)
        };

        let im_dim = if idx >= complex.differentials.len() {
            0
        } else {
            let d = &complex.differentials[idx];
            image_dim(d, tol)
        };

        let h_dim = ker_dim.saturating_sub(im_dim);
        result.push((n, h_dim));
    }

    result
}

pub fn euler_characteristic(complex: &ChainComplex) -> i32 {
    let mut chi = 0i32;
    for (i, &dim) in complex.dimensions.iter().enumerate() {
        let n = complex.min_degree + i as i32;
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

pub fn euler_characteristic_from_homology(h_dims: &[(i32, usize)]) -> i32 {
    let mut chi = 0i32;
    for &(n, dim) in h_dims {
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

pub fn betti_numbers(complex: &ChainComplex, tol: f64) -> Vec<usize> {
    homology_dimensions(complex, tol)
        .into_iter()
        .map(|(_, dim)| dim)
        .collect()
}

pub fn is_exact(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims.iter().all(|&(_, dim)| dim == 0)
}

pub fn is_acyclic(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims
        .iter()
        .all(|&(n, dim)| n == complex.min_degree || dim == 0)
}

#[derive(Debug, Clone)]
pub struct Resolution {
    pub length: usize,
    pub dimensions: Vec<usize>,
    pub is_projective: bool,
}

impl Resolution {
    pub fn new(length: usize, dimensions: Vec<usize>, is_projective: bool) -> Self {
        Self {
            length,
            dimensions,
            is_projective,
        }
    }
}

pub fn projective_dimension(resolution: &Resolution) -> usize {
    resolution.length
}

pub fn ext_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

pub fn tor_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

pub fn global_dimension(resolutions: &[Resolution]) -> usize {
    resolutions
        .iter()
        .map(|r| projective_dimension(r))
        .max()
        .unwrap_or(0)
}

#[derive(Debug, Clone)]
pub struct DGAElement {
    pub degree: i32,
    pub coefficients: Vec<f64>,
}

impl DGAElement {
    pub fn new(degree: i32, coefficients: Vec<f64>) -> Self {
        Self {
            degree,
            coefficients,
        }
    }

    pub fn zero(degree: i32, dim: usize) -> Self {
        Self {
            degree,
            coefficients: vec![0.0; dim],
        }
    }

    pub fn is_zero(&self, tol: f64) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < tol)
    }
}

#[derive(Debug, Clone)]
pub struct DGA {
    pub elements: Vec<DGAElement>,
    pub differentials: Vec<Vec<Vec<f64>>>,
    pub multiplication: Vec<Vec<Vec<f64>>>,
    pub min_degree: i32,
    pub max_degree: i32,
    dimensions: Vec<usize>,
}

impl DGA {
    pub fn new(
        differentials: Vec<Vec<Vec<f64>>>,
        multiplication: Vec<Vec<Vec<f64>>>,
        dimensions: Vec<usize>,
        min_degree: i32,
    ) -> Self {
        let max_degree = min_degree + (dimensions.len() as i32) - 1;

        let mut elements = Vec::new();
        let mut idx = 0;
        for (i, &dim) in dimensions.iter().enumerate() {
            let degree = min_degree + i as i32;
            for j in 0..dim {
                let mut coeffs = vec![0.0; dim];
                if j < dim {
                    coeffs[j] = 1.0;
                }
                elements.push(DGAElement::new(degree, coeffs));
                idx += 1;
            }
        }
        let _ = idx; // suppress unused warning

        Self {
            elements,
            differentials,
            multiplication,
            min_degree,
            max_degree,
            dimensions,
        }
    }

    pub fn dim_at_degree(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        if idx < self.dimensions.len() {
            self.dimensions[idx]
        } else {
            0
        }
    }

    fn basis_offset(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        self.dimensions.iter().take(idx).sum()
    }

    pub fn total_dim(&self) -> usize {
        self.dimensions.iter().sum()
    }
}

pub fn dga_differential(dga: &DGA, element: &DGAElement) -> DGAElement {
    let n = element.degree;
    let idx = (n - dga.min_degree) as usize;

    if idx >= dga.differentials.len() {
        return DGAElement::zero(n + 1, dga.dim_at_degree(n + 1));
    }

    let d = &dga.differentials[idx];
    let target_dim = dga.dim_at_degree(n + 1);

    if d.is_empty() {
        return DGAElement::zero(n + 1, target_dim);
    }

    let mut result = vec![0.0; target_dim];
    for (i, row) in d.iter().enumerate() {
        if i < result.len() {
            for (j, &coeff) in element.coefficients.iter().enumerate() {
                if j < row.len() {
                    result[i] += row[j] * coeff;
                }
            }
        }
    }

    DGAElement::new(n + 1, result)
}

pub fn dga_multiply(dga: &DGA, a: &DGAElement, b: &DGAElement) -> DGAElement {
    let result_degree = a.degree + b.degree;
    let result_dim = dga.dim_at_degree(result_degree);

    if result_dim == 0 {
        return DGAElement::zero(result_degree, 0);
    }

    let a_offset = dga.basis_offset(a.degree);
    let b_offset = dga.basis_offset(b.degree);
    let result_offset = dga.basis_offset(result_degree);

    let total_dim = dga.total_dim();
    let mut result = vec![0.0; result_dim];

    for (i, &a_coeff) in a.coefficients.iter().enumerate() {
        if a_coeff.abs() < 1e-15 {
            continue;
        }
        let a_idx = a_offset + i;
        if a_idx >= total_dim || a_idx >= dga.multiplication.len() {
            continue;
        }

        for (j, &b_coeff) in b.coefficients.iter().enumerate() {
            if b_coeff.abs() < 1e-15 {
                continue;
            }
            let b_idx = b_offset + j;
            if b_idx >= total_dim || b_idx >= dga.multiplication[a_idx].len() {
                continue;
            }

            let prod_coeffs = &dga.multiplication[a_idx][b_idx];

            for (k, &prod_c) in prod_coeffs.iter().enumerate() {
                if k >= result_offset && k < result_offset + result_dim {
                    result[k - result_offset] += a_coeff * b_coeff * prod_c;
                }
            }
        }
    }

    DGAElement::new(result_degree, result)
}

pub fn verify_d_squared_dga(dga: &DGA, tol: f64) -> bool {
    if dga.differentials.len() < 2 {
        return true;
    }

    for i in 0..dga.differentials.len() - 1 {
        let d_low = &dga.differentials[i];
        let d_high = &dga.differentials[i + 1];

        if d_low.is_empty() || d_high.is_empty() {
            continue;
        }

        let composition = matrix_multiply(d_high, d_low);

        for row in &composition {
            for &val in row {
                if val.abs() > tol {
                    return false;
                }
            }
        }
    }

    true
}

pub fn verify_leibniz(dga: &DGA, a: &DGAElement, b: &DGAElement, tol: f64) -> bool {
    let ab = dga_multiply(dga, a, b);
    let d_ab = dga_differential(dga, &ab);

    let da = dga_differential(dga, a);
    let da_b = dga_multiply(dga, &da, b);

    let db = dga_differential(dga, b);
    let a_db = dga_multiply(dga, a, &db);
    let sign = if a.degree % 2 == 0 { 1.0 } else { -1.0 };

    if d_ab.coefficients.len() != da_b.coefficients.len() {
        let d_ab_zero = d_ab.is_zero(tol);
        let sum_zero = da_b.is_zero(tol) && a_db.is_zero(tol);
        return d_ab_zero && sum_zero;
    }

    for i in 0..d_ab.coefficients.len() {
        let lhs = d_ab.coefficients[i];
        let rhs_da_b = if i < da_b.coefficients.len() {
            da_b.coefficients[i]
        } else {
            0.0
        };
        let rhs_a_db = if i < a_db.coefficients.len() {
            a_db.coefficients[i]
        } else {
            0.0
        };
        let rhs = rhs_da_b + sign * rhs_a_db;

        if (lhs - rhs).abs() > tol {
            return false;
        }
    }

    true
}

pub fn dga_cohomology_dims(dga: &DGA, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();

    for n in dga.min_degree..=dga.max_degree {
        let idx = (n - dga.min_degree) as usize;

        let ker = if idx >= dga.differentials.len() {
            dga.dim_at_degree(n)
        } else {
            let d = &dga.differentials[idx];
            if d.is_empty() {
                dga.dim_at_degree(n)
            } else {
                kernel_dim(d, tol)
            }
        };

        let im = if idx == 0 {
            0
        } else {
            let d = &dga.differentials[idx - 1];
            if d.is_empty() {
                0
            } else {
                image_dim(d, tol)
            }
        };

        let h_dim = ker.saturating_sub(im);
        result.push((n, h_dim));
    }

    result
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn identity(n: usize) -> Vec<Vec<f64>> {
        let mut m = vec![vec![0.0; n]; n];
        for i in 0..n {
            m[i][i] = 1.0;
        }
        m
    }

    fn zero_matrix(rows: usize, cols: usize) -> Vec<Vec<f64>> {
        vec![vec![0.0; cols]; rows]
    }

    #[test]
    fn test_d_squared_zero_valid() {
        let differentials = vec![vec![vec![1.0, -1.0]]];
        let dimensions = vec![1, 2];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
    }

    #[test]
    fn test_d_squared_nonzero_invalid() {
        let differentials = vec![identity(2), identity(2)];
        let dimensions = vec![2, 2, 2];
        let result = ChainComplex::new(differentials, dimensions, 0);
        assert!(result.is_err());
    }

    #[test]
    fn test_homology_2_sphere() {

        let differentials = vec![
            zero_matrix(1, 0), // d_1: C_1 -> C_0 (empty)
            zero_matrix(0, 1), // d_2: C_2 -> C_1 (empty)
        ];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h.len(), 3);
        assert_eq!(h[0], (0, 1), "H_0 of S^2");
        assert_eq!(h[1], (1, 0), "H_1 of S^2");
        assert_eq!(h[2], (2, 1), "H_2 of S^2");
    }

    #[test]
    fn test_homology_torus() {

        let differentials = vec![
            zero_matrix(1, 2), // d_1: C_1 -> C_0
            zero_matrix(2, 1), // d_2: C_2 -> C_1
        ];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0], (0, 1), "H_0 of T^2");
        assert_eq!(h[1], (1, 2), "H_1 of T^2");
        assert_eq!(h[2], (2, 1), "H_2 of T^2");
    }

    #[test]
    fn test_euler_characteristic_equality() {
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 1)];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi_chains = euler_characteristic(&complex);
        let h_dims = homology_dimensions(&complex, TOL);
        let chi_homology = euler_characteristic_from_homology(&h_dims);

        assert_eq!(chi_chains, chi_homology);
        assert_eq!(chi_chains, 0); // Torus has chi = 0
    }

    #[test]
    fn test_matrix_rank() {
        let m1 = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        assert_eq!(matrix_rank(&m1, TOL), 3);

        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(matrix_rank(&m2, TOL), 2);

        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![2.0, 4.0, 6.0],
            vec![3.0, 6.0, 9.0],
        ];
        assert_eq!(matrix_rank(&m3, TOL), 1);

        let m4 = zero_matrix(3, 3);
        assert_eq!(matrix_rank(&m4, TOL), 0);
    }

    #[test]
    fn test_kernel_dimension() {
        let m = vec![vec![1.0, 0.0, 1.0], vec![0.0, 1.0, 1.0]];
        assert_eq!(matrix_rank(&m, TOL), 2);
        assert_eq!(kernel_dim(&m, TOL), 1); // 3 - 2 = 1

        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(kernel_dim(&m2, TOL), 1);
    }

    #[test]
    fn test_exact_sequence() {
        let differentials = vec![
            vec![vec![1.0]], // d_1: R -> R (identity, but treated as C_1 -> C_0)
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0].1, 0, "H_0 should be 0");
        assert_eq!(h[1].1, 0, "H_1 should be 0");
        assert!(is_exact(&complex, TOL));
    }

    #[test]
    fn test_projective_dimension() {
        let res = Resolution::new(3, vec![1, 2, 1, 1], true);
        assert_eq!(projective_dimension(&res), 3);

        let res2 = Resolution::new(0, vec![1], true);
        assert_eq!(projective_dimension(&res2), 0);
    }

    #[test]
    fn test_dga_leibniz_trivial() {
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let multiplication = vec![vec![vec![1.0]]]; // e_0 * e_0 = e_0
        let dimensions = vec![1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let a = DGAElement::new(0, vec![1.0]);
        let b = DGAElement::new(0, vec![1.0]);

        assert!(verify_leibniz(&dga, &a, &b, TOL));
    }

    #[test]
    fn test_dga_d_squared() {
        let differentials = vec![
            vec![vec![1.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        assert!(verify_d_squared_dga(&dga, TOL));
    }

    #[test]
    fn test_ext_dimension() {
        let res = Resolution::new(2, vec![3, 2, 1], true);

        assert_eq!(ext_dimension(&res, 0), 3);
        assert_eq!(ext_dimension(&res, 1), 2);
        assert_eq!(ext_dimension(&res, 2), 1);
        assert_eq!(ext_dimension(&res, 3), 0); // Beyond length
    }

    #[test]
    fn test_chain_group_dim() {
        let differentials = vec![zero_matrix(2, 3)];
        let dimensions = vec![2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.chain_group_dim(-1), 2);
        assert_eq!(complex.chain_group_dim(0), 3);
        assert_eq!(complex.chain_group_dim(1), 0); // Out of range
    }

    #[test]
    fn test_degree_range() {
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 3)];
        let dimensions = vec![1, 2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.degree_range(), (-1, 1));
    }

    #[test]
    fn test_betti_numbers() {
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let dimensions = vec![1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let betti = betti_numbers(&complex, TOL);
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_is_acyclic() {
        let differentials = vec![
            vec![vec![1.0]], // d_1 surjective onto C_0
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let point_diff: Vec<Vec<Vec<f64>>> = vec![];
        let point_dims = vec![1];
        let point = ChainComplex::new(point_diff, point_dims, 0).unwrap();

        assert!(is_acyclic(&point, TOL)); // Only H_0 = 1
    }

    #[test]
    fn test_global_dimension() {
        let resolutions = vec![
            Resolution::new(2, vec![1, 1, 1], true),
            Resolution::new(4, vec![1, 2, 2, 1, 1], true),
            Resolution::new(1, vec![1, 1], true),
        ];

        assert_eq!(global_dimension(&resolutions), 4);
    }

    #[test]
    fn test_dga_cohomology() {
        let differentials = vec![
            vec![vec![0.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let h = dga_cohomology_dims(&dga, TOL);
        assert_eq!(h.len(), 3);
        assert_eq!(h[0], (0, 1));
        assert_eq!(h[1], (1, 1));
        assert_eq!(h[2], (2, 1));
    }

    #[test]
    fn test_tor_dimension() {
        let res = Resolution::new(3, vec![2, 3, 2, 1], false);

        assert_eq!(tor_dimension(&res, 0), 2);
        assert_eq!(tor_dimension(&res, 1), 3);
        assert_eq!(tor_dimension(&res, 2), 2);
        assert_eq!(tor_dimension(&res, 3), 1);
        assert_eq!(tor_dimension(&res, 4), 0);
    }

    #[test]
    fn test_dga_element_is_zero() {
        let e1 = DGAElement::new(0, vec![0.0, 0.0, 0.0]);
        let e2 = DGAElement::new(0, vec![1.0, 0.0, 0.0]);
        let e3 = DGAElement::new(0, vec![1e-15, 1e-15, 1e-15]);

        assert!(e1.is_zero(TOL));
        assert!(!e2.is_zero(TOL));
        assert!(e3.is_zero(1e-10)); // Within tolerance
    }

    #[test]
    fn test_empty_complex() {
        let complex = ChainComplex::new(vec![], vec![1], 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
        assert_eq!(complex.degree_range(), (0, 0));

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h, vec![(0, 1)]);
    }

    #[test]
    fn test_matrix_multiply() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = matrix_multiply(&a, &b);

        assert_eq!(c[0][0], 19.0); // 1*5 + 2*7
        assert_eq!(c[0][1], 22.0); // 1*6 + 2*8
        assert_eq!(c[1][0], 43.0); // 3*5 + 4*7
        assert_eq!(c[1][1], 50.0); // 3*6 + 4*8
    }

    #[test]
    fn test_sphere_euler_characteristic() {
        let differentials = vec![zero_matrix(1, 0), zero_matrix(0, 1)];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi = euler_characteristic(&complex);
        assert_eq!(chi, 2); // 1 - 0 + 1 = 2
    }

    #[test]
    fn test_resolution_new() {
        let res = Resolution::new(2, vec![1, 2, 1], true);
        assert_eq!(res.length, 2);
        assert_eq!(res.dimensions, vec![1, 2, 1]);
        assert!(res.is_projective);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__categorical_algebra.rs
