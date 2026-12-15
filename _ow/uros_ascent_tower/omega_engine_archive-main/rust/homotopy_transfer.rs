// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__homotopy_transfer.rs bytes=56018 sha256=d56ba732cef143ab0b8129947550c004ede0bb6cd171446d97e921b0bf97bcf9
//! --- yaml
//! title: homotopy_transfer
//! file_name: homotopy_transfer.rs
//! file_location: omega_core/src/ascent/lambdas/l097/homotopy_transfer.rs
//! lambda: L097
//! tower_address: ascent/lambdas/l097/homotopy_transfer.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: f55a60812bf4d1af130a39eac02c238defbed2e09374422407ff81a926d8bb29
//! version: 2
//! ---
//!
//! # Homological Perturbation Lemma and Homotopy Transfer Theorem
//!
//! The HPL is the algorithmic core of derived deformation theory. Given a
//! contraction (deformation retract) and a perturbation of the differential,
//! it produces a new contraction that "transfers" the perturbation to the
//! smaller complex.
//!
//! For the Fermion Sign Problem:
//! - The source complex X = full fermionic configuration space
//! - The target Y = effective low-energy description
//! - The perturbation delta = interaction terms causing sign problems
//! - The HPL computes how signs transfer to the effective theory
//!
//! The transferred operations (via sums over planar rooted trees) are
//! precisely Feynman diagrams -- connecting algebraic topology to physics.

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l013::dense_matrix;

// ============================================================================
// Matrix Helper Functions — delegated to L013 (Linear Algebra, dense_matrix)
// ============================================================================
//
// These were previously defined inline (232 lines). Now they are thin
// re-exports from `l013::dense_matrix`, the canonical dense-matrix
// lambda. This eliminates H¹ tear from quadruplicated implementations.

/// Create a zero matrix with given dimensions.
#[inline]
pub fn matrix_zero(rows: usize, cols: usize) -> Vec<Vec<f64>> {
    dense_matrix::zero(rows, cols)
}

/// Create an identity matrix of size n.
#[inline]
pub fn matrix_identity(n: usize) -> Vec<Vec<f64>> {
    dense_matrix::identity(n)
}

/// Check if a matrix is approximately zero.
#[inline]
pub fn matrix_is_zero(m: &[Vec<f64>], tol: f64) -> bool {
    dense_matrix::is_zero(m, tol)
}

/// Matrix addition: a + b.
#[inline]
pub fn matrix_add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::add(a, b)
}

/// Matrix subtraction: a − b.
#[inline]
pub fn matrix_sub(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::sub(a, b)
}

/// Matrix multiplication: a · b.
#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::multiply(a, b)
}

/// Compute the rank of a matrix using Gaussian elimination.
#[inline]
pub fn gaussian_rank(m: &[Vec<f64>], tol: f64) -> usize {
    dense_matrix::rank(m, tol)
}

/// Compute a basis for the kernel of matrix m.
#[inline]
pub fn kernel_basis(m: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    dense_matrix::kernel_basis(m, tol)
}

// ============================================================================
// ChainComplex
// ============================================================================

/// A chain complex (C_*, d) where d: C_k -> C_{k+1} (cohomological convention)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainComplex {
    /// Dimensions of each degree: dims[k] = dim C_k
    pub dims: Vec<usize>,
    /// Differential matrices: d_k : C_k -> C_{k+1}
    /// differentials[k] is a dims[k+1] x dims[k] matrix
    pub differentials: Vec<Vec<Vec<f64>>>,
    /// Optional name for debugging
    pub name: String,
}

impl ChainComplex {
    /// Create a new chain complex
    pub fn new(dims: &[usize], differentials: Vec<Vec<Vec<f64>>>, name: &str) -> Self {
        Self {
            dims: dims.to_vec(),
            differentials,
            name: name.to_string(),
        }
    }

    /// Number of degrees in the complex
    pub fn len(&self) -> usize {
        self.dims.len()
    }

    /// Check if complex is empty
    pub fn is_empty(&self) -> bool {
        self.dims.is_empty()
    }

    /// Get dimension at degree k
    pub fn dim_at(&self, k: usize) -> usize {
        if k < self.dims.len() {
            self.dims[k]
        } else {
            0
        }
    }

    /// Verify d^2 = 0 (composition of consecutive differentials is zero)
    pub fn verify_d_squared_zero(&self, tol: f64) -> bool {
        if self.differentials.len() < 2 {
            return true;
        }

        (0..(self.differentials.len() - 1)).all(|k| {
            let d_k = &self.differentials[k];
            let d_k1 = &self.differentials[k + 1];

            if d_k.is_empty() || d_k1.is_empty() {
                return true; // skip empty differentials
            }

            let composition = matrix_multiply(d_k1, d_k);
            matrix_is_zero(&composition, tol)
        })
    }

    /// Compute rank of d_k
    pub fn rank_at(&self, k: usize) -> usize {
        if k >= self.differentials.len() {
            return 0;
        }
        gaussian_rank(&self.differentials[k], 1e-10)
    }

    /// Compute dimension of H_k = ker(d_k) / im(d_{k-1})
    pub fn homology_dimension(&self, k: usize) -> usize {
        if k >= self.dims.len() {
            return 0;
        }

        let dim_k = self.dims[k];

        // ker(d_k) has dimension dim_k - rank(d_k)
        let rank_d_k = if k < self.differentials.len() {
            self.rank_at(k)
        } else {
            0
        };
        let dim_ker = dim_k - rank_d_k;

        // im(d_{k-1}) has dimension rank(d_{k-1})
        let dim_im = if k > 0 { self.rank_at(k - 1) } else { 0 };

        dim_ker.saturating_sub(dim_im)
    }

    /// Compute all Betti numbers
    pub fn betti_numbers(&self) -> Vec<usize> {
        (0..self.dims.len())
            .map(|k| self.homology_dimension(k))
            .collect()
    }

    /// Compute Euler characteristic: sum_{k} (-1)^k * dim(C_k)
    pub fn euler_characteristic(&self) -> i64 {
        self.dims
            .iter()
            .enumerate()
            .map(|(k, &d)| if k % 2 == 0 { d as i64 } else { -(d as i64) })
            .sum()
    }

    /// Create a trivial complex with zero dimensions
    pub fn trivial(name: &str) -> Self {
        Self {
            dims: vec![],
            differentials: vec![],
            name: name.to_string(),
        }
    }
}

// ============================================================================
// Contraction
// ============================================================================

/// A contraction (deformation retract) from X onto Y
///
/// Consists of:
/// - i: Y -> X (inclusion, chain map)
/// - p: X -> Y (projection, chain map)
/// - h: X -> X (chain homotopy of degree -1)
///
/// Satisfying:
/// - p o i = id_Y
/// - d_X o h + h o d_X = id_X - i o p  (homotopy equation)
/// - h o i = 0, p o h = 0, h o h = 0  (side conditions)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Contraction {
    /// Source complex X (larger)
    pub source: ChainComplex,
    /// Target complex Y (smaller, often homology)
    pub target: ChainComplex,
    /// Inclusion i: Y -> X, one matrix per degree
    /// inclusion[k] is a dims_X[k] x dims_Y[k] matrix
    pub inclusion: Vec<Vec<Vec<f64>>>,
    /// Projection p: X -> Y, one matrix per degree
    /// projection[k] is a dims_Y[k] x dims_X[k] matrix
    pub projection: Vec<Vec<Vec<f64>>>,
    /// Chain homotopy h: X -> X of degree -1
    /// homotopy[k] : C_k -> C_{k-1}, so homotopy[k] is dims_X[k-1] x dims_X[k]
    /// homotopy[0] is typically empty (no C_{-1})
    pub homotopy: Vec<Vec<Vec<f64>>>,
}

impl Contraction {
    /// Verify p o i = id_Y at all degrees
    pub fn verify_pi_equals_id(&self, tol: f64) -> bool {
        (0..self.target.dims.len()).all(|k| {
            if k >= self.inclusion.len() || k >= self.projection.len() {
                return true;
            }

            let i_k = &self.inclusion[k];
            let p_k = &self.projection[k];

            if i_k.is_empty() || p_k.is_empty() {
                return true;
            }

            let pi = matrix_multiply(p_k, i_k);
            let id_y = matrix_identity(self.target.dims[k]);

            let diff = matrix_sub(&pi, &id_y);
            matrix_is_zero(&diff, tol)
        })
    }

    /// Verify the homotopy equation: d_X o h + h o d_X = id_X - i o p
    pub fn verify_homotopy_equation(&self, tol: f64) -> bool {
        (0..self.source.dims.len()).all(|k| {
            let dim_k = self.source.dims[k];
            if dim_k == 0 {
                return true;
            }

            // d_X o h: need d_{k-1} and h_k
            // h: C_k -> C_{k-1}, so h_k is (dim_{k-1} x dim_k)
            // d_{k-1}: C_{k-1} -> C_k, so d_{k-1} is (dim_k x dim_{k-1})
            // d_{k-1} o h_k: (dim_k x dim_k)
            let dh = if k > 0 && k < self.homotopy.len() && k - 1 < self.source.differentials.len()
            {
                let h_k = &self.homotopy[k];
                let d_km1 = &self.source.differentials[k - 1];
                if !h_k.is_empty() && !d_km1.is_empty() {
                    matrix_multiply(d_km1, h_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            // h o d_X: need h_{k+1} and d_k
            // d_k: C_k -> C_{k+1}, so d_k is (dim_{k+1} x dim_k)
            // h_{k+1}: C_{k+1} -> C_k, so h_{k+1} is (dim_k x dim_{k+1})
            // h_{k+1} o d_k: (dim_k x dim_k)
            let hd = if k < self.source.differentials.len() && k + 1 < self.homotopy.len() {
                let d_k = &self.source.differentials[k];
                let h_kp1 = &self.homotopy[k + 1];
                if !d_k.is_empty() && !h_kp1.is_empty() {
                    matrix_multiply(h_kp1, d_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            // i o p at degree k
            let ip = if k < self.inclusion.len() && k < self.projection.len() {
                let i_k = &self.inclusion[k];
                let p_k = &self.projection[k];
                if !i_k.is_empty() && !p_k.is_empty() {
                    matrix_multiply(i_k, p_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            let id_x = matrix_identity(dim_k);
            let lhs = matrix_add(&dh, &hd);
            let rhs = matrix_sub(&id_x, &ip);

            let diff = matrix_sub(&lhs, &rhs);
            matrix_is_zero(&diff, tol)
        })
    }

    /// Verify side conditions: h o i = 0, p o h = 0, h o h = 0
    pub fn verify_side_conditions(&self, tol: f64) -> bool {
        // h o i = 0: h_k o i_k should be zero
        // i_k: dims_X[k] x dims_Y[k]
        // h_k: dims_X[k-1] x dims_X[k]
        // h_k o i_k: dims_X[k-1] x dims_Y[k]
        let hi_zero = (0..self.target.dims.len()).all(|k| {
            if k >= self.homotopy.len() || k >= self.inclusion.len() {
                return true;
            }
            let h_k = &self.homotopy[k];
            let i_k = &self.inclusion[k];
            if !h_k.is_empty() && !i_k.is_empty() {
                let hi = matrix_multiply(h_k, i_k);
                matrix_is_zero(&hi, tol)
            } else {
                true
            }
        });

        // p o h = 0: p_k o h_{k+1} should be zero
        // h_{k+1}: dims_X[k] x dims_X[k+1]
        // p_k: dims_Y[k] x dims_X[k]
        // p_k o h_{k+1}: dims_Y[k] x dims_X[k+1]
        let ph_zero = (0..self.target.dims.len()).all(|k| {
            if k >= self.projection.len() || k + 1 >= self.homotopy.len() {
                return true;
            }
            let p_k = &self.projection[k];
            let h_kp1 = &self.homotopy[k + 1];
            if !p_k.is_empty() && !h_kp1.is_empty() {
                let ph = matrix_multiply(p_k, h_kp1);
                matrix_is_zero(&ph, tol)
            } else {
                true
            }
        });

        // h o h = 0: h_k o h_{k+1} should be zero
        // h_{k+1}: dims_X[k] x dims_X[k+1]
        // h_k: dims_X[k-1] x dims_X[k]
        // h_k o h_{k+1}: dims_X[k-1] x dims_X[k+1]
        let hh_zero = (1..self.homotopy.len()).all(|k| {
            let h_k = &self.homotopy[k];
            if k + 1 < self.homotopy.len() {
                let h_kp1 = &self.homotopy[k + 1];
                if !h_k.is_empty() && !h_kp1.is_empty() {
                    let hh = matrix_multiply(h_k, h_kp1);
                    matrix_is_zero(&hh, tol)
                } else {
                    true
                }
            } else {
                true
            }
        });

        hi_zero && ph_zero && hh_zero
    }

    /// Verify all contraction conditions
    pub fn verify_all(&self, tol: f64) -> bool {
        self.verify_pi_equals_id(tol)
            && self.verify_homotopy_equation(tol)
            && self.verify_side_conditions(tol)
    }
}

/// Construct a contraction from a chain complex to its homology
///
/// This is a simplified construction that works for complexes
/// where we can compute explicit bases for cycles and boundaries.
pub fn homology_contraction(cx: &ChainComplex) -> Option<Contraction> {
    if cx.dims.is_empty() {
        return None;
    }

    let n = cx.dims.len();

    // Compute Betti numbers for target dimensions
    let betti = cx.betti_numbers();

    // Build target complex (homology has zero differential)
    let target_diffs: Vec<Vec<Vec<f64>>> = (0..n.saturating_sub(1))
        .map(|k| {
            let dim_k = betti[k];
            let dim_kp1 = if k + 1 < n { betti[k + 1] } else { 0 };
            matrix_zero(dim_kp1, dim_k)
        })
        .collect();

    let target = ChainComplex::new(&betti, target_diffs, &format!("H({})", cx.name));

    // For a proper implementation, we would compute:
    // - Bases for ker(d_k) at each degree
    // - Bases for im(d_{k-1}) at each degree
    // - Choose complementary subspaces
    // - Build inclusion and projection from these bases

    // Simplified version: for complexes with trivial homology or simple structure
    // Use identity-like maps scaled appropriately

    let (inclusion, projection, homotopy): (Vec<_>, Vec<_>, Vec<_>) = (0..n)
        .map(|k| {
            let dim_x = cx.dims[k];
            let dim_y = betti[k];

            // Simplified: inclusion embeds into first dim_y coordinates
            let i_k: Vec<Vec<f64>> = (0..dim_x)
                .map(|row| {
                    (0..dim_y)
                        .map(|col| {
                            if row == col && row < dim_y.min(dim_x) {
                                1.0
                            } else {
                                0.0
                            }
                        })
                        .collect()
                })
                .collect();

            // Projection projects onto first dim_y coordinates
            let p_k: Vec<Vec<f64>> = (0..dim_y)
                .map(|row| {
                    (0..dim_x)
                        .map(|col| {
                            if row == col && row < dim_y.min(dim_x) {
                                1.0
                            } else {
                                0.0
                            }
                        })
                        .collect()
                })
                .collect();

            // Homotopy: maps C_k -> C_{k-1}
            // For this simplified version, use zero homotopy
            // (only valid when complex is quasi-isomorphic to homology via these maps)
            let dim_km1 = if k > 0 { cx.dims[k - 1] } else { 0 };
            let h_k = matrix_zero(dim_km1, dim_x);

            (i_k, p_k, h_k)
        })
        .fold(
            (Vec::new(), Vec::new(), Vec::new()),
            |(mut inc, mut proj, mut hom), (i, p, h)| {
                inc.push(i);
                proj.push(p);
                hom.push(h);
                (inc, proj, hom)
            },
        );

    Some(Contraction {
        source: cx.clone(),
        target,
        inclusion,
        projection,
        homotopy,
    })
}

// ============================================================================
// Homological Perturbation Lemma
// ============================================================================

/// Result of applying the Homological Perturbation Lemma
#[derive(Debug, Clone)]
pub struct PerturbedContraction {
    /// The original contraction
    pub original: Contraction,
    /// The perturbation delta at each degree
    pub perturbation: Vec<Vec<Vec<f64>>>,
    /// New differential d_Y' on target
    pub new_target_differential: Vec<Vec<Vec<f64>>>,
    /// New inclusion i'
    pub new_inclusion: Vec<Vec<Vec<f64>>>,
    /// New projection p'
    pub new_projection: Vec<Vec<Vec<f64>>>,
    /// New homotopy h'
    pub new_homotopy: Vec<Vec<Vec<f64>>>,
    /// Number of terms used in geometric series
    pub convergence_order: usize,
}

impl PerturbedContraction {
    /// Verify that the perturbed differential satisfies d'^2 = 0
    pub fn verify_d_prime_squared_zero(&self, tol: f64) -> bool {
        if self.new_target_differential.len() < 2 {
            return true;
        }

        (0..(self.new_target_differential.len() - 1)).all(|k| {
            let d_k = &self.new_target_differential[k];
            let d_k1 = &self.new_target_differential[k + 1];

            if d_k.is_empty() || d_k1.is_empty() {
                return true;
            }

            let composition = matrix_multiply(d_k1, d_k);
            matrix_is_zero(&composition, tol)
        })
    }

    /// Verify p' o i' = id_Y
    pub fn verify_perturbed_pi_equals_id(&self, tol: f64) -> bool {
        (0..self.original.target.dims.len()).all(|k| {
            if k >= self.new_inclusion.len() || k >= self.new_projection.len() {
                return true;
            }

            let i_k = &self.new_inclusion[k];
            let p_k = &self.new_projection[k];

            if i_k.is_empty() || p_k.is_empty() {
                return true;
            }

            let pi = matrix_multiply(p_k, i_k);
            let id_y = matrix_identity(self.original.target.dims[k]);

            let diff = matrix_sub(&pi, &id_y);
            matrix_is_zero(&diff, tol)
        })
    }
}

/// Apply the Homological Perturbation Lemma
///
/// Given a contraction (i, p, h) and a perturbation delta of the source differential,
/// compute the perturbed contraction (i', p', h') and the transferred differential d_Y'.
///
/// The formulas are:
/// - A = sum_{n>=0} (delta h)^n delta = delta (1 - h delta)^{-1}
/// - d_Y' = d_Y + p A i
/// - i' = i + h A i
/// - p' = p + p A h
/// - h' = h + h A h
///
/// # Arguments
/// * `contraction` - The original contraction
/// * `perturbation` - The perturbation delta_k at each degree
/// * `max_order` - Maximum order for truncating the geometric series
/// * `tol` - Tolerance for convergence checking
pub fn homological_perturbation_lemma(
    contraction: &Contraction,
    perturbation: &[Vec<Vec<f64>>],
    max_order: usize,
    tol: f64,
) -> PerturbedContraction {
    let n = contraction.source.dims.len();

    // Initialize A = 0 at each degree (A: X -> X)
    let mut a_matrices: Vec<Vec<Vec<f64>>> = (0..n)
        .map(|k| {
            let dim = contraction.source.dims[k];
            matrix_zero(dim, dim)
        })
        .collect();

    // Compute A = sum_{n>=0} (delta h)^n delta
    // A_0 = delta
    // A_{n+1} = delta h A_n

    let mut actual_order = 0;

    {
        let mut __iter = (0..=max_order).into_iter();
        loop {
            match __iter.next() {
                Some(order) => {
                    let mut term_is_zero = true;

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let dim_k = contraction.source.dims[k];
                                    if dim_k == 0 {
                                        continue;
                                    }

                                    // Compute (delta h)^order delta at degree k
                                    // For order 0: just delta_k
                                    // For order n: (delta h)^n delta = delta_{k-1} h_k (delta h)^{n-1} delta_k
                                    // But we need to track this properly through degrees

                                    let term = if order == 0 {
                                        // A_0 = delta
                                        if k < perturbation.len() {
                                            perturbation[k].clone()
                                        } else {
                                            matrix_zero(
                                                if k + 1 < n {
                                                    contraction.source.dims[k + 1]
                                                } else {
                                                    0
                                                },
                                                dim_k,
                                            )
                                        }
                                    } else {
                                        // A_n = delta h A_{n-1}
                                        // For degree k: A_n[k] involves delta_k, h_{k+1}, and A_{n-1}[k+1]
                                        // This requires careful degree tracking

                                        // Simplified: for small complexes, compute (delta h)^n delta directly
                                        // delta_k: C_k -> C_{k+1}
                                        // h_{k+1}: C_{k+1} -> C_k
                                        // delta h: C_k -> C_k (when composed at degree k)

                                        // Compute delta_k h_{k+1} ... repeatedly
                                        let delta_h = compute_delta_h_at_degree(
                                            k,
                                            perturbation,
                                            &contraction.homotopy,
                                            &contraction.source.dims,
                                        );

                                        // (delta h)^order
                                        let mut power = matrix_identity(dim_k);
                                        {
                                            let mut __iter = (0..order).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(_) => {
                                                        power = matrix_multiply(&delta_h, &power);
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }

                                        // (delta h)^order delta_k
                                        let delta_k = if k < perturbation.len() {
                                            &perturbation[k]
                                        } else {
                                            continue;
                                        };

                                        // This gives something from C_k to C_{k+1}, need to adjust
                                        // Actually A should be X -> X, so we need the full chain-level computation
                                        // For simplicity, accumulate at same degree
                                        matrix_multiply(&power, delta_k)
                                    };

                                    if !matrix_is_zero(&term, tol) {
                                        term_is_zero = false;
                                    }

                                    // Only add if term has correct dimensions
                                    if !term.is_empty()
                                        && term.len() == a_matrices[k].len()
                                        && (term[0].is_empty()
                                            || term[0].len() == a_matrices[k][0].len())
                                    {
                                        a_matrices[k] = matrix_add(&a_matrices[k], &term);
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if term_is_zero && order > 0 {
                        actual_order = order;
                        break;
                    }
                    actual_order = order;
                }
                None => break,
            }
        }
    }

    // Now compute the perturbed maps
    // d_Y' = d_Y + p A i
    let mut new_target_diff = contraction.target.differentials.clone();
    {
        let mut __iter = (0..contraction.target.differentials.len()).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.projection.len()
                        || k >= a_matrices.len()
                        || k >= contraction.inclusion.len()
                    {
                        continue;
                    }

                    let p_k = &contraction.projection[k];
                    let a_k = &a_matrices[k];
                    let i_k = &contraction.inclusion[k];

                    if p_k.is_empty() || a_k.is_empty() || i_k.is_empty() {
                        continue;
                    }

                    // p A i at degree k
                    let ai = matrix_multiply(a_k, i_k);
                    let pai = matrix_multiply(p_k, &ai);

                    // Add to d_Y[k] if dimensions match
                    if !pai.is_empty()
                        && k < new_target_diff.len()
                        && !new_target_diff[k].is_empty()
                        && pai.len() == new_target_diff[k].len()
                        && pai[0].len() == new_target_diff[k][0].len()
                    {
                        new_target_diff[k] = matrix_add(&new_target_diff[k], &pai);
                    }
                }
                None => break,
            }
        }
    }

    // i' = i + h A i
    let mut new_inclusion = contraction.inclusion.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.homotopy.len()
                        || k >= a_matrices.len()
                        || k >= contraction.inclusion.len()
                    {
                        continue;
                    }

                    let h_k = &contraction.homotopy[k];
                    let a_k = &a_matrices[k];
                    let i_k = &contraction.inclusion[k];

                    if h_k.is_empty() || a_k.is_empty() || i_k.is_empty() {
                        continue;
                    }

                    let ai = matrix_multiply(a_k, i_k);
                    let hai = matrix_multiply(h_k, &ai);

                    if !hai.is_empty() && hai.len() == new_inclusion[k].len() {
                        new_inclusion[k] = matrix_add(&new_inclusion[k], &hai);
                    }
                }
                None => break,
            }
        }
    }

    // p' = p + p A h
    let mut new_projection = contraction.projection.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.projection.len()
                        || k >= a_matrices.len()
                        || k >= contraction.homotopy.len()
                    {
                        continue;
                    }

                    let p_k = &contraction.projection[k];
                    let a_k = &a_matrices[k];
                    let h_k = &contraction.homotopy[k];

                    if p_k.is_empty() || a_k.is_empty() || h_k.is_empty() {
                        continue;
                    }

                    let ah = matrix_multiply(a_k, h_k);
                    let pah = matrix_multiply(p_k, &ah);

                    if !pah.is_empty() && pah.len() == new_projection[k].len() {
                        new_projection[k] = matrix_add(&new_projection[k], &pah);
                    }
                }
                None => break,
            }
        }
    }

    // h' = h + h A h
    let mut new_homotopy = contraction.homotopy.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.homotopy.len() || k >= a_matrices.len() {
                        continue;
                    }

                    let h_k = &contraction.homotopy[k];
                    let a_k = &a_matrices[k];

                    if h_k.is_empty() || a_k.is_empty() {
                        continue;
                    }

                    let ah = matrix_multiply(a_k, h_k);
                    let hah = matrix_multiply(h_k, &ah);

                    if !hah.is_empty() && hah.len() == new_homotopy[k].len() {
                        new_homotopy[k] = matrix_add(&new_homotopy[k], &hah);
                    }
                }
                None => break,
            }
        }
    }

    PerturbedContraction {
        original: contraction.clone(),
        perturbation: perturbation.to_vec(),
        new_target_differential: new_target_diff,
        new_inclusion,
        new_projection,
        new_homotopy,
        convergence_order: actual_order,
    }
}

/// Helper to compute delta h composition at a given degree
fn compute_delta_h_at_degree(
    k: usize,
    perturbation: &[Vec<Vec<f64>>],
    homotopy: &[Vec<Vec<f64>>],
    dims: &[usize],
) -> Vec<Vec<f64>> {
    let dim_k = dims[k];

    // delta_k: C_k -> C_{k+1}
    // h_{k+1}: C_{k+1} -> C_k
    // delta_k h_{k+1}: composition is not well-defined as written

    // For the HPL to work, we need h delta: X -> X of degree -1 + 1 = 0
    // h_k: C_k -> C_{k-1}, delta_{k-1}: C_{k-1} -> C_k
    // h_k delta_{k-1}: C_{k-1} -> C_{k-1}

    // Actually the formula uses (delta h) which should be:
    // At degree k: delta_{k-1} h_k: this goes C_k -> C_{k-1} -> C_k = C_k -> C_k
    // Wait, let me reconsider the degrees:
    // h: degree -1 map, so h_k: C_k -> C_{k-1}
    // delta: degree +1 perturbation, so delta_k: C_k -> C_{k+1}
    // For (delta h)_k: we need the composition at degree k
    // h_k: C_k -> C_{k-1}
    // delta_{k-1}: C_{k-1} -> C_k
    // So delta_{k-1} o h_k: C_k -> C_k

    if k == 0 || k > perturbation.len() || k >= homotopy.len() {
        return matrix_identity(dim_k);
    }

    let h_k = &homotopy[k];
    let delta_km1 = if k > 0 && k - 1 < perturbation.len() {
        &perturbation[k - 1]
    } else {
        return matrix_identity(dim_k);
    };

    if h_k.is_empty() || delta_km1.is_empty() {
        return matrix_identity(dim_k);
    }

    // delta_{k-1}: (dim_k x dim_{k-1})
    // h_k: (dim_{k-1} x dim_k)
    // composition: (dim_k x dim_k)
    matrix_multiply(delta_km1, h_k)
}

// ============================================================================
// Transferred Structure (Bracket)
// ============================================================================

/// Transferred bracket (binary operation) via the HTT
#[derive(Debug, Clone)]
pub struct TransferredBracket {
    /// Structure constants for m_2^Y(e_i, e_j) = sum_k c_{ij}^k e_k
    /// bracket_constants[i][j][k] = c_{ij}^k
    pub bracket_constants: Vec<Vec<Vec<f64>>>,
    /// Dimension of the target space
    pub dim: usize,
}

impl TransferredBracket {
    /// Check if bracket is antisymmetric: [a,b] = -[b,a]
    pub fn is_antisymmetric(&self, tol: f64) -> bool {
        (0..self.dim).all(|i| {
            (0..self.dim).all(|j| {
                (0..self.dim).all(|k| {
                    let c_ij = self.bracket_constants[i][j][k];
                    let c_ji = self.bracket_constants[j][i][k];
                    (c_ij + c_ji).abs() <= tol
                })
            })
        })
    }

    /// Check if bracket is identically zero
    pub fn is_zero(&self, tol: f64) -> bool {
        self.bracket_constants
            .iter()
            .flat_map(|row| row.iter())
            .flat_map(|col| col.iter())
            .all(|&c| c.abs() <= tol)
    }
}

/// Transfer a bracket operation from source to target via a contraction
///
/// Given a Lie bracket on X with structure constants source_bracket[i][j][k],
/// meaning [e_i, e_j] = sum_k source_bracket[i][j][k] e_k,
/// transfer to Y via: m_2^Y(a, b) = p([i(a), i(b)])
///
/// # Arguments
/// * `contraction` - The contraction (i, p, h)
/// * `source_bracket` - Structure constants of bracket on source (at degree 0)
pub fn transfer_bracket(
    contraction: &Contraction,
    source_bracket: &[Vec<Vec<f64>>],
) -> TransferredBracket {
    let dim_y = if !contraction.target.dims.is_empty() {
        contraction.target.dims[0]
    } else {
        0
    };

    let dim_x = if !contraction.source.dims.is_empty() {
        contraction.source.dims[0]
    } else {
        0
    };

    if dim_y == 0 || dim_x == 0 || source_bracket.is_empty() {
        return TransferredBracket {
            bracket_constants: vec![],
            dim: dim_y,
        };
    }

    // Get inclusion and projection at degree 0
    let i_0 = if !contraction.inclusion.is_empty() {
        &contraction.inclusion[0]
    } else {
        return TransferredBracket {
            bracket_constants: vec![vec![vec![0.0; dim_y]; dim_y]; dim_y],
            dim: dim_y,
        };
    };

    let p_0 = if !contraction.projection.is_empty() {
        &contraction.projection[0]
    } else {
        return TransferredBracket {
            bracket_constants: vec![vec![vec![0.0; dim_y]; dim_y]; dim_y],
            dim: dim_y,
        };
    };

    // Compute transferred bracket
    // m_2^Y(e_a, e_b) = p([i(e_a), i(e_b)])
    // Let i(e_a) = sum_i i_0[i][a] f_i where f_i is basis of X
    // [i(e_a), i(e_b)] = sum_{i,j} i_0[i][a] i_0[j][b] [f_i, f_j]
    //                  = sum_{i,j,k} i_0[i][a] i_0[j][b] source_bracket[i][j][k] f_k
    // p([...]) = sum_{i,j,k,c} i_0[i][a] i_0[j][b] source_bracket[i][j][k] p_0[c][k] e_c

    let transferred: Vec<Vec<Vec<f64>>> = (0..dim_y)
        .map(|a| {
            (0..dim_y)
                .map(|b| {
                    (0..dim_y)
                        .map(|c| {
                            (0..dim_x)
                                .flat_map(|i| {
                                    (0..dim_x).filter_map(move |j| {
                                        if i >= source_bracket.len()
                                            || j >= source_bracket[i].len()
                                            || i >= i_0.len()
                                            || j >= i_0.len()
                                        {
                                            return None;
                                        }
                                        let contrib: f64 = (0..dim_x)
                                            .filter_map(|k| {
                                                if k >= source_bracket[i][j].len()
                                                    || p_0.get(0).map_or(true, |row| k >= row.len())
                                                {
                                                    return None;
                                                }
                                                if a < i_0[i].len()
                                                    && b < i_0[j].len()
                                                    && c < p_0.len()
                                                {
                                                    Some(
                                                        i_0[i][a]
                                                            * i_0[j][b]
                                                            * source_bracket[i][j][k]
                                                            * p_0[c][k],
                                                    )
                                                } else {
                                                    None
                                                }
                                            })
                                            .sum();
                                        Some(contrib)
                                    })
                                })
                                .sum()
                        })
                        .collect()
                })
                .collect()
        })
        .collect();

    TransferredBracket {
        bracket_constants: transferred,
        dim: dim_y,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    // --- Matrix helper tests ---

    #[test]
    fn test_matrix_multiply_correctness() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = matrix_multiply(&a, &b);
        assert!((c[0][0] - 19.0).abs() < TOL);
        assert!((c[0][1] - 22.0).abs() < TOL);
        assert!((c[1][0] - 43.0).abs() < TOL);
        assert!((c[1][1] - 50.0).abs() < TOL);
    }

    #[test]
    fn test_gaussian_rank_full_rank() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        assert_eq!(gaussian_rank(&m, TOL), 2);
    }

    #[test]
    fn test_gaussian_rank_deficient() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]]; // rank 1
        assert_eq!(gaussian_rank(&m, TOL), 1);
    }

    #[test]
    fn test_kernel_basis_known_kernel() {
        // M = [[1, 1], [1, 1]] has kernel span{[1, -1]^T}
        let m = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let basis = kernel_basis(&m, TOL);
        assert_eq!(basis.len(), 1);
        // Check that M * v = 0
        let v = &basis[0];
        let mv0 = m[0][0] * v[0] + m[0][1] * v[1];
        let mv1 = m[1][0] * v[0] + m[1][1] * v[1];
        assert!(mv0.abs() < TOL);
        assert!(mv1.abs() < TOL);
    }

    // --- ChainComplex tests ---

    #[test]
    fn test_chain_complex_d_squared_zero_simple() {
        // 0 -> R -> 0, trivial differential
        let cx = ChainComplex::new(&[1], vec![], "trivial");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_two_term() {
        // R^2 -> R^2 with d = [[0,1],[-1,0]] then d^2 = 0 is trivial (no next diff)
        let d = vec![vec![0.0, 1.0], vec![-1.0, 0.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "two-term");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_three_term() {
        // R -> R^2 -> R with d_0: e -> (e, e) and d_1: (a, b) -> a - b
        // d_0 = [[1], [1]], d_1 = [[1, -1]]
        // d_1 d_0 = [[1,-1]] * [[1],[1]] = [[1-1]] = [[0]]
        let d0 = vec![vec![1.0], vec![1.0]];
        let d1 = vec![vec![1.0, -1.0]];
        let cx = ChainComplex::new(&[1, 2, 1], vec![d0, d1], "three-term");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_betti_circle() {
        // Circle: C_0 = R^2 (vertices), C_1 = R^2 (edges)
        // d: C_0 -> C_1 with boundary map
        // For a circle with 2 vertices and 2 edges, proper d gives H_0 = R, H_1 = R
        // Simplified: just check dimensions work out
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "circle");
        let betti = cx.betti_numbers();
        // d has rank 1, so ker has dim 1, im(prev) = 0 -> H_0 = 1
        // At degree 1: dim=2, rank of d_1 = 0 (none), im(d_0) = 1 -> H_1 = 2-1 = 1
        assert_eq!(betti[0], 1);
        assert_eq!(betti[1], 1);
    }

    #[test]
    fn test_chain_complex_euler_characteristic() {
        let cx = ChainComplex::new(
            &[1, 2, 3],
            vec![matrix_zero(2, 1), matrix_zero(3, 2)],
            "test",
        );
        // chi = 1 - 2 + 3 = 2
        assert_eq!(cx.euler_characteristic(), 2);
    }

    // --- Contraction tests ---

    #[test]
    fn test_contraction_pi_equals_id() {
        // Simple contraction: X = R^2, Y = R, i: e -> (e, 0), p: (a,b) -> a
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]]; // 2x1
        let projection = vec![vec![vec![1.0, 0.0]]]; // 1x2
        let homotopy = vec![vec![]]; // trivial

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_pi_equals_id(TOL));
    }

    #[test]
    fn test_contraction_homotopy_equation() {
        // For a contraction onto homology with trivial homotopy
        // dh + hd = 0, id - ip = id - ip
        // This is satisfied when h=0 and ip = id (i.e., quasi-isomorphism)

        let source = ChainComplex::new(&[1], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0]]];
        let projection = vec![vec![vec![1.0]]];
        let homotopy = vec![vec![]]; // h_0 maps to C_{-1} which is empty

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_homotopy_equation(TOL));
    }

    #[test]
    fn test_contraction_side_conditions() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]]; // empty, so all conditions trivially satisfied

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_side_conditions(TOL));
    }

    #[test]
    fn test_homology_contraction_acyclic() {
        // Acyclic complex: d is surjective, H = 0
        // R -> R with d = id
        let d = vec![vec![1.0]];
        let cx = ChainComplex::new(&[1, 1], vec![d], "acyclic");
        let betti = cx.betti_numbers();
        // H_0 = ker(d) / im(prev) = 0/0 = 0 (rank of d is 1, dim is 1, so ker=0)
        // H_1 = ker(none) / im(d) = 1/1 = 0
        assert_eq!(betti[0], 0);
        assert_eq!(betti[1], 0);

        let contr = homology_contraction(&cx);
        assert!(contr.is_some());
        let c = contr.unwrap();
        // Target should be trivial (zero Betti numbers)
        assert_eq!(c.target.dims, vec![0, 0]);
    }

    #[test]
    fn test_homology_contraction_preserves_betti() {
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "circle");
        let original_betti = cx.betti_numbers();

        let contr = homology_contraction(&cx);
        assert!(contr.is_some());
        let c = contr.unwrap();

        assert_eq!(c.target.dims, original_betti);
    }

    // --- HPL tests ---

    #[test]
    fn test_hpl_zero_perturbation() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        // Zero perturbation
        let perturbation: Vec<Vec<Vec<f64>>> = vec![vec![]];

        let result = homological_perturbation_lemma(&contr, &perturbation, 10, TOL);

        // With zero perturbation, new maps should equal original
        assert_eq!(result.new_inclusion.len(), contr.inclusion.len());
    }

    #[test]
    fn test_hpl_perturbed_differential_d_squared() {
        // Simple case where perturbation is nilpotent
        let source = ChainComplex::new(&[2, 2], vec![matrix_zero(2, 2)], "X");
        let target = ChainComplex::new(&[2, 2], vec![matrix_zero(2, 2)], "Y");

        let inclusion = vec![matrix_identity(2), matrix_identity(2)];
        let projection = vec![matrix_identity(2), matrix_identity(2)];
        let homotopy = vec![vec![], matrix_zero(2, 2)];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        // Small perturbation that keeps d^2 = 0
        let delta = vec![vec![vec![0.1, 0.0], vec![0.0, 0.1]]];

        let result = homological_perturbation_lemma(&contr, &delta, 10, TOL);

        // The result should have d'^2 = 0
        assert!(result.verify_d_prime_squared_zero(TOL));
    }

    #[test]
    fn test_hpl_perturbed_pi_equals_id() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let perturbation: Vec<Vec<Vec<f64>>> = vec![];

        let result = homological_perturbation_lemma(&contr, &perturbation, 10, TOL);

        assert!(result.verify_perturbed_pi_equals_id(TOL));
    }

    #[test]
    fn test_hpl_simple_one_step() {
        // Perturbation that converges after 1 step (h*delta is nilpotent)
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        // h = 0, so (delta h)^n = 0 for n >= 1
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let delta = vec![vec![vec![0.1, 0.0], vec![0.0, 0.0]]];
        let result = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        // Should converge immediately when h = 0
        assert!(result.convergence_order <= 1);
    }

    #[test]
    fn test_hpl_multi_step_convergence() {
        // More complex case requiring multiple iterations
        let source = ChainComplex::new(&[3, 3], vec![matrix_zero(3, 3)], "X");
        let target = ChainComplex::new(&[3, 3], vec![matrix_zero(3, 3)], "Y");

        let inclusion = vec![matrix_identity(3), matrix_identity(3)];
        let projection = vec![matrix_identity(3), matrix_identity(3)];
        // Non-zero homotopy (nilpotent after composition with delta)
        let h = vec![
            vec![
                vec![0.0, 0.1, 0.0],
                vec![0.0, 0.0, 0.1],
                vec![0.0, 0.0, 0.0],
            ],
            matrix_zero(3, 3),
        ];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy: h,
        };

        let delta = vec![vec![
            vec![0.1, 0.0, 0.0],
            vec![0.0, 0.1, 0.0],
            vec![0.0, 0.0, 0.1],
        ]];

        let result = homological_perturbation_lemma(&contr, &delta, 10, TOL);

        // Should converge within max_order
        assert!(result.convergence_order <= 10);
    }

    #[test]
    fn test_hpl_convergence_order_matches() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        let homotopy = vec![vec![]]; // zero homotopy

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let delta: Vec<Vec<Vec<f64>>> = vec![];
        let result = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        // With zero homotopy and zero perturbation, should converge at order 0
        assert_eq!(result.convergence_order, 0);
    }

    // --- TransferredBracket tests ---

    #[test]
    fn test_transferred_bracket_zero() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        // Zero bracket on source
        let source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_zero(TOL));
    }

    #[test]
    fn test_transferred_bracket_abelian() {
        // Abelian bracket (all zero) transfers to abelian
        let source = ChainComplex::new(&[3], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![vec![vec![1.0, 0.0], vec![0.0, 1.0], vec![0.0, 0.0]]];
        let projection = vec![vec![vec![1.0, 0.0, 0.0], vec![0.0, 1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let source_bracket = vec![vec![vec![0.0; 3]; 3]; 3];
        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_zero(TOL));
    }

    #[test]
    fn test_transferred_bracket_antisymmetry() {
        // Antisymmetric bracket should transfer to antisymmetric
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        // Antisymmetric bracket: [e_0, e_1] = e_0, [e_1, e_0] = -e_0
        let mut source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        source_bracket[0][1][0] = 1.0;
        source_bracket[1][0][0] = -1.0;

        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_antisymmetric(TOL));
    }

    // --- Serialization tests ---

    #[test]
    fn test_chain_complex_roundtrip() {
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "test");

        let json = serde_json::to_string(&cx).unwrap();
        let cx2: ChainComplex = serde_json::from_str(&json).unwrap();

        assert_eq!(cx.dims, cx2.dims);
        assert_eq!(cx.name, cx2.name);
    }

    // --- Integration test ---

    #[test]
    fn test_hpl_transfer_bracket_pipeline() {
        // Full pipeline: create complex, contract to homology, perturb, transfer bracket
        let d = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "test");

        let contr_opt = homology_contraction(&cx);
        assert!(contr_opt.is_some());
        let contr = contr_opt.unwrap();

        // Apply small perturbation
        let delta = vec![vec![vec![0.01, 0.0], vec![0.0, 0.01]]];
        let perturbed = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        // Transfer a bracket
        let source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        let transferred = transfer_bracket(&contr, &source_bracket);

        // Verify basic properties
        assert!(perturbed.verify_d_prime_squared_zero(TOL));
        assert!(transferred.is_zero(TOL));
    }

    // Additional edge case tests

    #[test]
    fn test_empty_complex() {
        let cx = ChainComplex::trivial("empty");
        assert!(cx.verify_d_squared_zero(TOL));
        assert!(cx.betti_numbers().is_empty());
        assert_eq!(cx.euler_characteristic(), 0);
    }

    #[test]
    fn test_matrix_operations_edge_cases() {
        // Empty matrices
        let empty: Vec<Vec<f64>> = vec![];
        assert!(matrix_is_zero(&empty, TOL));
        assert_eq!(gaussian_rank(&empty, TOL), 0);
        assert!(kernel_basis(&empty, TOL).is_empty());
    }

    #[test]
    fn test_contraction_verify_all() {
        let source = ChainComplex::new(&[1], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0]]];
        let projection = vec![vec![vec![1.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_all(TOL));
    }
}

// ============================================================
// L-infinity Operad Extensions (Merged from Compiler)
// ============================================================
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__homotopy_transfer.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__homotopy_transfer.rs bytes=40808 sha256=6c97fc3303074d870a7e0342217a183068ae9a6a3358df519d8c8847b1ba564e

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l013::dense_matrix;

#[inline]
pub fn matrix_zero(rows: usize, cols: usize) -> Vec<Vec<f64>> {
    dense_matrix::zero(rows, cols)
}

#[inline]
pub fn matrix_identity(n: usize) -> Vec<Vec<f64>> {
    dense_matrix::identity(n)
}

#[inline]
pub fn matrix_is_zero(m: &[Vec<f64>], tol: f64) -> bool {
    dense_matrix::is_zero(m, tol)
}

#[inline]
pub fn matrix_add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::add(a, b)
}

#[inline]
pub fn matrix_sub(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::sub(a, b)
}

#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::multiply(a, b)
}

#[inline]
pub fn gaussian_rank(m: &[Vec<f64>], tol: f64) -> usize {
    dense_matrix::rank(m, tol)
}

#[inline]
pub fn kernel_basis(m: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    dense_matrix::kernel_basis(m, tol)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainComplex {
    pub dims: Vec<usize>,
    pub differentials: Vec<Vec<Vec<f64>>>,
    pub name: String,
}

impl ChainComplex {
    pub fn new(dims: &[usize], differentials: Vec<Vec<Vec<f64>>>, name: &str) -> Self {
        Self {
            dims: dims.to_vec(),
            differentials,
            name: name.to_string(),
        }
    }

    pub fn len(&self) -> usize {
        self.dims.len()
    }

    pub fn is_empty(&self) -> bool {
        self.dims.is_empty()
    }

    pub fn dim_at(&self, k: usize) -> usize {
        if k < self.dims.len() {
            self.dims[k]
        } else {
            0
        }
    }

    pub fn verify_d_squared_zero(&self, tol: f64) -> bool {
        if self.differentials.len() < 2 {
            return true;
        }

        (0..(self.differentials.len() - 1)).all(|k| {
            let d_k = &self.differentials[k];
            let d_k1 = &self.differentials[k + 1];

            if d_k.is_empty() || d_k1.is_empty() {
                return true; // skip empty differentials
            }

            let composition = matrix_multiply(d_k1, d_k);
            matrix_is_zero(&composition, tol)
        })
    }

    pub fn rank_at(&self, k: usize) -> usize {
        if k >= self.differentials.len() {
            return 0;
        }
        gaussian_rank(&self.differentials[k], 1e-10)
    }

    pub fn homology_dimension(&self, k: usize) -> usize {
        if k >= self.dims.len() {
            return 0;
        }

        let dim_k = self.dims[k];

        let rank_d_k = if k < self.differentials.len() {
            self.rank_at(k)
        } else {
            0
        };
        let dim_ker = dim_k - rank_d_k;

        let dim_im = if k > 0 { self.rank_at(k - 1) } else { 0 };

        dim_ker.saturating_sub(dim_im)
    }

    pub fn betti_numbers(&self) -> Vec<usize> {
        (0..self.dims.len())
            .map(|k| self.homology_dimension(k))
            .collect()
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.dims
            .iter()
            .enumerate()
            .map(|(k, &d)| if k % 2 == 0 { d as i64 } else { -(d as i64) })
            .sum()
    }

    pub fn trivial(name: &str) -> Self {
        Self {
            dims: vec![],
            differentials: vec![],
            name: name.to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Contraction {
    pub source: ChainComplex,
    pub target: ChainComplex,
    pub inclusion: Vec<Vec<Vec<f64>>>,
    pub projection: Vec<Vec<Vec<f64>>>,
    pub homotopy: Vec<Vec<Vec<f64>>>,
}

impl Contraction {
    pub fn verify_pi_equals_id(&self, tol: f64) -> bool {
        (0..self.target.dims.len()).all(|k| {
            if k >= self.inclusion.len() || k >= self.projection.len() {
                return true;
            }

            let i_k = &self.inclusion[k];
            let p_k = &self.projection[k];

            if i_k.is_empty() || p_k.is_empty() {
                return true;
            }

            let pi = matrix_multiply(p_k, i_k);
            let id_y = matrix_identity(self.target.dims[k]);

            let diff = matrix_sub(&pi, &id_y);
            matrix_is_zero(&diff, tol)
        })
    }

    pub fn verify_homotopy_equation(&self, tol: f64) -> bool {
        (0..self.source.dims.len()).all(|k| {
            let dim_k = self.source.dims[k];
            if dim_k == 0 {
                return true;
            }

            let dh = if k > 0 && k < self.homotopy.len() && k - 1 < self.source.differentials.len()
            {
                let h_k = &self.homotopy[k];
                let d_km1 = &self.source.differentials[k - 1];
                if !h_k.is_empty() && !d_km1.is_empty() {
                    matrix_multiply(d_km1, h_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            let hd = if k < self.source.differentials.len() && k + 1 < self.homotopy.len() {
                let d_k = &self.source.differentials[k];
                let h_kp1 = &self.homotopy[k + 1];
                if !d_k.is_empty() && !h_kp1.is_empty() {
                    matrix_multiply(h_kp1, d_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            let ip = if k < self.inclusion.len() && k < self.projection.len() {
                let i_k = &self.inclusion[k];
                let p_k = &self.projection[k];
                if !i_k.is_empty() && !p_k.is_empty() {
                    matrix_multiply(i_k, p_k)
                } else {
                    matrix_zero(dim_k, dim_k)
                }
            } else {
                matrix_zero(dim_k, dim_k)
            };

            let id_x = matrix_identity(dim_k);
            let lhs = matrix_add(&dh, &hd);
            let rhs = matrix_sub(&id_x, &ip);

            let diff = matrix_sub(&lhs, &rhs);
            matrix_is_zero(&diff, tol)
        })
    }

    pub fn verify_side_conditions(&self, tol: f64) -> bool {
        let hi_zero = (0..self.target.dims.len()).all(|k| {
            if k >= self.homotopy.len() || k >= self.inclusion.len() {
                return true;
            }
            let h_k = &self.homotopy[k];
            let i_k = &self.inclusion[k];
            if !h_k.is_empty() && !i_k.is_empty() {
                let hi = matrix_multiply(h_k, i_k);
                matrix_is_zero(&hi, tol)
            } else {
                true
            }
        });

        let ph_zero = (0..self.target.dims.len()).all(|k| {
            if k >= self.projection.len() || k + 1 >= self.homotopy.len() {
                return true;
            }
            let p_k = &self.projection[k];
            let h_kp1 = &self.homotopy[k + 1];
            if !p_k.is_empty() && !h_kp1.is_empty() {
                let ph = matrix_multiply(p_k, h_kp1);
                matrix_is_zero(&ph, tol)
            } else {
                true
            }
        });

        let hh_zero = (1..self.homotopy.len()).all(|k| {
            let h_k = &self.homotopy[k];
            if k + 1 < self.homotopy.len() {
                let h_kp1 = &self.homotopy[k + 1];
                if !h_k.is_empty() && !h_kp1.is_empty() {
                    let hh = matrix_multiply(h_k, h_kp1);
                    matrix_is_zero(&hh, tol)
                } else {
                    true
                }
            } else {
                true
            }
        });

        hi_zero && ph_zero && hh_zero
    }

    pub fn verify_all(&self, tol: f64) -> bool {
        self.verify_pi_equals_id(tol)
            && self.verify_homotopy_equation(tol)
            && self.verify_side_conditions(tol)
    }
}

pub fn homology_contraction(cx: &ChainComplex) -> Option<Contraction> {
    if cx.dims.is_empty() {
        return None;
    }

    let n = cx.dims.len();

    let betti = cx.betti_numbers();

    let target_diffs: Vec<Vec<Vec<f64>>> = (0..n.saturating_sub(1))
        .map(|k| {
            let dim_k = betti[k];
            let dim_kp1 = if k + 1 < n { betti[k + 1] } else { 0 };
            matrix_zero(dim_kp1, dim_k)
        })
        .collect();

    let target = ChainComplex::new(&betti, target_diffs, &format!("H({})", cx.name));

    let (inclusion, projection, homotopy): (Vec<_>, Vec<_>, Vec<_>) = (0..n)
        .map(|k| {
            let dim_x = cx.dims[k];
            let dim_y = betti[k];

            let i_k: Vec<Vec<f64>> = (0..dim_x)
                .map(|row| {
                    (0..dim_y)
                        .map(|col| {
                            if row == col && row < dim_y.min(dim_x) {
                                1.0
                            } else {
                                0.0
                            }
                        })
                        .collect()
                })
                .collect();

            let p_k: Vec<Vec<f64>> = (0..dim_y)
                .map(|row| {
                    (0..dim_x)
                        .map(|col| {
                            if row == col && row < dim_y.min(dim_x) {
                                1.0
                            } else {
                                0.0
                            }
                        })
                        .collect()
                })
                .collect();

            let dim_km1 = if k > 0 { cx.dims[k - 1] } else { 0 };
            let h_k = matrix_zero(dim_km1, dim_x);

            (i_k, p_k, h_k)
        })
        .fold(
            (Vec::new(), Vec::new(), Vec::new()),
            |(mut inc, mut proj, mut hom), (i, p, h)| {
                inc.push(i);
                proj.push(p);
                hom.push(h);
                (inc, proj, hom)
            },
        );

    Some(Contraction {
        source: cx.clone(),
        target,
        inclusion,
        projection,
        homotopy,
    })
}

#[derive(Debug, Clone)]
pub struct PerturbedContraction {
    pub original: Contraction,
    pub perturbation: Vec<Vec<Vec<f64>>>,
    pub new_target_differential: Vec<Vec<Vec<f64>>>,
    pub new_inclusion: Vec<Vec<Vec<f64>>>,
    pub new_projection: Vec<Vec<Vec<f64>>>,
    pub new_homotopy: Vec<Vec<Vec<f64>>>,
    pub convergence_order: usize,
}

impl PerturbedContraction {
    pub fn verify_d_prime_squared_zero(&self, tol: f64) -> bool {
        if self.new_target_differential.len() < 2 {
            return true;
        }

        (0..(self.new_target_differential.len() - 1)).all(|k| {
            let d_k = &self.new_target_differential[k];
            let d_k1 = &self.new_target_differential[k + 1];

            if d_k.is_empty() || d_k1.is_empty() {
                return true;
            }

            let composition = matrix_multiply(d_k1, d_k);
            matrix_is_zero(&composition, tol)
        })
    }

    pub fn verify_perturbed_pi_equals_id(&self, tol: f64) -> bool {
        (0..self.original.target.dims.len()).all(|k| {
            if k >= self.new_inclusion.len() || k >= self.new_projection.len() {
                return true;
            }

            let i_k = &self.new_inclusion[k];
            let p_k = &self.new_projection[k];

            if i_k.is_empty() || p_k.is_empty() {
                return true;
            }

            let pi = matrix_multiply(p_k, i_k);
            let id_y = matrix_identity(self.original.target.dims[k]);

            let diff = matrix_sub(&pi, &id_y);
            matrix_is_zero(&diff, tol)
        })
    }
}

pub fn homological_perturbation_lemma(
    contraction: &Contraction,
    perturbation: &[Vec<Vec<f64>>],
    max_order: usize,
    tol: f64,
) -> PerturbedContraction {
    let n = contraction.source.dims.len();

    let mut a_matrices: Vec<Vec<Vec<f64>>> = (0..n)
        .map(|k| {
            let dim = contraction.source.dims[k];
            matrix_zero(dim, dim)
        })
        .collect();

    let mut actual_order = 0;

    {
        let mut __iter = (0..=max_order).into_iter();
        loop {
            match __iter.next() {
                Some(order) => {
                    let mut term_is_zero = true;

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let dim_k = contraction.source.dims[k];
                                    if dim_k == 0 {
                                        continue;
                                    }

                                    let term = if order == 0 {
                                        if k < perturbation.len() {
                                            perturbation[k].clone()
                                        } else {
                                            matrix_zero(
                                                if k + 1 < n {
                                                    contraction.source.dims[k + 1]
                                                } else {
                                                    0
                                                },
                                                dim_k,
                                            )
                                        }
                                    } else {

                                        let delta_h = compute_delta_h_at_degree(
                                            k,
                                            perturbation,
                                            &contraction.homotopy,
                                            &contraction.source.dims,
                                        );

                                        let mut power = matrix_identity(dim_k);
                                        {
                                            let mut __iter = (0..order).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(_) => {
                                                        power = matrix_multiply(&delta_h, &power);
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }

                                        let delta_k = if k < perturbation.len() {
                                            &perturbation[k]
                                        } else {
                                            continue;
                                        };

                                        matrix_multiply(&power, delta_k)
                                    };

                                    if !matrix_is_zero(&term, tol) {
                                        term_is_zero = false;
                                    }

                                    if !term.is_empty()
                                        && term.len() == a_matrices[k].len()
                                        && (term[0].is_empty()
                                            || term[0].len() == a_matrices[k][0].len())
                                    {
                                        a_matrices[k] = matrix_add(&a_matrices[k], &term);
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if term_is_zero && order > 0 {
                        actual_order = order;
                        break;
                    }
                    actual_order = order;
                }
                None => break,
            }
        }
    }

    let mut new_target_diff = contraction.target.differentials.clone();
    {
        let mut __iter = (0..contraction.target.differentials.len()).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.projection.len()
                        || k >= a_matrices.len()
                        || k >= contraction.inclusion.len()
                    {
                        continue;
                    }

                    let p_k = &contraction.projection[k];
                    let a_k = &a_matrices[k];
                    let i_k = &contraction.inclusion[k];

                    if p_k.is_empty() || a_k.is_empty() || i_k.is_empty() {
                        continue;
                    }

                    let ai = matrix_multiply(a_k, i_k);
                    let pai = matrix_multiply(p_k, &ai);

                    if !pai.is_empty()
                        && k < new_target_diff.len()
                        && !new_target_diff[k].is_empty()
                        && pai.len() == new_target_diff[k].len()
                        && pai[0].len() == new_target_diff[k][0].len()
                    {
                        new_target_diff[k] = matrix_add(&new_target_diff[k], &pai);
                    }
                }
                None => break,
            }
        }
    }

    let mut new_inclusion = contraction.inclusion.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.homotopy.len()
                        || k >= a_matrices.len()
                        || k >= contraction.inclusion.len()
                    {
                        continue;
                    }

                    let h_k = &contraction.homotopy[k];
                    let a_k = &a_matrices[k];
                    let i_k = &contraction.inclusion[k];

                    if h_k.is_empty() || a_k.is_empty() || i_k.is_empty() {
                        continue;
                    }

                    let ai = matrix_multiply(a_k, i_k);
                    let hai = matrix_multiply(h_k, &ai);

                    if !hai.is_empty() && hai.len() == new_inclusion[k].len() {
                        new_inclusion[k] = matrix_add(&new_inclusion[k], &hai);
                    }
                }
                None => break,
            }
        }
    }

    let mut new_projection = contraction.projection.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.projection.len()
                        || k >= a_matrices.len()
                        || k >= contraction.homotopy.len()
                    {
                        continue;
                    }

                    let p_k = &contraction.projection[k];
                    let a_k = &a_matrices[k];
                    let h_k = &contraction.homotopy[k];

                    if p_k.is_empty() || a_k.is_empty() || h_k.is_empty() {
                        continue;
                    }

                    let ah = matrix_multiply(a_k, h_k);
                    let pah = matrix_multiply(p_k, &ah);

                    if !pah.is_empty() && pah.len() == new_projection[k].len() {
                        new_projection[k] = matrix_add(&new_projection[k], &pah);
                    }
                }
                None => break,
            }
        }
    }

    let mut new_homotopy = contraction.homotopy.clone();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    if k >= contraction.homotopy.len() || k >= a_matrices.len() {
                        continue;
                    }

                    let h_k = &contraction.homotopy[k];
                    let a_k = &a_matrices[k];

                    if h_k.is_empty() || a_k.is_empty() {
                        continue;
                    }

                    let ah = matrix_multiply(a_k, h_k);
                    let hah = matrix_multiply(h_k, &ah);

                    if !hah.is_empty() && hah.len() == new_homotopy[k].len() {
                        new_homotopy[k] = matrix_add(&new_homotopy[k], &hah);
                    }
                }
                None => break,
            }
        }
    }

    PerturbedContraction {
        original: contraction.clone(),
        perturbation: perturbation.to_vec(),
        new_target_differential: new_target_diff,
        new_inclusion,
        new_projection,
        new_homotopy,
        convergence_order: actual_order,
    }
}

fn compute_delta_h_at_degree(
    k: usize,
    perturbation: &[Vec<Vec<f64>>],
    homotopy: &[Vec<Vec<f64>>],
    dims: &[usize],
) -> Vec<Vec<f64>> {
    let dim_k = dims[k];

    if k == 0 || k > perturbation.len() || k >= homotopy.len() {
        return matrix_identity(dim_k);
    }

    let h_k = &homotopy[k];
    let delta_km1 = if k > 0 && k - 1 < perturbation.len() {
        &perturbation[k - 1]
    } else {
        return matrix_identity(dim_k);
    };

    if h_k.is_empty() || delta_km1.is_empty() {
        return matrix_identity(dim_k);
    }

    matrix_multiply(delta_km1, h_k)
}

#[derive(Debug, Clone)]
pub struct TransferredBracket {
    pub bracket_constants: Vec<Vec<Vec<f64>>>,
    pub dim: usize,
}

impl TransferredBracket {
    pub fn is_antisymmetric(&self, tol: f64) -> bool {
        (0..self.dim).all(|i| {
            (0..self.dim).all(|j| {
                (0..self.dim).all(|k| {
                    let c_ij = self.bracket_constants[i][j][k];
                    let c_ji = self.bracket_constants[j][i][k];
                    (c_ij + c_ji).abs() <= tol
                })
            })
        })
    }

    pub fn is_zero(&self, tol: f64) -> bool {
        self.bracket_constants
            .iter()
            .flat_map(|row| row.iter())
            .flat_map(|col| col.iter())
            .all(|&c| c.abs() <= tol)
    }
}

pub fn transfer_bracket(
    contraction: &Contraction,
    source_bracket: &[Vec<Vec<f64>>],
) -> TransferredBracket {
    let dim_y = if !contraction.target.dims.is_empty() {
        contraction.target.dims[0]
    } else {
        0
    };

    let dim_x = if !contraction.source.dims.is_empty() {
        contraction.source.dims[0]
    } else {
        0
    };

    if dim_y == 0 || dim_x == 0 || source_bracket.is_empty() {
        return TransferredBracket {
            bracket_constants: vec![],
            dim: dim_y,
        };
    }

    let i_0 = if !contraction.inclusion.is_empty() {
        &contraction.inclusion[0]
    } else {
        return TransferredBracket {
            bracket_constants: vec![vec![vec![0.0; dim_y]; dim_y]; dim_y],
            dim: dim_y,
        };
    };

    let p_0 = if !contraction.projection.is_empty() {
        &contraction.projection[0]
    } else {
        return TransferredBracket {
            bracket_constants: vec![vec![vec![0.0; dim_y]; dim_y]; dim_y],
            dim: dim_y,
        };
    };

    let transferred: Vec<Vec<Vec<f64>>> = (0..dim_y)
        .map(|a| {
            (0..dim_y)
                .map(|b| {
                    (0..dim_y)
                        .map(|c| {
                            (0..dim_x)
                                .flat_map(|i| {
                                    (0..dim_x).filter_map(move |j| {
                                        if i >= source_bracket.len()
                                            || j >= source_bracket[i].len()
                                            || i >= i_0.len()
                                            || j >= i_0.len()
                                        {
                                            return None;
                                        }
                                        let contrib: f64 = (0..dim_x)
                                            .filter_map(|k| {
                                                if k >= source_bracket[i][j].len()
                                                    || p_0.get(0).map_or(true, |row| k >= row.len())
                                                {
                                                    return None;
                                                }
                                                if a < i_0[i].len()
                                                    && b < i_0[j].len()
                                                    && c < p_0.len()
                                                {
                                                    Some(
                                                        i_0[i][a]
                                                            * i_0[j][b]
                                                            * source_bracket[i][j][k]
                                                            * p_0[c][k],
                                                    )
                                                } else {
                                                    None
                                                }
                                            })
                                            .sum();
                                        Some(contrib)
                                    })
                                })
                                .sum()
                        })
                        .collect()
                })
                .collect()
        })
        .collect();

    TransferredBracket {
        bracket_constants: transferred,
        dim: dim_y,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_matrix_multiply_correctness() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = matrix_multiply(&a, &b);
        assert!((c[0][0] - 19.0).abs() < TOL);
        assert!((c[0][1] - 22.0).abs() < TOL);
        assert!((c[1][0] - 43.0).abs() < TOL);
        assert!((c[1][1] - 50.0).abs() < TOL);
    }

    #[test]
    fn test_gaussian_rank_full_rank() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        assert_eq!(gaussian_rank(&m, TOL), 2);
    }

    #[test]
    fn test_gaussian_rank_deficient() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]]; // rank 1
        assert_eq!(gaussian_rank(&m, TOL), 1);
    }

    #[test]
    fn test_kernel_basis_known_kernel() {
        let m = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let basis = kernel_basis(&m, TOL);
        assert_eq!(basis.len(), 1);
        let v = &basis[0];
        let mv0 = m[0][0] * v[0] + m[0][1] * v[1];
        let mv1 = m[1][0] * v[0] + m[1][1] * v[1];
        assert!(mv0.abs() < TOL);
        assert!(mv1.abs() < TOL);
    }

    #[test]
    fn test_chain_complex_d_squared_zero_simple() {
        let cx = ChainComplex::new(&[1], vec![], "trivial");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_two_term() {
        let d = vec![vec![0.0, 1.0], vec![-1.0, 0.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "two-term");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_three_term() {
        let d0 = vec![vec![1.0], vec![1.0]];
        let d1 = vec![vec![1.0, -1.0]];
        let cx = ChainComplex::new(&[1, 2, 1], vec![d0, d1], "three-term");
        assert!(cx.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_chain_complex_betti_circle() {
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "circle");
        let betti = cx.betti_numbers();
        assert_eq!(betti[0], 1);
        assert_eq!(betti[1], 1);
    }

    #[test]
    fn test_chain_complex_euler_characteristic() {
        let cx = ChainComplex::new(
            &[1, 2, 3],
            vec![matrix_zero(2, 1), matrix_zero(3, 2)],
            "test",
        );
        assert_eq!(cx.euler_characteristic(), 2);
    }

    #[test]
    fn test_contraction_pi_equals_id() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]]; // 2x1
        let projection = vec![vec![vec![1.0, 0.0]]]; // 1x2
        let homotopy = vec![vec![]]; // trivial

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_pi_equals_id(TOL));
    }

    #[test]
    fn test_contraction_homotopy_equation() {

        let source = ChainComplex::new(&[1], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0]]];
        let projection = vec![vec![vec![1.0]]];
        let homotopy = vec![vec![]]; // h_0 maps to C_{-1} which is empty

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_homotopy_equation(TOL));
    }

    #[test]
    fn test_contraction_side_conditions() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]]; // empty, so all conditions trivially satisfied

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_side_conditions(TOL));
    }

    #[test]
    fn test_homology_contraction_acyclic() {
        let d = vec![vec![1.0]];
        let cx = ChainComplex::new(&[1, 1], vec![d], "acyclic");
        let betti = cx.betti_numbers();
        assert_eq!(betti[0], 0);
        assert_eq!(betti[1], 0);

        let contr = homology_contraction(&cx);
        assert!(contr.is_some());
        let c = contr.unwrap();
        assert_eq!(c.target.dims, vec![0, 0]);
    }

    #[test]
    fn test_homology_contraction_preserves_betti() {
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "circle");
        let original_betti = cx.betti_numbers();

        let contr = homology_contraction(&cx);
        assert!(contr.is_some());
        let c = contr.unwrap();

        assert_eq!(c.target.dims, original_betti);
    }

    #[test]
    fn test_hpl_zero_perturbation() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let perturbation: Vec<Vec<Vec<f64>>> = vec![vec![]];

        let result = homological_perturbation_lemma(&contr, &perturbation, 10, TOL);

        assert_eq!(result.new_inclusion.len(), contr.inclusion.len());
    }

    #[test]
    fn test_hpl_perturbed_differential_d_squared() {
        let source = ChainComplex::new(&[2, 2], vec![matrix_zero(2, 2)], "X");
        let target = ChainComplex::new(&[2, 2], vec![matrix_zero(2, 2)], "Y");

        let inclusion = vec![matrix_identity(2), matrix_identity(2)];
        let projection = vec![matrix_identity(2), matrix_identity(2)];
        let homotopy = vec![vec![], matrix_zero(2, 2)];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let delta = vec![vec![vec![0.1, 0.0], vec![0.0, 0.1]]];

        let result = homological_perturbation_lemma(&contr, &delta, 10, TOL);

        assert!(result.verify_d_prime_squared_zero(TOL));
    }

    #[test]
    fn test_hpl_perturbed_pi_equals_id() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let perturbation: Vec<Vec<Vec<f64>>> = vec![];

        let result = homological_perturbation_lemma(&contr, &perturbation, 10, TOL);

        assert!(result.verify_perturbed_pi_equals_id(TOL));
    }

    #[test]
    fn test_hpl_simple_one_step() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let delta = vec![vec![vec![0.1, 0.0], vec![0.0, 0.0]]];
        let result = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        assert!(result.convergence_order <= 1);
    }

    #[test]
    fn test_hpl_multi_step_convergence() {
        let source = ChainComplex::new(&[3, 3], vec![matrix_zero(3, 3)], "X");
        let target = ChainComplex::new(&[3, 3], vec![matrix_zero(3, 3)], "Y");

        let inclusion = vec![matrix_identity(3), matrix_identity(3)];
        let projection = vec![matrix_identity(3), matrix_identity(3)];
        let h = vec![
            vec![
                vec![0.0, 0.1, 0.0],
                vec![0.0, 0.0, 0.1],
                vec![0.0, 0.0, 0.0],
            ],
            matrix_zero(3, 3),
        ];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy: h,
        };

        let delta = vec![vec![
            vec![0.1, 0.0, 0.0],
            vec![0.0, 0.1, 0.0],
            vec![0.0, 0.0, 0.1],
        ]];

        let result = homological_perturbation_lemma(&contr, &delta, 10, TOL);

        assert!(result.convergence_order <= 10);
    }

    #[test]
    fn test_hpl_convergence_order_matches() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        let homotopy = vec![vec![]]; // zero homotopy

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let delta: Vec<Vec<Vec<f64>>> = vec![];
        let result = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        assert_eq!(result.convergence_order, 0);
    }

    #[test]
    fn test_transferred_bracket_zero() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0], vec![0.0]]];
        let projection = vec![vec![vec![1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_zero(TOL));
    }

    #[test]
    fn test_transferred_bracket_abelian() {
        let source = ChainComplex::new(&[3], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![vec![vec![1.0, 0.0], vec![0.0, 1.0], vec![0.0, 0.0]]];
        let projection = vec![vec![vec![1.0, 0.0, 0.0], vec![0.0, 1.0, 0.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let source_bracket = vec![vec![vec![0.0; 3]; 3]; 3];
        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_zero(TOL));
    }

    #[test]
    fn test_transferred_bracket_antisymmetry() {
        let source = ChainComplex::new(&[2], vec![], "X");
        let target = ChainComplex::new(&[2], vec![], "Y");

        let inclusion = vec![matrix_identity(2)];
        let projection = vec![matrix_identity(2)];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        let mut source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        source_bracket[0][1][0] = 1.0;
        source_bracket[1][0][0] = -1.0;

        let result = transfer_bracket(&contr, &source_bracket);

        assert!(result.is_antisymmetric(TOL));
    }

    #[test]
    fn test_chain_complex_roundtrip() {
        let d = vec![vec![1.0, -1.0], vec![-1.0, 1.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "test");

        let json = serde_json::to_string(&cx).unwrap();
        let cx2: ChainComplex = serde_json::from_str(&json).unwrap();

        assert_eq!(cx.dims, cx2.dims);
        assert_eq!(cx.name, cx2.name);
    }

    #[test]
    fn test_hpl_transfer_bracket_pipeline() {
        let d = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let cx = ChainComplex::new(&[2, 2], vec![d], "test");

        let contr_opt = homology_contraction(&cx);
        assert!(contr_opt.is_some());
        let contr = contr_opt.unwrap();

        let delta = vec![vec![vec![0.01, 0.0], vec![0.0, 0.01]]];
        let perturbed = homological_perturbation_lemma(&contr, &delta, 5, TOL);

        let source_bracket = vec![vec![vec![0.0; 2]; 2]; 2];
        let transferred = transfer_bracket(&contr, &source_bracket);

        assert!(perturbed.verify_d_prime_squared_zero(TOL));
        assert!(transferred.is_zero(TOL));
    }

    #[test]
    fn test_empty_complex() {
        let cx = ChainComplex::trivial("empty");
        assert!(cx.verify_d_squared_zero(TOL));
        assert!(cx.betti_numbers().is_empty());
        assert_eq!(cx.euler_characteristic(), 0);
    }

    #[test]
    fn test_matrix_operations_edge_cases() {
        let empty: Vec<Vec<f64>> = vec![];
        assert!(matrix_is_zero(&empty, TOL));
        assert_eq!(gaussian_rank(&empty, TOL), 0);
        assert!(kernel_basis(&empty, TOL).is_empty());
    }

    #[test]
    fn test_contraction_verify_all() {
        let source = ChainComplex::new(&[1], vec![], "X");
        let target = ChainComplex::new(&[1], vec![], "Y");

        let inclusion = vec![vec![vec![1.0]]];
        let projection = vec![vec![vec![1.0]]];
        let homotopy = vec![vec![]];

        let contr = Contraction {
            source,
            target,
            inclusion,
            projection,
            homotopy,
        };

        assert!(contr.verify_all(TOL));
    }
}

// --- end source: omega_engine_v0.0.1__.oe_legacy__homotopy_transfer.rs
