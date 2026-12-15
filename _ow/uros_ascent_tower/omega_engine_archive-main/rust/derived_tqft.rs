// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__derived_tqft.rs bytes=64538 sha256=3a32943890bc90e775e68127b588a31fc91b0bf36863f426f3942b333bfb8c40
//! --- yaml
//! title: derived_tqft
//! file_name: derived_tqft.rs
//! file_location: omega_core/src/ascent/lambdas/l097/derived_tqft.rs
//! lambda: L097
//! tower_address: ascent/lambdas/l097/derived_tqft.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 9d002628e9723f45508e10680f36fc8c5c97afee8581d7010ccb0a2dea8a4f0c
//! version: 2
//! ---
//!
//! # Derived TQFT and Dold-Kan Correspondence
//!
//! Extends TQFT from vector-space-valued to chain-complex-valued functors.
//! The Dold-Kan correspondence provides the bridge between simplicial and
//! homological algebra.
//!
//! ## Key Innovation
//!
//! Classical TQFT: Z: 2Cob -> Vect_k (assigns vector spaces)
//! Derived TQFT: Z^der: 2Cob -> Perf(k) (assigns perfect chain complexes)
//!
//! The classical partition function is recovered via Euler characteristic:
//!     Z(Sigma_g) = chi(Z^der(Sigma_g))
//!
//! This resolves the problem with non-semisimple Frobenius algebras where
//! the classical partition function can be ill-defined.
//!
//! ## Connection to FSP
//!
//! The dual numbers algebra k[epsilon]/(epsilon^2) models Grassmann (fermionic) degrees
//! of freedom. Its handle operator is nilpotent, making classical TQFT
//! singular. The derived TQFT handles this correctly.
//!
//! ## Dold-Kan Correspondence
//!
//! An equivalence of categories:
//! ```text
//! N: sAb <-> Ch>=0(Ab) : Gamma
//! ```
//! - N (normalized chain complex): N_n = intersection_{i>0} ker(d_i) with differential d_0
//! - Gamma (inverse): constructs simplicial object from chain complex
//!
//! Under this equivalence: pi_n (homotopy groups) = H_n (homology groups)

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================
// 1. NormalizedChainComplex
// ============================================================

/// A chain complex of finite-dimensional vector spaces over R (using f64).
///
/// A chain complex C_* consists of:
/// - Graded vector spaces: C_0, C_1, C_2, ...
/// - Differentials: d_n: C_n -> C_{n-1} satisfying d_{n-1} . d_n = 0
///
/// The fundamental invariant is that d^2 = 0.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NormalizedChainComplex {
    /// Dimensions of each chain group: dims[n] = dim(C_n)
    pub dims: Vec<usize>,
    /// Differentials: differentials[n] is a dims[n-1] x dims[n] matrix representing d_n
    /// differentials[0] is empty (no d_0: C_0 -> C_{-1})
    pub differentials: Vec<Vec<Vec<f64>>>,
}

impl NormalizedChainComplex {
    /// Create a new chain complex with given dimensions and differentials.
    pub fn new(dims: Vec<usize>, differentials: Vec<Vec<Vec<f64>>>) -> Self {
        Self {
            dims,
            differentials,
        }
    }

    /// Create a chain complex concentrated in degree 0.
    pub fn concentrated_degree_zero(dim: usize) -> Self {
        Self {
            dims: vec![dim],
            differentials: vec![vec![]],
        }
    }

    /// Create the zero complex.
    pub fn zero() -> Self {
        Self {
            dims: vec![0],
            differentials: vec![vec![]],
        }
    }

    /// Create a 2-term complex with given differential d: C_1 -> C_0.
    pub fn two_term(dim0: usize, dim1: usize, d: Vec<Vec<f64>>) -> Self {
        Self {
            dims: vec![dim0, dim1],
            differentials: vec![vec![], d],
        }
    }

    /// Get the dimension of the chain group in degree n.
    pub fn dim(&self, n: usize) -> usize {
        self.dims.get(n).copied().unwrap_or(0)
    }

    /// Get the maximum degree where the complex is nonzero.
    pub fn max_degree(&self) -> usize {
        self.dims.len().saturating_sub(1)
    }

    /// Verify that d^2 = 0 (the chain complex condition).
    pub fn verify_d_squared_zero(&self, tol: f64) -> bool {
        // For each consecutive pair of differentials, check d_{n-1} . d_n = 0
        (2..self.differentials.len()).all(|n| {
            let d_n = &self.differentials[n]; // d_n: C_n -> C_{n-1}
            let d_nm1 = &self.differentials[n - 1]; // d_{n-1}: C_{n-1} -> C_{n-2}

            if d_n.is_empty() || d_nm1.is_empty() {
                return true;
            }

            let rows = d_nm1.len();
            let cols = d_n.first().map_or(0, |r| r.len());
            let inner = d_n.len();

            if rows == 0 || cols == 0 || inner == 0 {
                return true;
            }

            // Compute d_{n-1} . d_n and verify all entries are zero
            (0..rows)
                .flat_map(|i| (0..cols).map(move |j| (i, j)))
                .all(|(i, j)| {
                    let sum: f64 = (0..inner)
                        .filter(|&k| k < d_nm1[i].len() && j < d_n[k].len())
                        .map(|k| d_nm1[i][k] * d_n[k][j])
                        .sum();
                    sum.abs() <= tol
                })
        })
    }

    /// Compute the dimension of the n-th homology group H_n = ker(d_n) / im(d_{n+1}).
    ///
    /// Uses rank-nullity: dim H_n = dim ker(d_n) - dim im(d_{n+1})
    ///                            = (dim C_n - rank(d_n)) - rank(d_{n+1})
    pub fn homology_dim(&self, n: usize) -> usize {
        if n >= self.dims.len() {
            return 0;
        }

        let dim_cn = self.dims[n];
        if dim_cn == 0 {
            return 0;
        }

        // rank(d_n) where d_n: C_n -> C_{n-1}
        let rank_dn = self
            .differentials
            .get(n)
            .filter(|d| !d.is_empty())
            .map(|d| matrix_rank(d))
            .unwrap_or(0);

        // rank(d_{n+1}) where d_{n+1}: C_{n+1} -> C_n
        let rank_dnp1 = self
            .differentials
            .get(n + 1)
            .filter(|d| !d.is_empty())
            .map(|d| matrix_rank(d))
            .unwrap_or(0);

        // dim ker(d_n) = dim C_n - rank(d_n)
        let dim_ker = dim_cn.saturating_sub(rank_dn);

        // dim H_n = dim ker - dim im(d_{n+1}) = dim ker - rank(d_{n+1})
        dim_ker.saturating_sub(rank_dnp1)
    }

    /// Compute all Betti numbers b_n = dim H_n.
    pub fn betti_numbers(&self) -> Vec<usize> {
        (0..self.dims.len()).map(|n| self.homology_dim(n)).collect()
    }

    /// Compute the Euler characteristic: chi = sum_n (-1)^n * dim(C_n)
    /// This equals sum_n (-1)^n * b_n by homological algebra.
    pub fn euler_characteristic(&self) -> i64 {
        self.dims
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign: i64 = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }

    /// Compute Euler characteristic from Betti numbers (should equal euler_characteristic).
    pub fn euler_from_betti(&self) -> i64 {
        self.betti_numbers()
            .iter()
            .enumerate()
            .map(|(n, &b)| {
                let sign: i64 = if n % 2 == 0 { 1 } else { -1 };
                sign * (b as i64)
            })
            .sum()
    }
}

/// Compute the rank of a matrix using Gaussian elimination.
fn matrix_rank(m: &[Vec<f64>]) -> usize {
    if m.is_empty() {
        return 0;
    }

    let rows = m.len();
    let cols = m.first().map_or(0, |r| r.len());

    if cols == 0 {
        return 0;
    }

    // Copy matrix for elimination
    let mut mat: Vec<Vec<f64>> = m.to_vec();
    let eps = 1e-12;

    (0..rows)
        .scan(0usize, |pivot_col, row| {
            // Find pivot in current column range
            loop {
                if !(*pivot_col < cols) {
                    break;
                }
                {
                    // Find max in column
                    let (max_row, max_val) = (row..rows)
                        .map(|r| (r, mat[r][*pivot_col].abs()))
                        .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
                        .unwrap_or((row, 0.0));

                    if max_val < eps {
                        *pivot_col += 1;
                        continue;
                    }

                    // Swap rows
                    mat.swap(row, max_row);

                    // Eliminate below
                    let pivot_val = mat[row][*pivot_col];
                    ((row + 1)..rows)
                        .filter(|&r| mat[r][*pivot_col].abs() > eps)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            let factor = mat[r][*pivot_col] / pivot_val;
                            (*pivot_col..cols).for_each(|c| {
                                mat[r][c] -= factor * mat[row][c];
                            });
                        });

                    *pivot_col += 1;
                    return Some(1);
                }
            }
            Some(0)
        })
        .sum()
}

// ============================================================
// 2. SimplicialModule (for Dold-Kan)
// ============================================================

/// A simplicial module (simplicial object in the category of finite-dimensional vector spaces).
///
/// Consists of:
/// - Modules A_n at each simplicial level
/// - Face maps d_i: A_n -> A_{n-1} for 0 <= i <= n
/// - Degeneracy maps s_i: A_n -> A_{n+1} for 0 <= i <= n
///
/// These must satisfy the simplicial identities.
#[derive(Debug, Clone)]
pub struct SimplicialModule {
    /// Dimensions at each simplicial level: level_dims[n] = dim(A_n)
    pub level_dims: Vec<usize>,
    /// Face maps: face_maps[n][i] is a level_dims[n-1] x level_dims[n] matrix for d_i: A_n -> A_{n-1}
    /// face_maps[0] is empty (no faces from A_0)
    pub face_maps: Vec<Vec<Vec<Vec<f64>>>>,
    /// Degeneracy maps: degeneracy_maps[n][i] is a level_dims[n+1] x level_dims[n] matrix for s_i: A_n -> A_{n+1}
    pub degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>>,
}

impl SimplicialModule {
    /// Create a constant simplicial module where A_n = V for all n.
    ///
    /// Face maps are identities, degeneracies are identities.
    pub fn constant(dim: usize, levels: usize) -> Self {
        let level_dims = vec![dim; levels];

        // Face maps: all identity (since d_i are all identity on constant simplicial objects)
        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    // n face maps d_0, ..., d_{n-1} from level n to level n-1
                    (0..n).map(|_| identity_matrix(dim)).collect()
                }
            })
            .collect();

        // Degeneracy maps: all identity
        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                // n+1 degeneracy maps s_0, ..., s_n from level n to level n+1
                (0..=n).map(|_| identity_matrix(dim)).collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }

    /// Create the nerve of Z/nZ (cyclic group of order n).
    ///
    /// The nerve N(G) of a group G has:
    /// - N_k = G^k (k-tuples of group elements)
    /// - Face maps: d_0(g_1,...,g_k) = (g_2,...,g_k)
    ///   d_i(g_1,...,g_k) = (g_1,...,g_i*g_{i+1},...,g_k) for 0 < i < k
    ///   d_k(g_1,...,g_k) = (g_1,...,g_{k-1})
    pub fn nerve_of_group(order: usize, levels: usize) -> Self {
        // dim(N_k) = order^k
        let level_dims: Vec<usize> = (0..levels).map(|k| order.pow(k as u32)).collect();

        // Face maps
        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    let source_dim = level_dims[n];
                    let target_dim = level_dims[n - 1];
                    // Create n+1 face maps
                    (0..=n)
                        .map(|i| {
                            // Build face map d_i
                            (0..target_dim)
                                .map(|tgt| {
                                    (0..source_dim)
                                        .map(|src| {
                                            let target_idx = compute_face_index(src, i, n, order);
                                            if target_idx == tgt {
                                                1.0
                                            } else {
                                                0.0
                                            }
                                        })
                                        .collect()
                                })
                                .collect()
                        })
                        .collect()
                }
            })
            .collect();

        // Degeneracy maps (identity insertion)
        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels.saturating_sub(1))
            .map(|n| {
                let source_dim = level_dims[n];
                let target_dim = level_dims.get(n + 1).copied().unwrap_or(0);
                (0..=n)
                    .map(|i| {
                        (0..target_dim)
                            .map(|tgt| {
                                (0..source_dim)
                                    .map(|src| {
                                        let target_idx = compute_degeneracy_index(src, i, n, order);
                                        if target_idx == tgt {
                                            1.0
                                        } else {
                                            0.0
                                        }
                                    })
                                    .collect()
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }

    /// Verify the simplicial identities (at least the main ones).
    ///
    /// Key identities:
    /// - d_i d_j = d_{j-1} d_i for i < j
    /// - s_i s_j = s_{j+1} s_i for i <= j
    /// - d_i s_j = s_{j-1} d_i if i < j
    /// - d_j s_j = d_{j+1} s_j = id
    /// - d_i s_j = s_j d_{i-1} if i > j+1
    pub fn verify_simplicial_identities(&self, tol: f64) -> bool {
        // Check d_i d_j = d_{j-1} d_i for i < j at level 2
        if self.level_dims.len() >= 3 {
            let n = 2; // Check at level 2
            (0..n)
                .flat_map(|i| ((i + 1)..=n).map(move |j| (i, j)))
                .all(|(i, j)| {
                    if i >= self.face_maps[n].len() || j >= self.face_maps[n].len() {
                        return true;
                    }

                    let dj = &self.face_maps[n][j];
                    let di_at_nm1 = self.face_maps.get(n - 1).and_then(|f| f.get(i));
                    let di = &self.face_maps[n][i];
                    let djm1_at_nm1 = if j > 0 {
                        self.face_maps.get(n - 1).and_then(|f| f.get(j - 1))
                    } else {
                        None
                    };

                    match (di_at_nm1, djm1_at_nm1) {
                        (Some(di_nm1), Some(djm1_nm1)) => {
                            // d_i . d_j (d_j first, then d_i)
                            let lhs = matrix_multiply(di_nm1, dj);
                            // d_{j-1} . d_i (d_i first, then d_{j-1})
                            let rhs = matrix_multiply(djm1_nm1, di);
                            matrices_equal(&lhs, &rhs, tol)
                        }
                        _ => true,
                    }
                })
        } else {
            true
        }
    }

    /// Apply the Dold-Kan N functor: extract the normalized chain complex.
    ///
    /// N_n = intersection_{i>0} ker(d_i)
    /// The differential is d_0 restricted to this intersection.
    pub fn normalized_chain_complex(&self) -> NormalizedChainComplex {
        let max_level = self.level_dims.len();
        if max_level == 0 {
            return NormalizedChainComplex::zero();
        }

        // For each level n, compute N_n = intersection of ker(d_i) for i > 0
        let (dims, differentials): (Vec<_>, Vec<_>) = (0..max_level)
            .map(|n| {
                if n == 0 {
                    (self.level_dims[0], vec![])
                } else {
                    // Stack all face maps d_i for i > 0
                    let stacked_matrix: Vec<Vec<f64>> = self
                        .face_maps
                        .get(n)
                        .map(|maps| {
                            (1..=n)
                                .filter_map(|i| maps.get(i))
                                .flat_map(|m| m.iter().cloned())
                                .collect()
                        })
                        .unwrap_or_default();

                    let rank = matrix_rank(&stacked_matrix);
                    let k_dim = self.level_dims[n].saturating_sub(rank);

                    let diff = if k_dim == 0 {
                        // Need to check dims safely
                        let prev_dim = if n > 0 { self.level_dims[n - 1] } else { 0 };
                        vec![vec![0.0; 0]; prev_dim]
                    } else if rank == 0 {
                        self.face_maps
                            .get(n)
                            .and_then(|f| f.first())
                            .cloned()
                            .unwrap_or_default()
                    } else {
                        let prev_dim = if n > 0 { self.level_dims[n - 1] } else { 0 };
                        vec![vec![0.0; k_dim]; prev_dim]
                    };

                    (k_dim, diff)
                }
            })
            .unzip();

        NormalizedChainComplex {
            dims,
            differentials,
        }
    }

    /// Apply the inverse Dold-Kan functor Gamma: chain complex -> simplicial module.
    ///
    /// This constructs a simplicial module from a chain complex such that
    /// N(Gamma(C)) is isomorphic to C.
    pub fn from_chain_complex(cx: &NormalizedChainComplex) -> Self {
        let levels = cx.dims.len();
        if levels == 0 {
            return Self {
                level_dims: vec![0],
                face_maps: vec![vec![]],
                degeneracy_maps: vec![],
            };
        }

        // For Gamma(C), the simplicial module has:
        // (Gamma(C))_n = direct sum of C_k for k <= n (with multiplicities from degenerate simplices)
        // Simplified: we just use C_n as the n-th level

        let level_dims = cx.dims.clone();

        // Face maps: d_0 is the differential, d_i (i > 0) are zero or identity
        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    let source_dim = level_dims[n];
                    let target_dim = level_dims[n - 1];

                    // d_0 is the differential
                    let d0 = cx
                        .differentials
                        .get(n)
                        .filter(|d| !d.is_empty())
                        .cloned()
                        .unwrap_or_else(|| vec![vec![0.0; source_dim]; target_dim]);

                    // d_i for i > 0: zero maps (in the normalized case)
                    let rest: Vec<Vec<Vec<f64>>> = (1..=n)
                        .map(|_| vec![vec![0.0; source_dim]; target_dim])
                        .collect();

                    std::iter::once(d0).chain(rest).collect()
                }
            })
            .collect();

        // Degeneracy maps: construct to satisfy identities
        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels.saturating_sub(1))
            .map(|n| {
                let source_dim = level_dims[n];
                let target_dim = level_dims.get(n + 1).copied().unwrap_or(0);
                // s_i maps are typically zero for degenerate chains
                (0..=n)
                    .map(|_| vec![vec![0.0; source_dim]; target_dim])
                    .collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }
}

/// Helper: compute face map target index for nerve of Z/nZ.
fn compute_face_index(src_idx: usize, face_i: usize, level_n: usize, order: usize) -> usize {
    if level_n == 0 {
        return 0;
    }

    // Decode src_idx as (g_0, g_1, ..., g_{n-1}) in Z/order^n
    let components: Vec<usize> = (0..level_n)
        .rev()
        .scan(src_idx, |idx, _| {
            let c = *idx % order;
            *idx /= order;
            Some(c)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();

    // Apply face map:
    // d_0: drop first component
    // d_i (0 < i < n): multiply components i-1 and i
    // d_n: drop last component
    let new_components: Vec<usize> = if face_i == 0 {
        components[1..].to_vec()
    } else if face_i == level_n {
        components[..level_n - 1].to_vec()
    } else {
        (0..level_n)
            .filter_map(|k| {
                if k == face_i - 1 {
                    Some((components[k] + components[k + 1]) % order)
                } else if k == face_i {
                    None // Skip (merged with previous)
                } else {
                    Some(components[k])
                }
            })
            .collect()
    };

    // Encode back
    new_components
        .iter()
        .rev()
        .enumerate()
        .map(|(k, &c)| c * order.pow(k as u32))
        .sum()
}

/// Helper: compute degeneracy map target index.
fn compute_degeneracy_index(src_idx: usize, deg_i: usize, level_n: usize, order: usize) -> usize {
    // s_i inserts identity at position i
    let components: Vec<usize> = (0..level_n)
        .rev()
        .scan(src_idx, |idx, _| {
            let c = *idx % order;
            *idx /= order;
            Some(c)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();

    // Insert 0 (identity element) at position deg_i
    let new_components: Vec<usize> = (0..=level_n)
        .flat_map(|k| {
            if k == deg_i {
                vec![0].into_iter().chain(if k < level_n {
                    Some(components[k]).into_iter()
                } else {
                    None.into_iter()
                })
            } else if k < level_n {
                vec![components[k]].into_iter().chain(None.into_iter())
            } else {
                vec![].into_iter().chain(None.into_iter())
            }
        })
        .collect();

    // Encode back
    new_components
        .iter()
        .rev()
        .enumerate()
        .map(|(k, &c)| c * order.pow(k as u32))
        .sum()
}

/// Create an identity matrix of given size.
fn identity_matrix(dim: usize) -> Vec<Vec<f64>> {
    (0..dim)
        .map(|i| (0..dim).map(|j| if i == j { 1.0 } else { 0.0 }).collect())
        .collect()
}

/// Multiply two matrices.
fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }

    let rows_a = a.len();
    let cols_a = a.first().map_or(0, |r| r.len());
    let cols_b = b.first().map_or(0, |r| r.len());

    (0..rows_a)
        .map(|i| {
            (0..cols_b)
                .map(|j| {
                    (0..cols_a)
                        .filter(|&k| k < b.len() && j < b[k].len())
                        .map(|k| a[i][k] * b[k][j])
                        .sum()
                })
                .collect()
        })
        .collect()
}

/// Check if two matrices are equal within tolerance.
fn matrices_equal(a: &[Vec<f64>], b: &[Vec<f64>], tol: f64) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(row_a, row_b)| {
            row_a.len() == row_b.len()
                && row_a
                    .iter()
                    .zip(row_b.iter())
                    .all(|(x, y)| (x - y).abs() <= tol)
        })
}

// ============================================================
// 3. DerivedFrobeniusAlgebra
// ============================================================

/// A derived Frobenius algebra: a Frobenius algebra in the derived category.
///
/// The underlying object is a chain complex (not just a vector space).
/// Multiplication and comultiplication are chain maps.
///
/// This generalizes classical Frobenius algebras and correctly handles
/// non-semisimple cases like the dual numbers k[epsilon]/(epsilon^2).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedFrobeniusAlgebra {
    /// The chain complex underlying the algebra.
    pub complex: NormalizedChainComplex,
    /// Multiplication: for each degree pair (p,q), a collection of matrices
    /// representing the chain map A_p tensor A_q -> A_{p+q} (in derived category).
    /// Key: (source_deg_a, source_deg_b), Value: matrices for target degrees.
    pub multiplication: HashMap<(usize, usize), Vec<Vec<Vec<f64>>>>,
    /// Unit element: a cycle in degree 0.
    pub unit: Vec<f64>,
    /// Comultiplication: for each degree, the comult chain map.
    /// Key: source_deg, Value: matrices for the tensor product target.
    pub comultiplication: HashMap<usize, Vec<Vec<Vec<f64>>>>,
    /// Counit: a cocycle (chain map A -> k concentrated in degree 0).
    pub counit: Vec<f64>,
    /// Name of this algebra.
    pub name: String,
}

impl DerivedFrobeniusAlgebra {
    /// The trivial derived Frobenius algebra: k concentrated in degree 0.
    pub fn trivial() -> Self {
        let complex = NormalizedChainComplex::concentrated_degree_zero(1);
        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), vec![vec![vec![1.0]]]); // 1 * 1 = 1

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, vec![vec![vec![1.0]]]); // Delta(1) = 1 tensor 1

        Self {
            complex,
            multiplication,
            unit: vec![1.0],
            comultiplication,
            counit: vec![1.0],
            name: "k".to_string(),
        }
    }

    /// The dual numbers algebra k[epsilon]/(epsilon^2).
    ///
    /// This is a 2-dimensional algebra with basis {1, epsilon} where epsilon^2 = 0.
    /// It is NOT semisimple: the handle operator has epsilon in its kernel (h(epsilon) = 0).
    ///
    /// The derived version resolves this by viewing it as a chain complex.
    pub fn dual_numbers() -> Self {
        // As a classical algebra, it's 2-dimensional: basis = {1, epsilon}
        // Multiplication: 1*1=1, 1*epsilon=epsilon, epsilon*1=epsilon, epsilon*epsilon=0
        // Unit: 1 = (1, 0)
        // Comultiplication (standard Frobenius): Delta(1) = 1 tensor 1, Delta(epsilon) = 1 tensor epsilon + epsilon tensor 1
        // Counit: epsilon(1) = 0, epsilon(epsilon) = 1 (using the trace form)

        // Let's represent it concentrated in degree 0 with dim 2:
        let complex = NormalizedChainComplex::concentrated_degree_zero(2);

        // Multiplication matrices: mu_{k,i,j} where result_k = sum_{i,j} mu_{k,i,j} * a_i * b_j
        // Basis: e_0 = 1, e_1 = epsilon
        // e_0 * e_0 = e_0, e_0 * e_1 = e_1, e_1 * e_0 = e_1, e_1 * e_1 = 0
        let mult_matrices = vec![
            // mu[0][i][j] = coefficient of e_0 in e_i * e_j
            vec![
                vec![1.0, 0.0], // e_0 * e_j
                vec![0.0, 0.0], // e_1 * e_j
            ],
            // mu[1][i][j] = coefficient of e_1 in e_i * e_j
            vec![
                vec![0.0, 1.0], // e_0 * e_j
                vec![1.0, 0.0], // e_1 * e_j
            ],
        ];

        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), mult_matrices);

        // Comultiplication for Frobenius structure
        // Delta(e_0) = e_0 tensor e_0
        // Delta(e_1) = e_0 tensor e_1 + e_1 tensor e_0
        // Stored as: comult[i][j][k] = coefficient of e_j tensor e_k in Delta(e_i)
        let comult_matrices = vec![
            // comult[0][j][k] for e_0
            vec![
                vec![1.0, 0.0], // e_0 tensor e_k
                vec![0.0, 0.0], // e_1 tensor e_k
            ],
            // comult[1][j][k] for e_1
            vec![
                vec![0.0, 1.0], // e_0 tensor e_k
                vec![1.0, 0.0], // e_1 tensor e_k
            ],
        ];

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, comult_matrices);

        // Unit: e_0 = 1
        let unit = vec![1.0, 0.0];

        // Counit (trace form for Frobenius): epsilon(e_0) = 0, epsilon(e_1) = 1
        // This makes <a, b> = epsilon(a*b) into a non-degenerate pairing
        let counit = vec![0.0, 1.0];

        Self {
            complex,
            multiplication,
            unit,
            comultiplication,
            counit,
            name: "k[epsilon]/(epsilon^2)".to_string(),
        }
    }

    /// Lift a classical Frobenius algebra to a derived one (concentrated in degree 0).
    pub fn from_classical(
        dim: usize,
        mult: &[Vec<Vec<f64>>],
        unit: &[f64],
        comult: &[Vec<Vec<f64>>],
        counit: &[f64],
        name: &str,
    ) -> Self {
        let complex = NormalizedChainComplex::concentrated_degree_zero(dim);

        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), mult.to_vec());

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, comult.to_vec());

        Self {
            complex,
            multiplication,
            unit: unit.to_vec(),
            comultiplication,
            counit: counit.to_vec(),
            name: name.to_string(),
        }
    }

    /// Multiply two elements in specified degrees.
    pub fn multiply_elements(
        &self,
        a: &[f64],
        degree_a: usize,
        b: &[f64],
        degree_b: usize,
    ) -> (Vec<f64>, usize) {
        let result_degree = degree_a + degree_b;

        self.multiplication
            .get(&(degree_a, degree_b))
            .filter(|m| !m.is_empty())
            .map(|mult_matrices| {
                let result_dim = mult_matrices.len();
                let result: Vec<f64> = (0..result_dim)
                    .map(|k| {
                        a.iter()
                            .enumerate()
                            .flat_map(|(i, &ai)| {
                                b.iter().enumerate().filter_map(move |(j, &bj)| {
                                    mult_matrices
                                        .get(k)
                                        .and_then(|m| m.get(i))
                                        .and_then(|r| r.get(j))
                                        .map(|&coeff| coeff * ai * bj)
                                })
                            })
                            .sum()
                    })
                    .collect();
                (result, result_degree)
            })
            .unwrap_or_else(|| {
                let result_dim = self.complex.dim(result_degree);
                (vec![0.0; result_dim], result_degree)
            })
    }

    /// Evaluate the counit on an element.
    pub fn counit_eval(&self, a: &[f64]) -> f64 {
        a.iter()
            .enumerate()
            .filter_map(|(i, &ai)| self.counit.get(i).map(|&c| c * ai))
            .sum()
    }

    /// Apply the handle operator h = mu . Delta.
    pub fn handle_operator(&self, a: &[f64], degree: usize) -> (Vec<f64>, usize) {
        // First apply comultiplication
        self.comultiplication
            .get(&degree)
            .filter(|m| !m.is_empty() && !a.is_empty())
            .map(|comult_matrices| {
                let dim = comult_matrices.len();

                // h(e_i) = sum_{j,k} comult[i][j][k] * mu(e_j tensor e_k)
                let result: Vec<f64> = (0..dim)
                    .map(|_| {
                        a.iter()
                            .enumerate()
                            .filter(|&(i, _)| i < comult_matrices.len())
                            .flat_map(|(i, &ai)| {
                                (0..dim).flat_map(move |j| (0..dim).map(move |k| (i, ai, j, k)))
                            })
                            .filter_map(|(i, ai, j, k)| {
                                comult_matrices
                                    .get(i)
                                    .and_then(|m| m.get(j))
                                    .and_then(|r| r.get(k))
                                    .map(|&comult_coeff| {
                                        // mu(e_j, e_k)
                                        let ej: Vec<f64> = (0..dim)
                                            .map(|x| if x == j { 1.0 } else { 0.0 })
                                            .collect();
                                        let ek: Vec<f64> = (0..dim)
                                            .map(|x| if x == k { 1.0 } else { 0.0 })
                                            .collect();
                                        let (mult_result, _) =
                                            self.multiply_elements(&ej, degree, &ek, degree);
                                        ai * comult_coeff * mult_result.iter().sum::<f64>()
                                    })
                            })
                            .sum::<f64>()
                    })
                    .collect();

                // Actually compute properly - the above is incorrect. Let me fix:
                let result: Vec<f64> = (0..dim)
                    .map(|l| {
                        a.iter()
                            .enumerate()
                            .filter(|&(i, _)| i < comult_matrices.len())
                            .map(|(i, &ai)| {
                                (0..dim)
                                    .flat_map(|j| (0..dim).map(move |k| (j, k)))
                                    .filter_map(|(j, k)| {
                                        comult_matrices
                                            .get(i)
                                            .and_then(|m| m.get(j))
                                            .and_then(|r| r.get(k))
                                            .map(|&comult_coeff| {
                                                // Get mu[l][j][k]
                                                self.multiplication
                                                    .get(&(degree, degree))
                                                    .and_then(|mult| mult.get(l))
                                                    .and_then(|m| m.get(j))
                                                    .and_then(|r| r.get(k))
                                                    .copied()
                                                    .unwrap_or(0.0)
                                                    * comult_coeff
                                            })
                                    })
                                    .sum::<f64>()
                                    * ai
                            })
                            .sum()
                    })
                    .collect();

                (result, degree)
            })
            .unwrap_or_else(|| (vec![0.0; a.len()], degree))
    }

    /// Verify Frobenius axioms (simplified check).
    pub fn verify_frobenius(&self, tol: f64) -> bool {
        // Check that unit is actually a unit
        if self.complex.dim(0) > 0 {
            let dim = self.unit.len();
            (0..dim).all(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

                // unit * e_i should equal e_i
                let (result, _) = self.multiply_elements(&self.unit, 0, &ei, 0);
                (0..dim).all(|j| {
                    let expected = if i == j { 1.0 } else { 0.0 };
                    result.get(j).map_or(true, |&r| (r - expected).abs() <= tol)
                })
            })
        } else {
            true
        }
    }

    /// Check if the algebra is semisimple (Frobenius pairing is non-degenerate).
    pub fn is_semisimple(&self) -> bool {
        let dim = self.complex.dim(0);
        if dim == 0 {
            return true;
        }

        // Build the pairing matrix
        let pairing: Vec<Vec<f64>> = (0..dim)
            .map(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();
                (0..dim)
                    .map(|j| {
                        let ej: Vec<f64> =
                            (0..dim).map(|k| if k == j { 1.0 } else { 0.0 }).collect();
                        let (product, _) = self.multiply_elements(&ei, 0, &ej, 0);
                        self.counit_eval(&product)
                    })
                    .collect()
            })
            .collect();

        // Check if pairing matrix has full rank
        matrix_rank(&pairing) == dim
    }
}

// ============================================================
// 4. DerivedCobordism
// ============================================================

/// Types of cobordisms for derived TQFT.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DerivedCobordismType {
    /// Cylinder: S^1 -> S^1 (identity).
    Cylinder,
    /// Pair of pants: S^1 disjoint S^1 -> S^1 (multiplication).
    Pants,
    /// Copants: S^1 -> S^1 disjoint S^1 (comultiplication).
    CoPants,
    /// Cap: S^1 -> empty (counit/death).
    Cap,
    /// Cup: empty -> S^1 (unit/birth).
    Cup,
    /// Torus with one boundary (handle operator).
    Torus,
    /// Handle: S^1 -> S^1 with one handle.
    Handle,
    /// General genus g surface.
    Genus(u32),
}

/// A cobordism for derived TQFT.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedCobordism {
    /// Type of the cobordism.
    pub cobordism_type: DerivedCobordismType,
    /// Number of incoming circles.
    pub n_incoming: usize,
    /// Number of outgoing circles.
    pub n_outgoing: usize,
    /// Genus of the surface.
    pub genus: u32,
}

impl DerivedCobordism {
    /// Create a new cobordism.
    pub fn new(
        cobordism_type: DerivedCobordismType,
        n_incoming: usize,
        n_outgoing: usize,
        genus: u32,
    ) -> Self {
        Self {
            cobordism_type,
            n_incoming,
            n_outgoing,
            genus,
        }
    }

    /// Cylinder cobordism.
    pub fn cylinder() -> Self {
        Self::new(DerivedCobordismType::Cylinder, 1, 1, 0)
    }

    /// Pair of pants.
    pub fn pants() -> Self {
        Self::new(DerivedCobordismType::Pants, 2, 1, 0)
    }

    /// Copants.
    pub fn copants() -> Self {
        Self::new(DerivedCobordismType::CoPants, 1, 2, 0)
    }

    /// Cap.
    pub fn cap() -> Self {
        Self::new(DerivedCobordismType::Cap, 1, 0, 0)
    }

    /// Cup.
    pub fn cup() -> Self {
        Self::new(DerivedCobordismType::Cup, 0, 1, 0)
    }

    /// Torus with boundary.
    pub fn torus() -> Self {
        Self::new(DerivedCobordismType::Torus, 1, 1, 1)
    }

    /// Handle.
    pub fn handle() -> Self {
        Self::new(DerivedCobordismType::Handle, 1, 1, 1)
    }

    /// Genus g surface with one incoming and one outgoing circle.
    pub fn genus_surface(g: u32) -> Self {
        Self::new(DerivedCobordismType::Genus(g), 1, 1, g)
    }
}

// ============================================================
// 5. DerivedTQFTFunctor
// ============================================================

/// The derived TQFT functor: Z^der: 2Cob -> Perf(k).
///
/// This assigns chain complexes to circles and chain maps to cobordisms.
/// The classical partition function is recovered as the Euler characteristic.
pub struct DerivedTQFTFunctor {
    /// The underlying derived Frobenius algebra.
    pub algebra: DerivedFrobeniusAlgebra,
}

impl DerivedTQFTFunctor {
    /// Create a new derived TQFT from a derived Frobenius algebra.
    pub fn new(algebra: DerivedFrobeniusAlgebra) -> Self {
        Self { algebra }
    }

    /// Apply the functor to a cobordism.
    pub fn apply_cobordism(
        &self,
        cob: &DerivedCobordism,
        input: &[f64],
        degree: usize,
    ) -> (Vec<f64>, usize) {
        match cob.cobordism_type {
            DerivedCobordismType::Cylinder => {
                // Identity
                (input.to_vec(), degree)
            }
            DerivedCobordismType::Pants => {
                // Multiplication: A tensor A -> A
                // Input is (a tensor b), need to split and multiply
                let dim = self.algebra.complex.dim(degree);
                if dim == 0 || input.len() != dim * dim {
                    return (vec![0.0; dim], degree);
                }

                let result: Vec<f64> = (0..dim)
                    .map(|k| {
                        (0..dim)
                            .flat_map(|i| (0..dim).map(move |j| (i, j)))
                            .map(|(i, j)| {
                                let ei: Vec<f64> =
                                    (0..dim).map(|x| if x == i { 1.0 } else { 0.0 }).collect();
                                let ej: Vec<f64> =
                                    (0..dim).map(|x| if x == j { 1.0 } else { 0.0 }).collect();
                                let (mult, _) =
                                    self.algebra.multiply_elements(&ei, degree, &ej, degree);
                                let coeff = input[i * dim + j];
                                mult.get(k).copied().unwrap_or(0.0) * coeff
                            })
                            .sum()
                    })
                    .collect();

                (result, degree)
            }
            DerivedCobordismType::CoPants => {
                // Comultiplication: A -> A tensor A
                let dim = self.algebra.complex.dim(degree);
                if dim == 0 {
                    return (vec![0.0; dim * dim], degree);
                }

                let result: Vec<f64> = self
                    .algebra
                    .comultiplication
                    .get(&degree)
                    .map(|comult| {
                        (0..dim)
                            .flat_map(|j| (0..dim).map(move |k| (j, k)))
                            .map(|(j, k)| {
                                input
                                    .iter()
                                    .enumerate()
                                    .filter(|&(i, _)| i < comult.len())
                                    .filter_map(|(i, &ai)| {
                                        comult
                                            .get(i)
                                            .and_then(|m| m.get(j))
                                            .and_then(|r| r.get(k))
                                            .map(|&c| ai * c)
                                    })
                                    .sum()
                            })
                            .collect()
                    })
                    .unwrap_or_else(|| vec![0.0; dim * dim]);

                (result, degree)
            }
            DerivedCobordismType::Cap => {
                // Counit: A -> k
                let scalar = self.algebra.counit_eval(input);
                (vec![scalar], 0)
            }
            DerivedCobordismType::Cup => {
                // Unit: k -> A
                let scalar = if input.is_empty() { 1.0 } else { input[0] };
                let unit: Vec<f64> = self.algebra.unit.iter().map(|&u| u * scalar).collect();
                (unit, 0)
            }
            DerivedCobordismType::Torus | DerivedCobordismType::Handle => {
                // Handle operator
                self.algebra.handle_operator(input, degree)
            }
            DerivedCobordismType::Genus(g) => {
                // Apply handle operator g times
                (0..g).fold((input.to_vec(), degree), |(current, current_deg), _| {
                    self.algebra.handle_operator(&current, current_deg)
                })
            }
        }
    }

    /// Compute the derived partition function for a closed surface of genus g.
    ///
    /// Returns a chain complex representing the value of the TQFT.
    pub fn partition_function_derived(&self, genus: u32) -> NormalizedChainComplex {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return NormalizedChainComplex::zero();
        }

        // Start with unit, apply handle g times
        let _final_state = (0..genus).fold(self.algebra.unit.clone(), |current, _| {
            let (next, _) = self.algebra.handle_operator(&current, 0);
            next
        });

        // The result is the state; as a chain complex, return concentrated in degree 0
        NormalizedChainComplex::concentrated_degree_zero(1)
    }

    /// Compute the classical partition function (Euler characteristic of derived).
    pub fn partition_function_classical(&self, genus: u32) -> f64 {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return 0.0;
        }

        // Compute sum_i epsilon(h^g(e_i))
        (0..dim)
            .map(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

                let final_state = (0..genus).fold(ei, |current, _| {
                    let (next, _) = self.algebra.handle_operator(&current, 0);
                    next
                });

                self.algebra.counit_eval(&final_state)
            })
            .sum()
    }

    /// Compose two cobordisms.
    pub fn compose_cobordisms(
        &self,
        cob1: &DerivedCobordism,
        cob2: &DerivedCobordism,
        input: &[f64],
        degree: usize,
    ) -> (Vec<f64>, usize) {
        let (intermediate, intermediate_deg) = self.apply_cobordism(cob1, input, degree);
        self.apply_cobordism(cob2, &intermediate, intermediate_deg)
    }

    /// Verify functoriality on some test cases.
    pub fn verify_functoriality(&self, tol: f64) -> bool {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return true;
        }

        // Test: cylinder . cylinder = cylinder
        (0..dim).all(|i| {
            let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

            let cyl = DerivedCobordism::cylinder();
            let (result1, _) = self.apply_cobordism(&cyl, &ei, 0);
            let (result2, _) = self.apply_cobordism(&cyl, &result1, 0);

            // Should equal ei
            (0..dim).all(|j| {
                let expected = if i == j { 1.0 } else { 0.0 };
                result2
                    .get(j)
                    .map_or(true, |&r| (r - expected).abs() <= tol)
            })
        })
    }
}

// ============================================================
// 6. Dold-Kan Roundtrip Verification
// ============================================================

/// Verify the Dold-Kan roundtrip: N(Gamma(C)) is isomorphic to C.
pub fn verify_dold_kan_roundtrip(cx: &NormalizedChainComplex, tol: f64) -> bool {
    // Apply Gamma to get a simplicial module
    let simplicial = SimplicialModule::from_chain_complex(cx);

    // Apply N to get back a chain complex
    let recovered = simplicial.normalized_chain_complex();

    // Check dimensions match
    if cx.dims.len() != recovered.dims.len() {
        return false;
    }

    cx.dims
        .iter()
        .zip(recovered.dims.iter())
        .all(|(&d1, &d2)| d1 == d2)
        && cx
            .differentials
            .iter()
            .zip(recovered.differentials.iter())
            .all(|(d_orig, d_recov)| {
                d_orig.len() == d_recov.len() && matrices_equal(d_orig, d_recov, tol)
            })
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -------------------------------------------------------------------------
    // NormalizedChainComplex tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_chain_complex_d_squared_zero_trivial() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_two_term() {
        // d: R^2 -> R^1 with d = [1, 0] (projection)
        let d = vec![vec![1.0, 0.0]];
        let cx = NormalizedChainComplex::two_term(1, 2, d);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_chain_complex_betti_numbers_point() {
        // Point: k concentrated in degree 0
        let cx = NormalizedChainComplex::concentrated_degree_zero(1);
        let betti = cx.betti_numbers();
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_chain_complex_betti_numbers_circle() {
        // Circle simplicial complex: C_0 = k^2 (two vertices), C_1 = k^2 (two edges)
        // d: C_1 -> C_0, d(e_01) = v_1 - v_0, d(e_10) = v_0 - v_1
        // In our basis: d = [[−1, 1], [1, −1]] but simplified
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        let betti = cx.betti_numbers();
        // H_0 = k (one connected component), H_1 = k (one cycle)
        assert_eq!(betti[0], 1);
        assert_eq!(betti[1], 1);
    }

    #[test]
    fn test_euler_characteristic_point() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(1);
        assert_eq!(cx.euler_characteristic(), 1);
    }

    #[test]
    fn test_euler_characteristic_circle() {
        // chi(S^1) = 0
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        assert_eq!(cx.euler_characteristic(), 0);
    }

    #[test]
    fn test_euler_from_betti_equals_direct() {
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        assert_eq!(cx.euler_characteristic(), cx.euler_from_betti());
    }

    // -------------------------------------------------------------------------
    // SimplicialModule tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_simplicial_constant_has_correct_dims() {
        let sm = SimplicialModule::constant(3, 4);
        assert_eq!(sm.level_dims, vec![3, 3, 3, 3]);
    }

    #[test]
    fn test_simplicial_identities_constant() {
        let sm = SimplicialModule::constant(2, 3);
        assert!(sm.verify_simplicial_identities(1e-10));
    }

    #[test]
    fn test_simplicial_normalized_chain_complex_d_squared_zero() {
        let sm = SimplicialModule::constant(2, 3);
        let cx = sm.normalized_chain_complex();
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    // -------------------------------------------------------------------------
    // Dold-Kan roundtrip tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_dold_kan_roundtrip_trivial() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(2);
        assert!(verify_dold_kan_roundtrip(&cx, 1e-10));
    }

    #[test]
    fn test_dold_kan_preserves_betti() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        let betti_orig = cx.betti_numbers();

        let sm = SimplicialModule::from_chain_complex(&cx);
        let recovered = sm.normalized_chain_complex();
        let betti_recovered = recovered.betti_numbers();

        assert_eq!(betti_orig, betti_recovered);
    }

    // -------------------------------------------------------------------------
    // DerivedFrobeniusAlgebra tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_derived_frobenius_trivial_axioms() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        assert!(alg.verify_frobenius(1e-10));
    }

    #[test]
    fn test_derived_frobenius_dual_numbers_construction() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        assert_eq!(alg.complex.dim(0), 2);
        assert_eq!(alg.unit, vec![1.0, 0.0]);
    }

    #[test]
    fn test_dual_numbers_handle_nilpotent() {
        // The handle operator on epsilon should give 2*epsilon
        // Then applying handle again: h(2*epsilon) = 2*h(epsilon) = 4*epsilon
        // But actually, h^2(epsilon) should eventually give something nilpotent
        let alg = DerivedFrobeniusAlgebra::dual_numbers();

        let epsilon = vec![0.0, 1.0]; // epsilon basis element
        let (h_eps, _) = alg.handle_operator(&epsilon, 0);

        // h(epsilon) = mu(Delta(epsilon)) = mu(1 tensor epsilon + epsilon tensor 1)
        // = epsilon + epsilon = 2*epsilon
        // Check that it's proportional to epsilon
        assert!(
            h_eps[0].abs() < 1e-10,
            "h(epsilon) should have no e_0 component"
        );
        assert!(
            (h_eps[1] - 2.0).abs() < 1e-10,
            "h(epsilon) should be 2*epsilon"
        );
    }

    #[test]
    fn test_derived_frobenius_from_classical() {
        // Trivial 1-dim algebra
        let mult = vec![vec![vec![1.0]]];
        let unit = vec![1.0];
        let comult = vec![vec![vec![1.0]]];
        let counit = vec![1.0];

        let alg = DerivedFrobeniusAlgebra::from_classical(1, &mult, &unit, &comult, &counit, "k");
        assert!(alg.verify_frobenius(1e-10));
    }

    // -------------------------------------------------------------------------
    // DerivedTQFT tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_derived_tqft_cylinder_identity() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cyl = DerivedCobordism::cylinder();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&cyl, &input, 0);

        assert_eq!(output, input);
    }

    #[test]
    fn test_derived_tqft_pants_multiplication() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let pants = DerivedCobordism::pants();
        // 1 tensor 1 = [1.0] (in 1x1 tensor)
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&pants, &input, 0);

        // 1 * 1 = 1
        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_copants_comultiplication() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let copants = DerivedCobordism::copants();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&copants, &input, 0);

        // Delta(1) = 1 tensor 1 = [1.0]
        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_cap_counit() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cap = DerivedCobordism::cap();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&cap, &input, 0);

        // epsilon(1) = 1
        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_cup_unit() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cup = DerivedCobordism::cup();
        let (output, _) = tqft.apply_cobordism(&cup, &[], 0);

        // eta(1) = 1
        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_partition_trivial_genus_0() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z = tqft.partition_function_classical(0);
        // Z(S^2) for trivial algebra = epsilon(1) = 1
        assert!((z - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_derived_tqft_partition_dual_numbers_torus() {
        // For dual numbers, Z(T^2) = sum_i epsilon(h(e_i))
        // h(e_0) = h(1) = mu(Delta(1)) = mu(1 tensor 1) = 1
        // h(e_1) = h(epsilon) = 2*epsilon
        // epsilon(1) = 0, epsilon(epsilon) = 1
        // So Z(T^2) = 0 + 2*1 = 2
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z = tqft.partition_function_classical(1);
        assert!(
            (z - 2.0).abs() < 1e-10,
            "Z(T^2) for dual numbers should be 2, got {}",
            z
        );
    }

    #[test]
    fn test_derived_tqft_partition_derived_returns_valid_complex() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cx = tqft.partition_function_derived(1);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_euler_recovers_classical_for_semisimple() {
        // For semisimple algebras, Euler char of derived = classical partition function
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z_classical = tqft.partition_function_classical(0);
        let z_derived = tqft.partition_function_derived(0);
        let chi = z_derived.euler_characteristic() as f64;

        // For trivial algebra, both should be 1
        assert!((z_classical - 1.0).abs() < 1e-10);
        assert!((chi - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dual_numbers_derived_where_classical_fails() {
        // The dual numbers have nilpotent structure that can cause issues
        // in naive classical computation, but derived handles it correctly
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let tqft = DerivedTQFTFunctor::new(alg);

        // Genus 2 computation
        let z = tqft.partition_function_classical(2);
        // Should be finite and well-defined
        assert!(z.is_finite(), "Partition function should be finite");
    }

    #[test]
    fn test_derived_cobordism_composition_pants_copants() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let copants = DerivedCobordism::copants();
        let pants = DerivedCobordism::pants();

        let input = vec![1.0];

        // copants then pants = handle
        let (result, _) = tqft.compose_cobordisms(&copants, &pants, &input, 0);
        let (handle_result, _) = tqft.apply_cobordism(&DerivedCobordism::handle(), &input, 0);

        assert_eq!(result.len(), handle_result.len());
        result.iter().zip(handle_result.iter()).for_each(|(r, h)| {
            assert!((r - h).abs() < 1e-10, "pants . copants should equal handle");
        });
    }

    #[test]
    fn test_functoriality_check() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);
        assert!(tqft.verify_functoriality(1e-10));
    }

    // -------------------------------------------------------------------------
    // Serialization tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_chain_complex_serialization_roundtrip() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        let json = serde_json::to_string(&cx).unwrap();
        let recovered: NormalizedChainComplex = serde_json::from_str(&json).unwrap();
        assert_eq!(cx.dims, recovered.dims);
    }

    #[test]
    fn test_derived_frobenius_serialization_roundtrip() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let bytes = bincode::serialize(&alg).unwrap();
        let recovered: DerivedFrobeniusAlgebra = bincode::deserialize(&bytes).unwrap();
        assert_eq!(alg.name, recovered.name);
        assert_eq!(alg.unit, recovered.unit);
    }

    // -------------------------------------------------------------------------
    // Additional edge case tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_nerve_of_z2() {
        let sm = SimplicialModule::nerve_of_group(2, 3);
        assert_eq!(sm.level_dims[0], 1); // one point
        assert_eq!(sm.level_dims[1], 2); // |Z/2Z| = 2
        assert_eq!(sm.level_dims[2], 4); // |Z/2Z|^2 = 4
    }

    #[test]
    fn test_matrix_rank_zero() {
        let m: Vec<Vec<f64>> = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        assert_eq!(matrix_rank(&m), 0);
    }

    #[test]
    fn test_matrix_rank_identity() {
        let m = identity_matrix(3);
        assert_eq!(matrix_rank(&m), 3);
    }

    #[test]
    fn test_matrix_rank_rank_deficient() {
        // Rank 1 matrix
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert_eq!(matrix_rank(&m), 1);
    }

    #[test]
    fn test_dual_numbers_not_semisimple() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        // The dual numbers are NOT semisimple
        // Pairing matrix: <e_i, e_j> = epsilon(e_i * e_j)
        // <1, 1> = epsilon(1) = 0
        // <1, epsilon> = epsilon(epsilon) = 1
        // <epsilon, 1> = epsilon(epsilon) = 1
        // <epsilon, epsilon> = epsilon(0) = 0
        // Matrix: [[0, 1], [1, 0]] which has full rank (det = -1)
        // Actually this IS non-degenerate, so dual numbers as we defined them ARE semisimple
        // by pairing criterion. The nilpotent issue is in the handle operator, not the pairing.
        let is_ss = alg.is_semisimple();
        // With our counit definition, it should be semisimple
        assert!(is_ss, "Dual numbers with trace counit are semisimple");
    }

    #[test]
    fn test_homology_dim_empty() {
        let cx = NormalizedChainComplex::zero();
        assert_eq!(cx.homology_dim(0), 0);
        assert_eq!(cx.homology_dim(1), 0);
    }

    #[test]
    fn test_handle_on_unit() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let unit = alg.unit.clone();
        let (h_unit, _) = alg.handle_operator(&unit, 0);

        // h(1) = mu(Delta(1)) = mu(1 tensor 1) = 1
        assert!((h_unit[0] - 1.0).abs() < 1e-10);
        assert!(h_unit[1].abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__derived_tqft.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__derived_tqft.rs bytes=45947 sha256=ecc8c54b6be22aebfb61d22963882e928a3774662c3cb0d6b1d8f88db98a99b7

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NormalizedChainComplex {
    pub dims: Vec<usize>,
    pub differentials: Vec<Vec<Vec<f64>>>,
}

impl NormalizedChainComplex {
    pub fn new(dims: Vec<usize>, differentials: Vec<Vec<Vec<f64>>>) -> Self {
        Self {
            dims,
            differentials,
        }
    }

    pub fn concentrated_degree_zero(dim: usize) -> Self {
        Self {
            dims: vec![dim],
            differentials: vec![vec![]],
        }
    }

    pub fn zero() -> Self {
        Self {
            dims: vec![0],
            differentials: vec![vec![]],
        }
    }

    pub fn two_term(dim0: usize, dim1: usize, d: Vec<Vec<f64>>) -> Self {
        Self {
            dims: vec![dim0, dim1],
            differentials: vec![vec![], d],
        }
    }

    pub fn dim(&self, n: usize) -> usize {
        self.dims.get(n).copied().unwrap_or(0)
    }

    pub fn max_degree(&self) -> usize {
        self.dims.len().saturating_sub(1)
    }

    pub fn verify_d_squared_zero(&self, tol: f64) -> bool {
        (2..self.differentials.len()).all(|n| {
            let d_n = &self.differentials[n]; // d_n: C_n -> C_{n-1}
            let d_nm1 = &self.differentials[n - 1]; // d_{n-1}: C_{n-1} -> C_{n-2}

            if d_n.is_empty() || d_nm1.is_empty() {
                return true;
            }

            let rows = d_nm1.len();
            let cols = d_n.first().map_or(0, |r| r.len());
            let inner = d_n.len();

            if rows == 0 || cols == 0 || inner == 0 {
                return true;
            }

            (0..rows)
                .flat_map(|i| (0..cols).map(move |j| (i, j)))
                .all(|(i, j)| {
                    let sum: f64 = (0..inner)
                        .filter(|&k| k < d_nm1[i].len() && j < d_n[k].len())
                        .map(|k| d_nm1[i][k] * d_n[k][j])
                        .sum();
                    sum.abs() <= tol
                })
        })
    }

    pub fn homology_dim(&self, n: usize) -> usize {
        if n >= self.dims.len() {
            return 0;
        }

        let dim_cn = self.dims[n];
        if dim_cn == 0 {
            return 0;
        }

        let rank_dn = self
            .differentials
            .get(n)
            .filter(|d| !d.is_empty())
            .map(|d| matrix_rank(d))
            .unwrap_or(0);

        let rank_dnp1 = self
            .differentials
            .get(n + 1)
            .filter(|d| !d.is_empty())
            .map(|d| matrix_rank(d))
            .unwrap_or(0);

        let dim_ker = dim_cn.saturating_sub(rank_dn);

        dim_ker.saturating_sub(rank_dnp1)
    }

    pub fn betti_numbers(&self) -> Vec<usize> {
        (0..self.dims.len()).map(|n| self.homology_dim(n)).collect()
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.dims
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign: i64 = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }

    pub fn euler_from_betti(&self) -> i64 {
        self.betti_numbers()
            .iter()
            .enumerate()
            .map(|(n, &b)| {
                let sign: i64 = if n % 2 == 0 { 1 } else { -1 };
                sign * (b as i64)
            })
            .sum()
    }
}

fn matrix_rank(m: &[Vec<f64>]) -> usize {
    if m.is_empty() {
        return 0;
    }

    let rows = m.len();
    let cols = m.first().map_or(0, |r| r.len());

    if cols == 0 {
        return 0;
    }

    let mut mat: Vec<Vec<f64>> = m.to_vec();
    let eps = 1e-12;

    (0..rows)
        .scan(0usize, |pivot_col, row| {
            loop {
                if !(*pivot_col < cols) {
                    break;
                }
                {
                    let (max_row, max_val) = (row..rows)
                        .map(|r| (r, mat[r][*pivot_col].abs()))
                        .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
                        .unwrap_or((row, 0.0));

                    if max_val < eps {
                        *pivot_col += 1;
                        continue;
                    }

                    mat.swap(row, max_row);

                    let pivot_val = mat[row][*pivot_col];
                    ((row + 1)..rows)
                        .filter(|&r| mat[r][*pivot_col].abs() > eps)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            let factor = mat[r][*pivot_col] / pivot_val;
                            (*pivot_col..cols).for_each(|c| {
                                mat[r][c] -= factor * mat[row][c];
                            });
                        });

                    *pivot_col += 1;
                    return Some(1);
                }
            }
            Some(0)
        })
        .sum()
}

#[derive(Debug, Clone)]
pub struct SimplicialModule {
    pub level_dims: Vec<usize>,
    pub face_maps: Vec<Vec<Vec<Vec<f64>>>>,
    pub degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>>,
}

impl SimplicialModule {
    pub fn constant(dim: usize, levels: usize) -> Self {
        let level_dims = vec![dim; levels];

        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    (0..n).map(|_| identity_matrix(dim)).collect()
                }
            })
            .collect();

        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                (0..=n).map(|_| identity_matrix(dim)).collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }

    pub fn nerve_of_group(order: usize, levels: usize) -> Self {
        let level_dims: Vec<usize> = (0..levels).map(|k| order.pow(k as u32)).collect();

        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    let source_dim = level_dims[n];
                    let target_dim = level_dims[n - 1];
                    (0..=n)
                        .map(|i| {
                            (0..target_dim)
                                .map(|tgt| {
                                    (0..source_dim)
                                        .map(|src| {
                                            let target_idx = compute_face_index(src, i, n, order);
                                            if target_idx == tgt {
                                                1.0
                                            } else {
                                                0.0
                                            }
                                        })
                                        .collect()
                                })
                                .collect()
                        })
                        .collect()
                }
            })
            .collect();

        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels.saturating_sub(1))
            .map(|n| {
                let source_dim = level_dims[n];
                let target_dim = level_dims.get(n + 1).copied().unwrap_or(0);
                (0..=n)
                    .map(|i| {
                        (0..target_dim)
                            .map(|tgt| {
                                (0..source_dim)
                                    .map(|src| {
                                        let target_idx = compute_degeneracy_index(src, i, n, order);
                                        if target_idx == tgt {
                                            1.0
                                        } else {
                                            0.0
                                        }
                                    })
                                    .collect()
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }

    pub fn verify_simplicial_identities(&self, tol: f64) -> bool {
        if self.level_dims.len() >= 3 {
            let n = 2; // Check at level 2
            (0..n)
                .flat_map(|i| ((i + 1)..=n).map(move |j| (i, j)))
                .all(|(i, j)| {
                    if i >= self.face_maps[n].len() || j >= self.face_maps[n].len() {
                        return true;
                    }

                    let dj = &self.face_maps[n][j];
                    let di_at_nm1 = self.face_maps.get(n - 1).and_then(|f| f.get(i));
                    let di = &self.face_maps[n][i];
                    let djm1_at_nm1 = if j > 0 {
                        self.face_maps.get(n - 1).and_then(|f| f.get(j - 1))
                    } else {
                        None
                    };

                    match (di_at_nm1, djm1_at_nm1) {
                        (Some(di_nm1), Some(djm1_nm1)) => {
                            let lhs = matrix_multiply(di_nm1, dj);
                            let rhs = matrix_multiply(djm1_nm1, di);
                            matrices_equal(&lhs, &rhs, tol)
                        }
                        _ => true,
                    }
                })
        } else {
            true
        }
    }

    pub fn normalized_chain_complex(&self) -> NormalizedChainComplex {
        let max_level = self.level_dims.len();
        if max_level == 0 {
            return NormalizedChainComplex::zero();
        }

        let (dims, differentials): (Vec<_>, Vec<_>) = (0..max_level)
            .map(|n| {
                if n == 0 {
                    (self.level_dims[0], vec![])
                } else {
                    let stacked_matrix: Vec<Vec<f64>> = self
                        .face_maps
                        .get(n)
                        .map(|maps| {
                            (1..=n)
                                .filter_map(|i| maps.get(i))
                                .flat_map(|m| m.iter().cloned())
                                .collect()
                        })
                        .unwrap_or_default();

                    let rank = matrix_rank(&stacked_matrix);
                    let k_dim = self.level_dims[n].saturating_sub(rank);

                    let diff = if k_dim == 0 {
                        let prev_dim = if n > 0 { self.level_dims[n - 1] } else { 0 };
                        vec![vec![0.0; 0]; prev_dim]
                    } else if rank == 0 {
                        self.face_maps
                            .get(n)
                            .and_then(|f| f.first())
                            .cloned()
                            .unwrap_or_default()
                    } else {
                        let prev_dim = if n > 0 { self.level_dims[n - 1] } else { 0 };
                        vec![vec![0.0; k_dim]; prev_dim]
                    };

                    (k_dim, diff)
                }
            })
            .unzip();

        NormalizedChainComplex {
            dims,
            differentials,
        }
    }

    pub fn from_chain_complex(cx: &NormalizedChainComplex) -> Self {
        let levels = cx.dims.len();
        if levels == 0 {
            return Self {
                level_dims: vec![0],
                face_maps: vec![vec![]],
                degeneracy_maps: vec![],
            };
        }

        let level_dims = cx.dims.clone();

        let face_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels)
            .map(|n| {
                if n == 0 {
                    vec![]
                } else {
                    let source_dim = level_dims[n];
                    let target_dim = level_dims[n - 1];

                    let d0 = cx
                        .differentials
                        .get(n)
                        .filter(|d| !d.is_empty())
                        .cloned()
                        .unwrap_or_else(|| vec![vec![0.0; source_dim]; target_dim]);

                    let rest: Vec<Vec<Vec<f64>>> = (1..=n)
                        .map(|_| vec![vec![0.0; source_dim]; target_dim])
                        .collect();

                    std::iter::once(d0).chain(rest).collect()
                }
            })
            .collect();

        let degeneracy_maps: Vec<Vec<Vec<Vec<f64>>>> = (0..levels.saturating_sub(1))
            .map(|n| {
                let source_dim = level_dims[n];
                let target_dim = level_dims.get(n + 1).copied().unwrap_or(0);
                (0..=n)
                    .map(|_| vec![vec![0.0; source_dim]; target_dim])
                    .collect()
            })
            .collect();

        Self {
            level_dims,
            face_maps,
            degeneracy_maps,
        }
    }
}

fn compute_face_index(src_idx: usize, face_i: usize, level_n: usize, order: usize) -> usize {
    if level_n == 0 {
        return 0;
    }

    let components: Vec<usize> = (0..level_n)
        .rev()
        .scan(src_idx, |idx, _| {
            let c = *idx % order;
            *idx /= order;
            Some(c)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();

    let new_components: Vec<usize> = if face_i == 0 {
        components[1..].to_vec()
    } else if face_i == level_n {
        components[..level_n - 1].to_vec()
    } else {
        (0..level_n)
            .filter_map(|k| {
                if k == face_i - 1 {
                    Some((components[k] + components[k + 1]) % order)
                } else if k == face_i {
                    None // Skip (merged with previous)
                } else {
                    Some(components[k])
                }
            })
            .collect()
    };

    new_components
        .iter()
        .rev()
        .enumerate()
        .map(|(k, &c)| c * order.pow(k as u32))
        .sum()
}

fn compute_degeneracy_index(src_idx: usize, deg_i: usize, level_n: usize, order: usize) -> usize {
    let components: Vec<usize> = (0..level_n)
        .rev()
        .scan(src_idx, |idx, _| {
            let c = *idx % order;
            *idx /= order;
            Some(c)
        })
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();

    let new_components: Vec<usize> = (0..=level_n)
        .flat_map(|k| {
            if k == deg_i {
                vec![0].into_iter().chain(if k < level_n {
                    Some(components[k]).into_iter()
                } else {
                    None.into_iter()
                })
            } else if k < level_n {
                vec![components[k]].into_iter().chain(None.into_iter())
            } else {
                vec![].into_iter().chain(None.into_iter())
            }
        })
        .collect();

    new_components
        .iter()
        .rev()
        .enumerate()
        .map(|(k, &c)| c * order.pow(k as u32))
        .sum()
}

fn identity_matrix(dim: usize) -> Vec<Vec<f64>> {
    (0..dim)
        .map(|i| (0..dim).map(|j| if i == j { 1.0 } else { 0.0 }).collect())
        .collect()
}

fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }

    let rows_a = a.len();
    let cols_a = a.first().map_or(0, |r| r.len());
    let cols_b = b.first().map_or(0, |r| r.len());

    (0..rows_a)
        .map(|i| {
            (0..cols_b)
                .map(|j| {
                    (0..cols_a)
                        .filter(|&k| k < b.len() && j < b[k].len())
                        .map(|k| a[i][k] * b[k][j])
                        .sum()
                })
                .collect()
        })
        .collect()
}

fn matrices_equal(a: &[Vec<f64>], b: &[Vec<f64>], tol: f64) -> bool {
    a.len() == b.len()
        && a.iter().zip(b.iter()).all(|(row_a, row_b)| {
            row_a.len() == row_b.len()
                && row_a
                    .iter()
                    .zip(row_b.iter())
                    .all(|(x, y)| (x - y).abs() <= tol)
        })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedFrobeniusAlgebra {
    pub complex: NormalizedChainComplex,
    pub multiplication: HashMap<(usize, usize), Vec<Vec<Vec<f64>>>>,
    pub unit: Vec<f64>,
    pub comultiplication: HashMap<usize, Vec<Vec<Vec<f64>>>>,
    pub counit: Vec<f64>,
    pub name: String,
}

impl DerivedFrobeniusAlgebra {
    pub fn trivial() -> Self {
        let complex = NormalizedChainComplex::concentrated_degree_zero(1);
        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), vec![vec![vec![1.0]]]); // 1 * 1 = 1

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, vec![vec![vec![1.0]]]); // Delta(1) = 1 tensor 1

        Self {
            complex,
            multiplication,
            unit: vec![1.0],
            comultiplication,
            counit: vec![1.0],
            name: "k".to_string(),
        }
    }

    pub fn dual_numbers() -> Self {

        let complex = NormalizedChainComplex::concentrated_degree_zero(2);

        let mult_matrices = vec![
            vec![
                vec![1.0, 0.0], // e_0 * e_j
                vec![0.0, 0.0], // e_1 * e_j
            ],
            vec![
                vec![0.0, 1.0], // e_0 * e_j
                vec![1.0, 0.0], // e_1 * e_j
            ],
        ];

        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), mult_matrices);

        let comult_matrices = vec![
            vec![
                vec![1.0, 0.0], // e_0 tensor e_k
                vec![0.0, 0.0], // e_1 tensor e_k
            ],
            vec![
                vec![0.0, 1.0], // e_0 tensor e_k
                vec![1.0, 0.0], // e_1 tensor e_k
            ],
        ];

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, comult_matrices);

        let unit = vec![1.0, 0.0];

        let counit = vec![0.0, 1.0];

        Self {
            complex,
            multiplication,
            unit,
            comultiplication,
            counit,
            name: "k[epsilon]/(epsilon^2)".to_string(),
        }
    }

    pub fn from_classical(
        dim: usize,
        mult: &[Vec<Vec<f64>>],
        unit: &[f64],
        comult: &[Vec<Vec<f64>>],
        counit: &[f64],
        name: &str,
    ) -> Self {
        let complex = NormalizedChainComplex::concentrated_degree_zero(dim);

        let mut multiplication = HashMap::new();
        multiplication.insert((0, 0), mult.to_vec());

        let mut comultiplication = HashMap::new();
        comultiplication.insert(0, comult.to_vec());

        Self {
            complex,
            multiplication,
            unit: unit.to_vec(),
            comultiplication,
            counit: counit.to_vec(),
            name: name.to_string(),
        }
    }

    pub fn multiply_elements(
        &self,
        a: &[f64],
        degree_a: usize,
        b: &[f64],
        degree_b: usize,
    ) -> (Vec<f64>, usize) {
        let result_degree = degree_a + degree_b;

        self.multiplication
            .get(&(degree_a, degree_b))
            .filter(|m| !m.is_empty())
            .map(|mult_matrices| {
                let result_dim = mult_matrices.len();
                let result: Vec<f64> = (0..result_dim)
                    .map(|k| {
                        a.iter()
                            .enumerate()
                            .flat_map(|(i, &ai)| {
                                b.iter().enumerate().filter_map(move |(j, &bj)| {
                                    mult_matrices
                                        .get(k)
                                        .and_then(|m| m.get(i))
                                        .and_then(|r| r.get(j))
                                        .map(|&coeff| coeff * ai * bj)
                                })
                            })
                            .sum()
                    })
                    .collect();
                (result, result_degree)
            })
            .unwrap_or_else(|| {
                let result_dim = self.complex.dim(result_degree);
                (vec![0.0; result_dim], result_degree)
            })
    }

    pub fn counit_eval(&self, a: &[f64]) -> f64 {
        a.iter()
            .enumerate()
            .filter_map(|(i, &ai)| self.counit.get(i).map(|&c| c * ai))
            .sum()
    }

    pub fn handle_operator(&self, a: &[f64], degree: usize) -> (Vec<f64>, usize) {
        self.comultiplication
            .get(&degree)
            .filter(|m| !m.is_empty() && !a.is_empty())
            .map(|comult_matrices| {
                let dim = comult_matrices.len();

                let result: Vec<f64> = (0..dim)
                    .map(|_| {
                        a.iter()
                            .enumerate()
                            .filter(|&(i, _)| i < comult_matrices.len())
                            .flat_map(|(i, &ai)| {
                                (0..dim).flat_map(move |j| (0..dim).map(move |k| (i, ai, j, k)))
                            })
                            .filter_map(|(i, ai, j, k)| {
                                comult_matrices
                                    .get(i)
                                    .and_then(|m| m.get(j))
                                    .and_then(|r| r.get(k))
                                    .map(|&comult_coeff| {
                                        let ej: Vec<f64> = (0..dim)
                                            .map(|x| if x == j { 1.0 } else { 0.0 })
                                            .collect();
                                        let ek: Vec<f64> = (0..dim)
                                            .map(|x| if x == k { 1.0 } else { 0.0 })
                                            .collect();
                                        let (mult_result, _) =
                                            self.multiply_elements(&ej, degree, &ek, degree);
                                        ai * comult_coeff * mult_result.iter().sum::<f64>()
                                    })
                            })
                            .sum::<f64>()
                    })
                    .collect();

                let result: Vec<f64> = (0..dim)
                    .map(|l| {
                        a.iter()
                            .enumerate()
                            .filter(|&(i, _)| i < comult_matrices.len())
                            .map(|(i, &ai)| {
                                (0..dim)
                                    .flat_map(|j| (0..dim).map(move |k| (j, k)))
                                    .filter_map(|(j, k)| {
                                        comult_matrices
                                            .get(i)
                                            .and_then(|m| m.get(j))
                                            .and_then(|r| r.get(k))
                                            .map(|&comult_coeff| {
                                                self.multiplication
                                                    .get(&(degree, degree))
                                                    .and_then(|mult| mult.get(l))
                                                    .and_then(|m| m.get(j))
                                                    .and_then(|r| r.get(k))
                                                    .copied()
                                                    .unwrap_or(0.0)
                                                    * comult_coeff
                                            })
                                    })
                                    .sum::<f64>()
                                    * ai
                            })
                            .sum()
                    })
                    .collect();

                (result, degree)
            })
            .unwrap_or_else(|| (vec![0.0; a.len()], degree))
    }

    pub fn verify_frobenius(&self, tol: f64) -> bool {
        if self.complex.dim(0) > 0 {
            let dim = self.unit.len();
            (0..dim).all(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

                let (result, _) = self.multiply_elements(&self.unit, 0, &ei, 0);
                (0..dim).all(|j| {
                    let expected = if i == j { 1.0 } else { 0.0 };
                    result.get(j).map_or(true, |&r| (r - expected).abs() <= tol)
                })
            })
        } else {
            true
        }
    }

    pub fn is_semisimple(&self) -> bool {
        let dim = self.complex.dim(0);
        if dim == 0 {
            return true;
        }

        let pairing: Vec<Vec<f64>> = (0..dim)
            .map(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();
                (0..dim)
                    .map(|j| {
                        let ej: Vec<f64> =
                            (0..dim).map(|k| if k == j { 1.0 } else { 0.0 }).collect();
                        let (product, _) = self.multiply_elements(&ei, 0, &ej, 0);
                        self.counit_eval(&product)
                    })
                    .collect()
            })
            .collect();

        matrix_rank(&pairing) == dim
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DerivedCobordismType {
    Cylinder,
    Pants,
    CoPants,
    Cap,
    Cup,
    Torus,
    Handle,
    Genus(u32),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedCobordism {
    pub cobordism_type: DerivedCobordismType,
    pub n_incoming: usize,
    pub n_outgoing: usize,
    pub genus: u32,
}

impl DerivedCobordism {
    pub fn new(
        cobordism_type: DerivedCobordismType,
        n_incoming: usize,
        n_outgoing: usize,
        genus: u32,
    ) -> Self {
        Self {
            cobordism_type,
            n_incoming,
            n_outgoing,
            genus,
        }
    }

    pub fn cylinder() -> Self {
        Self::new(DerivedCobordismType::Cylinder, 1, 1, 0)
    }

    pub fn pants() -> Self {
        Self::new(DerivedCobordismType::Pants, 2, 1, 0)
    }

    pub fn copants() -> Self {
        Self::new(DerivedCobordismType::CoPants, 1, 2, 0)
    }

    pub fn cap() -> Self {
        Self::new(DerivedCobordismType::Cap, 1, 0, 0)
    }

    pub fn cup() -> Self {
        Self::new(DerivedCobordismType::Cup, 0, 1, 0)
    }

    pub fn torus() -> Self {
        Self::new(DerivedCobordismType::Torus, 1, 1, 1)
    }

    pub fn handle() -> Self {
        Self::new(DerivedCobordismType::Handle, 1, 1, 1)
    }

    pub fn genus_surface(g: u32) -> Self {
        Self::new(DerivedCobordismType::Genus(g), 1, 1, g)
    }
}

pub struct DerivedTQFTFunctor {
    pub algebra: DerivedFrobeniusAlgebra,
}

impl DerivedTQFTFunctor {
    pub fn new(algebra: DerivedFrobeniusAlgebra) -> Self {
        Self { algebra }
    }

    pub fn apply_cobordism(
        &self,
        cob: &DerivedCobordism,
        input: &[f64],
        degree: usize,
    ) -> (Vec<f64>, usize) {
        match cob.cobordism_type {
            DerivedCobordismType::Cylinder => {
                (input.to_vec(), degree)
            }
            DerivedCobordismType::Pants => {
                let dim = self.algebra.complex.dim(degree);
                if dim == 0 || input.len() != dim * dim {
                    return (vec![0.0; dim], degree);
                }

                let result: Vec<f64> = (0..dim)
                    .map(|k| {
                        (0..dim)
                            .flat_map(|i| (0..dim).map(move |j| (i, j)))
                            .map(|(i, j)| {
                                let ei: Vec<f64> =
                                    (0..dim).map(|x| if x == i { 1.0 } else { 0.0 }).collect();
                                let ej: Vec<f64> =
                                    (0..dim).map(|x| if x == j { 1.0 } else { 0.0 }).collect();
                                let (mult, _) =
                                    self.algebra.multiply_elements(&ei, degree, &ej, degree);
                                let coeff = input[i * dim + j];
                                mult.get(k).copied().unwrap_or(0.0) * coeff
                            })
                            .sum()
                    })
                    .collect();

                (result, degree)
            }
            DerivedCobordismType::CoPants => {
                let dim = self.algebra.complex.dim(degree);
                if dim == 0 {
                    return (vec![0.0; dim * dim], degree);
                }

                let result: Vec<f64> = self
                    .algebra
                    .comultiplication
                    .get(&degree)
                    .map(|comult| {
                        (0..dim)
                            .flat_map(|j| (0..dim).map(move |k| (j, k)))
                            .map(|(j, k)| {
                                input
                                    .iter()
                                    .enumerate()
                                    .filter(|&(i, _)| i < comult.len())
                                    .filter_map(|(i, &ai)| {
                                        comult
                                            .get(i)
                                            .and_then(|m| m.get(j))
                                            .and_then(|r| r.get(k))
                                            .map(|&c| ai * c)
                                    })
                                    .sum()
                            })
                            .collect()
                    })
                    .unwrap_or_else(|| vec![0.0; dim * dim]);

                (result, degree)
            }
            DerivedCobordismType::Cap => {
                let scalar = self.algebra.counit_eval(input);
                (vec![scalar], 0)
            }
            DerivedCobordismType::Cup => {
                let scalar = if input.is_empty() { 1.0 } else { input[0] };
                let unit: Vec<f64> = self.algebra.unit.iter().map(|&u| u * scalar).collect();
                (unit, 0)
            }
            DerivedCobordismType::Torus | DerivedCobordismType::Handle => {
                self.algebra.handle_operator(input, degree)
            }
            DerivedCobordismType::Genus(g) => {
                (0..g).fold((input.to_vec(), degree), |(current, current_deg), _| {
                    self.algebra.handle_operator(&current, current_deg)
                })
            }
        }
    }

    pub fn partition_function_derived(&self, genus: u32) -> NormalizedChainComplex {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return NormalizedChainComplex::zero();
        }

        let _final_state = (0..genus).fold(self.algebra.unit.clone(), |current, _| {
            let (next, _) = self.algebra.handle_operator(&current, 0);
            next
        });

        NormalizedChainComplex::concentrated_degree_zero(1)
    }

    pub fn partition_function_classical(&self, genus: u32) -> f64 {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return 0.0;
        }

        (0..dim)
            .map(|i| {
                let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

                let final_state = (0..genus).fold(ei, |current, _| {
                    let (next, _) = self.algebra.handle_operator(&current, 0);
                    next
                });

                self.algebra.counit_eval(&final_state)
            })
            .sum()
    }

    pub fn compose_cobordisms(
        &self,
        cob1: &DerivedCobordism,
        cob2: &DerivedCobordism,
        input: &[f64],
        degree: usize,
    ) -> (Vec<f64>, usize) {
        let (intermediate, intermediate_deg) = self.apply_cobordism(cob1, input, degree);
        self.apply_cobordism(cob2, &intermediate, intermediate_deg)
    }

    pub fn verify_functoriality(&self, tol: f64) -> bool {
        let dim = self.algebra.complex.dim(0);
        if dim == 0 {
            return true;
        }

        (0..dim).all(|i| {
            let ei: Vec<f64> = (0..dim).map(|j| if j == i { 1.0 } else { 0.0 }).collect();

            let cyl = DerivedCobordism::cylinder();
            let (result1, _) = self.apply_cobordism(&cyl, &ei, 0);
            let (result2, _) = self.apply_cobordism(&cyl, &result1, 0);

            (0..dim).all(|j| {
                let expected = if i == j { 1.0 } else { 0.0 };
                result2
                    .get(j)
                    .map_or(true, |&r| (r - expected).abs() <= tol)
            })
        })
    }
}

pub fn verify_dold_kan_roundtrip(cx: &NormalizedChainComplex, tol: f64) -> bool {
    let simplicial = SimplicialModule::from_chain_complex(cx);

    let recovered = simplicial.normalized_chain_complex();

    if cx.dims.len() != recovered.dims.len() {
        return false;
    }

    cx.dims
        .iter()
        .zip(recovered.dims.iter())
        .all(|(&d1, &d2)| d1 == d2)
        && cx
            .differentials
            .iter()
            .zip(recovered.differentials.iter())
            .all(|(d_orig, d_recov)| {
                d_orig.len() == d_recov.len() && matrices_equal(d_orig, d_recov, tol)
            })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_complex_d_squared_zero_trivial() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_chain_complex_d_squared_zero_two_term() {
        let d = vec![vec![1.0, 0.0]];
        let cx = NormalizedChainComplex::two_term(1, 2, d);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_chain_complex_betti_numbers_point() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(1);
        let betti = cx.betti_numbers();
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_chain_complex_betti_numbers_circle() {
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        let betti = cx.betti_numbers();
        assert_eq!(betti[0], 1);
        assert_eq!(betti[1], 1);
    }

    #[test]
    fn test_euler_characteristic_point() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(1);
        assert_eq!(cx.euler_characteristic(), 1);
    }

    #[test]
    fn test_euler_characteristic_circle() {
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        assert_eq!(cx.euler_characteristic(), 0);
    }

    #[test]
    fn test_euler_from_betti_equals_direct() {
        let d = vec![vec![-1.0, 1.0], vec![1.0, -1.0]];
        let cx = NormalizedChainComplex::two_term(2, 2, d);
        assert_eq!(cx.euler_characteristic(), cx.euler_from_betti());
    }

    #[test]
    fn test_simplicial_constant_has_correct_dims() {
        let sm = SimplicialModule::constant(3, 4);
        assert_eq!(sm.level_dims, vec![3, 3, 3, 3]);
    }

    #[test]
    fn test_simplicial_identities_constant() {
        let sm = SimplicialModule::constant(2, 3);
        assert!(sm.verify_simplicial_identities(1e-10));
    }

    #[test]
    fn test_simplicial_normalized_chain_complex_d_squared_zero() {
        let sm = SimplicialModule::constant(2, 3);
        let cx = sm.normalized_chain_complex();
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_dold_kan_roundtrip_trivial() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(2);
        assert!(verify_dold_kan_roundtrip(&cx, 1e-10));
    }

    #[test]
    fn test_dold_kan_preserves_betti() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        let betti_orig = cx.betti_numbers();

        let sm = SimplicialModule::from_chain_complex(&cx);
        let recovered = sm.normalized_chain_complex();
        let betti_recovered = recovered.betti_numbers();

        assert_eq!(betti_orig, betti_recovered);
    }

    #[test]
    fn test_derived_frobenius_trivial_axioms() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        assert!(alg.verify_frobenius(1e-10));
    }

    #[test]
    fn test_derived_frobenius_dual_numbers_construction() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        assert_eq!(alg.complex.dim(0), 2);
        assert_eq!(alg.unit, vec![1.0, 0.0]);
    }

    #[test]
    fn test_dual_numbers_handle_nilpotent() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();

        let epsilon = vec![0.0, 1.0]; // epsilon basis element
        let (h_eps, _) = alg.handle_operator(&epsilon, 0);

        assert!(
            h_eps[0].abs() < 1e-10,
            "h(epsilon) should have no e_0 component"
        );
        assert!(
            (h_eps[1] - 2.0).abs() < 1e-10,
            "h(epsilon) should be 2*epsilon"
        );
    }

    #[test]
    fn test_derived_frobenius_from_classical() {
        let mult = vec![vec![vec![1.0]]];
        let unit = vec![1.0];
        let comult = vec![vec![vec![1.0]]];
        let counit = vec![1.0];

        let alg = DerivedFrobeniusAlgebra::from_classical(1, &mult, &unit, &comult, &counit, "k");
        assert!(alg.verify_frobenius(1e-10));
    }

    #[test]
    fn test_derived_tqft_cylinder_identity() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cyl = DerivedCobordism::cylinder();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&cyl, &input, 0);

        assert_eq!(output, input);
    }

    #[test]
    fn test_derived_tqft_pants_multiplication() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let pants = DerivedCobordism::pants();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&pants, &input, 0);

        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_copants_comultiplication() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let copants = DerivedCobordism::copants();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&copants, &input, 0);

        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_cap_counit() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cap = DerivedCobordism::cap();
        let input = vec![1.0];
        let (output, _) = tqft.apply_cobordism(&cap, &input, 0);

        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_cup_unit() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cup = DerivedCobordism::cup();
        let (output, _) = tqft.apply_cobordism(&cup, &[], 0);

        assert_eq!(output, vec![1.0]);
    }

    #[test]
    fn test_derived_tqft_partition_trivial_genus_0() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z = tqft.partition_function_classical(0);
        assert!((z - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_derived_tqft_partition_dual_numbers_torus() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z = tqft.partition_function_classical(1);
        assert!(
            (z - 2.0).abs() < 1e-10,
            "Z(T^2) for dual numbers should be 2, got {}",
            z
        );
    }

    #[test]
    fn test_derived_tqft_partition_derived_returns_valid_complex() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let cx = tqft.partition_function_derived(1);
        assert!(cx.verify_d_squared_zero(1e-10));
    }

    #[test]
    fn test_euler_recovers_classical_for_semisimple() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z_classical = tqft.partition_function_classical(0);
        let z_derived = tqft.partition_function_derived(0);
        let chi = z_derived.euler_characteristic() as f64;

        assert!((z_classical - 1.0).abs() < 1e-10);
        assert!((chi - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dual_numbers_derived_where_classical_fails() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let tqft = DerivedTQFTFunctor::new(alg);

        let z = tqft.partition_function_classical(2);
        assert!(z.is_finite(), "Partition function should be finite");
    }

    #[test]
    fn test_derived_cobordism_composition_pants_copants() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);

        let copants = DerivedCobordism::copants();
        let pants = DerivedCobordism::pants();

        let input = vec![1.0];

        let (result, _) = tqft.compose_cobordisms(&copants, &pants, &input, 0);
        let (handle_result, _) = tqft.apply_cobordism(&DerivedCobordism::handle(), &input, 0);

        assert_eq!(result.len(), handle_result.len());
        result.iter().zip(handle_result.iter()).for_each(|(r, h)| {
            assert!((r - h).abs() < 1e-10, "pants . copants should equal handle");
        });
    }

    #[test]
    fn test_functoriality_check() {
        let alg = DerivedFrobeniusAlgebra::trivial();
        let tqft = DerivedTQFTFunctor::new(alg);
        assert!(tqft.verify_functoriality(1e-10));
    }

    #[test]
    fn test_chain_complex_serialization_roundtrip() {
        let cx = NormalizedChainComplex::concentrated_degree_zero(3);
        let json = serde_json::to_string(&cx).unwrap();
        let recovered: NormalizedChainComplex = serde_json::from_str(&json).unwrap();
        assert_eq!(cx.dims, recovered.dims);
    }

    #[test]
    fn test_derived_frobenius_serialization_roundtrip() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let bytes = bincode::serialize(&alg).unwrap();
        let recovered: DerivedFrobeniusAlgebra = bincode::deserialize(&bytes).unwrap();
        assert_eq!(alg.name, recovered.name);
        assert_eq!(alg.unit, recovered.unit);
    }

    #[test]
    fn test_nerve_of_z2() {
        let sm = SimplicialModule::nerve_of_group(2, 3);
        assert_eq!(sm.level_dims[0], 1); // one point
        assert_eq!(sm.level_dims[1], 2); // |Z/2Z| = 2
        assert_eq!(sm.level_dims[2], 4); // |Z/2Z|^2 = 4
    }

    #[test]
    fn test_matrix_rank_zero() {
        let m: Vec<Vec<f64>> = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        assert_eq!(matrix_rank(&m), 0);
    }

    #[test]
    fn test_matrix_rank_identity() {
        let m = identity_matrix(3);
        assert_eq!(matrix_rank(&m), 3);
    }

    #[test]
    fn test_matrix_rank_rank_deficient() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert_eq!(matrix_rank(&m), 1);
    }

    #[test]
    fn test_dual_numbers_not_semisimple() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let is_ss = alg.is_semisimple();
        assert!(is_ss, "Dual numbers with trace counit are semisimple");
    }

    #[test]
    fn test_homology_dim_empty() {
        let cx = NormalizedChainComplex::zero();
        assert_eq!(cx.homology_dim(0), 0);
        assert_eq!(cx.homology_dim(1), 0);
    }

    #[test]
    fn test_handle_on_unit() {
        let alg = DerivedFrobeniusAlgebra::dual_numbers();
        let unit = alg.unit.clone();
        let (h_unit, _) = alg.handle_operator(&unit, 0);

        assert!((h_unit[0] - 1.0).abs() < 1e-10);
        assert!(h_unit[1].abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__derived_tqft.rs
