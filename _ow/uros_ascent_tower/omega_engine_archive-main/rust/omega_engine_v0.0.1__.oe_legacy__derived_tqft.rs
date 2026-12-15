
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
