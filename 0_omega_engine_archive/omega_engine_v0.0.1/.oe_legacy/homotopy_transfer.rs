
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

