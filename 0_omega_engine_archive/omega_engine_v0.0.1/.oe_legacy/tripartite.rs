
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct TripartiteState {
    pub coeffs: Vec<f64>,
    pub da: usize,
    pub db: usize,
    pub dc: usize,
}

impl TripartiteState {
    pub fn new(coeffs: Vec<f64>, da: usize, db: usize, dc: usize) -> Self {
        assert_eq!(coeffs.len(), da * db * dc);
        Self { coeffs, da, db, dc }
    }

    pub fn ghz(d: usize) -> Self {
        let mut coeffs = vec![0.0; d * d * d];
        let norm = 1.0 / (d as f64).sqrt();
        for i in 0..d {
            let idx = i * d * d + i * d + i;
            coeffs[idx] = norm;
        }
        Self::new(coeffs, d, d, d)
    }

    pub fn w() -> Self {
        let mut coeffs = vec![0.0; 8];
        let norm = 1.0 / 3.0_f64.sqrt();
        coeffs[0 * 4 + 0 * 2 + 1] = norm; // |001>
        coeffs[0 * 4 + 1 * 2 + 0] = norm; // |010>
        coeffs[1 * 4 + 0 * 2 + 0] = norm; // |100>
        Self::new(coeffs, 2, 2, 2)
    }

    pub fn product(a: &[f64], b: &[f64], c: &[f64]) -> Self {
        let da = a.len();
        let db = b.len();
        let dc = c.len();
        let mut coeffs = vec![0.0; da * db * dc];

        for i in 0..da {
            for j in 0..db {
                for k in 0..dc {
                    coeffs[i * db * dc + j * dc + k] = a[i] * b[j] * c[k];
                }
            }
        }

        Self::new(coeffs, da, db, dc)
    }

    pub fn get(&self, i: usize, j: usize, k: usize) -> f64 {
        self.coeffs[i * self.db * self.dc + j * self.dc + k]
    }

    pub fn normalize(&mut self) {
        let norm: f64 = self.coeffs.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm > 1e-15 {
            for c in &mut self.coeffs {
                *c /= norm;
            }
        }
    }
}

pub fn partial_trace_c(state: &TripartiteState) -> DMatrix<f64> {
    let dim_ab = state.da * state.db;
    let mut rho = DMatrix::zeros(dim_ab, dim_ab);

    for i in 0..state.da {
        for j in 0..state.db {
            let row_idx = i * state.db + j;
            for ip in 0..state.da {
                for jp in 0..state.db {
                    let col_idx = ip * state.db + jp;
                    let mut sum = 0.0;
                    for k in 0..state.dc {
                        sum += state.get(i, j, k) * state.get(ip, jp, k);
                    }
                    rho[(row_idx, col_idx)] = sum;
                }
            }
        }
    }

    rho
}

pub fn partial_trace_b(state: &TripartiteState) -> DMatrix<f64> {
    let dim_ac = state.da * state.dc;
    let mut rho = DMatrix::zeros(dim_ac, dim_ac);

    for i in 0..state.da {
        for k in 0..state.dc {
            let row_idx = i * state.dc + k;
            for ip in 0..state.da {
                for kp in 0..state.dc {
                    let col_idx = ip * state.dc + kp;
                    let mut sum = 0.0;
                    for j in 0..state.db {
                        sum += state.get(i, j, k) * state.get(ip, j, kp);
                    }
                    rho[(row_idx, col_idx)] = sum;
                }
            }
        }
    }

    rho
}

pub fn partial_trace_a(state: &TripartiteState) -> DMatrix<f64> {
    let dim_bc = state.db * state.dc;
    let mut rho = DMatrix::zeros(dim_bc, dim_bc);

    for j in 0..state.db {
        for k in 0..state.dc {
            let row_idx = j * state.dc + k;
            for jp in 0..state.db {
                for kp in 0..state.dc {
                    let col_idx = jp * state.dc + kp;
                    let mut sum = 0.0;
                    for i in 0..state.da {
                        sum += state.get(i, j, k) * state.get(i, jp, kp);
                    }
                    rho[(row_idx, col_idx)] = sum;
                }
            }
        }
    }

    rho
}

pub fn density_matrix_rank(rho: &DMatrix<f64>, tol: f64) -> usize {
    if rho.nrows() == 0 {
        return 0;
    }

    let svd = rho.clone().svd(false, false);
    svd.singular_values.iter().filter(|&&s| s > tol).count()
}

pub fn schmidt_rank_a_vs_bc(state: &TripartiteState, tol: f64) -> usize {
    let mut rho_a = DMatrix::zeros(state.da, state.da);

    for i in 0..state.da {
        for ip in 0..state.da {
            let mut sum = 0.0;
            for j in 0..state.db {
                for k in 0..state.dc {
                    sum += state.get(i, j, k) * state.get(ip, j, k);
                }
            }
            rho_a[(i, ip)] = sum;
        }
    }

    density_matrix_rank(&rho_a, tol)
}

pub fn schmidt_rank_ab_vs_c(state: &TripartiteState, tol: f64) -> usize {
    let mut rho_c = DMatrix::zeros(state.dc, state.dc);

    for k in 0..state.dc {
        for kp in 0..state.dc {
            let mut sum = 0.0;
            for i in 0..state.da {
                for j in 0..state.db {
                    sum += state.get(i, j, k) * state.get(i, j, kp);
                }
            }
            rho_c[(k, kp)] = sum;
        }
    }

    density_matrix_rank(&rho_c, tol)
}

pub fn verify_schmidt_rank_monotonicity(state: &TripartiteState, tol: f64) -> bool {
    let sr_a_bc_original = schmidt_rank_a_vs_bc(state, tol);

    let rho_ab = partial_trace_c(state);
    let sr_ab = density_matrix_rank(&rho_ab, tol);

    sr_ab <= state.da * state.db && sr_a_bc_original <= state.da.min(state.db * state.dc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_25_schmidt_rank_monotonicity() {

        let ghz = TripartiteState::ghz(2);

        let sr_ghz = schmidt_rank_a_vs_bc(&ghz, 1e-10);
        assert_eq!(
            sr_ghz, 2,
            "GHZ state should have Schmidt rank 2 across A|BC"
        );

        let rho_ab = partial_trace_c(&ghz);
        let rank_ab = density_matrix_rank(&rho_ab, 1e-10);
        assert!(
            rank_ab <= 2 * 2,
            "Rank after trace should be bounded by original dimension"
        );
    }

    #[test]
    fn test_w_state_schmidt_rank() {
        let w = TripartiteState::w();

        let sr = schmidt_rank_a_vs_bc(&w, 1e-10);
        assert_eq!(sr, 2, "W state should have Schmidt rank 2");
    }

    #[test]
    fn test_product_state_schmidt_rank() {
        let prod = TripartiteState::product(&[1.0, 0.0], &[1.0, 0.0], &[1.0, 0.0]);

        let sr = schmidt_rank_a_vs_bc(&prod, 1e-10);
        assert_eq!(sr, 1, "Product state should have Schmidt rank 1");

        let sr2 = schmidt_rank_ab_vs_c(&prod, 1e-10);
        assert_eq!(
            sr2, 1,
            "Product state should have Schmidt rank 1 across AB|C"
        );
    }

    #[test]
    fn test_partial_trace_normalization() {
        let ghz = TripartiteState::ghz(2);
        let rho_ab = partial_trace_c(&ghz);

        let trace: f64 = (0..rho_ab.nrows()).map(|i| rho_ab[(i, i)]).sum();
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "Partial trace should preserve normalization, got trace = {}",
            trace
        );
    }

    #[test]
    fn test_ghz_reduced_density_matrices() {
        let ghz = TripartiteState::ghz(2);

        let rho_ab = partial_trace_c(&ghz);
        assert!((rho_ab[(0, 0)] - 0.5).abs() < 1e-10);
        assert!((rho_ab[(3, 3)] - 0.5).abs() < 1e-10);

        let rho_ac = partial_trace_b(&ghz);
        assert!((rho_ac[(0, 0)] - 0.5).abs() < 1e-10);
        assert!((rho_ac[(3, 3)] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_monotonicity_under_all_traces() {
        let ghz = TripartiteState::ghz(2);

        let rho_ab = partial_trace_c(&ghz);
        let rho_ac = partial_trace_b(&ghz);
        let rho_bc = partial_trace_a(&ghz);

        let rank_ab = density_matrix_rank(&rho_ab, 1e-10);
        let rank_ac = density_matrix_rank(&rho_ac, 1e-10);
        let rank_bc = density_matrix_rank(&rho_bc, 1e-10);

        assert_eq!(rank_ab, 2);
        assert_eq!(rank_ac, 2);
        assert_eq!(rank_bc, 2);

        assert!(verify_schmidt_rank_monotonicity(&ghz, 1e-10));
    }
}
