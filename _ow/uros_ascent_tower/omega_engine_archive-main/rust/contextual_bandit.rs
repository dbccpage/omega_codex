//! contextual_bandit.rs
//! Ridge regression contextual bandit for learning algorithms.

// contract:declared
pub const CONTRACT_ID: &'static str = "LEARNING_CONTEXTUAL_BANDIT_RIDGE";

pub struct ContextualBandit {
    pub feature_dim: usize,
    pub gram: Vec<Vec<f64>>,
    pub b_vec: Vec<Vec<f64>>,
    pub lambda: f64,
}

impl ContextualBandit {
    pub fn new(n_arms: usize, feature_dim: usize, lambda: f64) -> Self {
        // Fix: Gram matrix must be feature_dim * feature_dim per arm
        let gram = vec![vec![0.0; feature_dim * feature_dim]; n_arms];
        let b_vec = vec![vec![0.0; feature_dim]; n_arms];
        ContextualBandit { feature_dim, gram, b_vec, lambda }
    }

    pub fn update(&mut self, arm: usize, features: &[f64], reward: f64) {
        let dim = self.feature_dim;
        for i in 0..dim {
            for j in 0..dim {
                self.gram[arm][i * dim + j] += features[i] * features[j];
            }
        }
        for i in 0..dim {
            self.b_vec[arm][i] += reward * features[i];
        }
    }

    pub fn compute_weights(&self, arm: usize) -> Vec<f64> {
        let dim = self.feature_dim;
        let mut mat = vec![vec![0.0; dim]; dim];
        for i in 0..dim {
            for j in 0..dim {
                let idx = i * dim + j;
                mat[i][j] = self.gram[arm][idx];
                if i == j { mat[i][j] += self.lambda; }
            }
        }
        Self::linear_solve(&mat, &self.b_vec[arm])
    }

    fn linear_solve(a: &[Vec<f64>], b: &[f64]) -> Vec<f64> {
        let n = a.len();
        let mut aug = vec![vec![0.0; n + 1]; n];
        for i in 0..n {
            for j in 0..n {
                aug[i][j] = a[i][j];
            }
            aug[i][n] = b[i];
        }
        for i in 0..n {
            let mut max_row = i;
            for k in i+1..n {
                if aug[k][i].abs() > aug[max_row][i].abs() {
                    max_row = k;
                }
            }
            aug.swap(i, max_row);
            let pivot = aug[i][i];
            if pivot.abs() < 1e-12 { continue; }
            for k in i..n+1 {
                aug[i][k] /= pivot;
            }
            for k in 0..n {
                if k != i {
                    let factor = aug[k][i];
                    for j in i..n+1 {
                        aug[k][j] -= factor * aug[i][j];
                    }
                }
            }
        }
        (0..n).map(|i| aug[i][n]).collect()
    }

    pub fn predict(&self, arm: usize, features: &[f64]) -> f64 {
        let w = self.compute_weights(arm);
        w.iter().zip(features).map(|(&wi, &xi)| wi * xi).sum()
    }

    pub fn ucb(&self, arm: usize, features: &[f64], total_rounds: u64) -> f64 {
        let mean = self.predict(arm, features);
        let rad = (2.0 * (total_rounds as f64).ln()).sqrt();
        mean + rad
    }

    pub fn select_ucb(&self, features: &[f64], total_rounds: u64, n_arms: usize) -> usize {
        (0..n_arms)
            .max_by(|&i, &j| {
                let u_i = self.ucb(i, features, total_rounds);
                let u_j = self.ucb(j, features, total_rounds);
                u_i.partial_cmp(&u_j).unwrap_or(std::cmp::Ordering::Equal)
            })
            .unwrap()
    }
}
