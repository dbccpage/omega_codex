
use crate::ascent::lambdas::l013::dense_matrix;

pub fn fisher_information(
    probs_fn: impl Fn(&[f64]) -> Vec<f64>,
    theta: &[f64],
    h: f64,
) -> Vec<Vec<f64>> {
    let n = theta.len();
    let p0 = probs_fn(theta);
    let mut f = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut ti = theta.to_vec();
            ti[i] += h;
            let mut tj = theta.to_vec();
            tj[j] += h;
            let pi = probs_fn(&ti);
            let pj = probs_fn(&tj);
            f[i][j] = p0
                .iter()
                .enumerate()
                .map(|(k, &pk)| {
                    if pk < 1e-15 {
                        return 0.0;
                    }
                    let di = (pi[k] - p0[k]) / (h * pk);
                    let dj = (pj[k] - p0[k]) / (h * pk);
                    di * dj * pk
                })
                .sum();
        }
    }
    f
}

pub fn kl_div(p: &[f64], q: &[f64]) -> f64 {
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

pub fn natural_gradient_diag(fisher_diag: &[f64], grad: &[f64], eps: f64) -> Vec<f64> {
    fisher_diag
        .iter()
        .zip(grad)
        .map(|(&f, &g)| g / (f + eps))
        .collect()
}

pub fn fisher_gaussian(sigma: f64) -> [[f64; 2]; 2] {
    let inv_sigma_sq = 1.0 / (sigma * sigma);
    [[inv_sigma_sq, 0.0], [0.0, 2.0 * inv_sigma_sq]]
}

pub fn fisher_gaussian_inv(sigma: f64) -> [[f64; 2]; 2] {
    let sigma_sq = sigma * sigma;
    [[sigma_sq, 0.0], [0.0, sigma_sq / 2.0]]
}

fn invert_2x2(m: [[f64; 2]; 2]) -> Option<[[f64; 2]; 2]> {
    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    if det.abs() < 1e-15 {
        return None; // Singular matrix
    }
    let inv_det = 1.0 / det;
    Some([
        [m[1][1] * inv_det, -m[0][1] * inv_det],
        [-m[1][0] * inv_det, m[0][0] * inv_det],
    ])
}

fn mat_vec_2(m: [[f64; 2]; 2], v: [f64; 2]) -> [f64; 2] {
    [
        m[0][0] * v[0] + m[0][1] * v[1],
        m[1][0] * v[0] + m[1][1] * v[1],
    ]
}

pub fn natural_gradient_gaussian(sigma: f64, grad: [f64; 2]) -> [f64; 2] {
    let g_inv = fisher_gaussian_inv(sigma);
    mat_vec_2(g_inv, grad)
}

pub fn natural_gradient_full(fisher: [[f64; 2]; 2], grad: [f64; 2]) -> Option<[f64; 2]> {
    invert_2x2(fisher).map(|g_inv| mat_vec_2(g_inv, grad))
}

pub fn natural_gradient_full_nd(fisher: &Vec<Vec<f64>>, grad: &[f64]) -> Option<Vec<f64>> {
    let n = grad.len();
    if fisher.len() != n || fisher.iter().any(|row| row.len() != n) {
        return None;
    }

    let mut aug: Vec<Vec<f64>> = fisher
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(grad[i]);
            r
        })
        .collect();

    let (rref, rank) = dense_matrix::gaussian_elimination(&aug, 1e-15);
    if rank < n {
        return None; // Singular — Fisher not invertible
    }

    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut sum = rref[i][n];
        for j in (i + 1)..n {
            sum -= rref[i][j] * x[j];
        }
        if rref[i][i].abs() < 1e-15 {
            return None;
        }
        x[i] = sum / rref[i][i];
    }

    Some(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kl_zero_for_same() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_div(&p, &p) < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_1() {
        let g = fisher_gaussian(1.0);
        assert!((g[0][0] - 1.0).abs() < 1e-10);
        assert!(g[0][1].abs() < 1e-10);
        assert!(g[1][0].abs() < 1e-10);
        assert!((g[1][1] - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_2() {
        let g = fisher_gaussian(2.0);
        assert!((g[0][0] - 0.25).abs() < 1e-10);
        assert!((g[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_inv() {
        let g_inv = fisher_gaussian_inv(1.0);
        assert!((g_inv[0][0] - 1.0).abs() < 1e-10);
        assert!((g_inv[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_symmetry_and_positive_definiteness() {
        for sigma in [0.1, 0.5, 1.0, 2.0, 10.0] {
            let g = fisher_gaussian(sigma);
            assert!((g[0][1] - g[1][0]).abs() < 1e-15);
            assert!(g[0][0] > 0.0);
            assert!(g[1][1] > 0.0);
        }
    }

    #[test]
    fn test_natural_gradient_shrinks_near_zero_sigma() {
        let grad = [1.0, 1.0]; // Unit Euclidean gradient

        let nat_grad_small = natural_gradient_gaussian(0.01, grad);
        let nat_grad_large = natural_gradient_gaussian(1.0, grad);

        assert!(nat_grad_small[1].abs() < nat_grad_large[1].abs() / 100.0);
    }

    #[test]
    fn test_natural_gradient_full_consistency() {
        let sigma = 1.5;
        let grad = [0.3, -0.7];

        let fisher = fisher_gaussian(sigma);
        let nat_full = natural_gradient_full(fisher, grad).unwrap();
        let nat_gauss = natural_gradient_gaussian(sigma, grad);

        assert!((nat_full[0] - nat_gauss[0]).abs() < 1e-10);
        assert!((nat_full[1] - nat_gauss[1]).abs() < 1e-10);
    }

    #[test]
    fn test_natural_gradient_full_nd() {
        let fisher = vec![
            vec![2.0, 0.0, 0.0],
            vec![0.0, 4.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let grad = vec![1.0, 2.0, 3.0];

        let nat_grad = natural_gradient_full_nd(&fisher, &grad).unwrap();

        assert!((nat_grad[0] - 0.5).abs() < 1e-10);
        assert!((nat_grad[1] - 0.5).abs() < 1e-10);
        assert!((nat_grad[2] - 3.0).abs() < 1e-10);
    }
}
