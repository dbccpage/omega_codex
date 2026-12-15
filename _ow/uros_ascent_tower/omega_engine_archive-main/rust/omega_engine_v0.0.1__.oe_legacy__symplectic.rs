
pub fn symplectic_product(u: &[f64], v: &[f64]) -> f64 {
    let n = u.len() / 2;
    (0..n).map(|i| u[i] * v[n + i] - u[n + i] * v[i]).sum()
}

pub fn is_symplectic(omega: &Vec<Vec<f64>>) -> bool {
    let n = omega.len();
    if n % 2 != 0 {
        return false;
    }
    let half = n / 2;
    for i in 0..n {
        for j in 0..n {
            let mut val = 0.0;
            for k in 0..n {
                let jk_col: f64 = (0..n)
                    .map(|l| {
                        let jkl = if l == k + half {
                            1.0
                        } else if k >= half && l == k - half {
                            -1.0
                        } else {
                            0.0
                        };
                        jkl * omega[l][j]
                    })
                    .sum();
                val += omega[k][i] * jk_col;
            }
            let j_ij = if j == i + half {
                1.0
            } else if i >= half && j == i - half {
                -1.0
            } else {
                0.0
            };
            if (val - j_ij).abs() > 1e-8 {
                return false;
            }
        }
    }
    true
}

pub fn hamiltonian_field(grad_h: &[f64]) -> Vec<f64> {
    let n = grad_h.len() / 2;
    let mut xh = vec![0.0; 2 * n];
    for i in 0..n {
        xh[i] = grad_h[n + i]; // dq/dt = ∂H/∂p
        xh[n + i] = -grad_h[i]; // dp/dt = -∂H/∂q
    }
    xh
}

pub fn poisson_bracket(grad_f: &[f64], grad_g: &[f64]) -> f64 {
    let n = grad_f.len() / 2;
    (0..n)
        .map(|i| grad_f[i] * grad_g[n + i] - grad_f[n + i] * grad_g[i])
        .sum()
}

pub use crate::ascent::algebra::lambdas::l025_1::dynamics::symplectic_euler;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symplectic_form_antisymmetric() {
        let u = vec![1.0, 0.0, 0.0, 1.0];
        let v = vec![0.0, 1.0, 1.0, 0.0];
        let w1 = symplectic_product(&u, &v);
        let w2 = symplectic_product(&v, &u);
        assert!((w1 + w2).abs() < 1e-10);
    }

    #[test]
    fn test_poisson_bracket_canonical() {
        let grad_q = vec![1.0, 0.0, 0.0, 0.0]; // ∂q₁/∂q₁ = 1
        let grad_p = vec![0.0, 0.0, 1.0, 0.0]; // ∂p₁/∂p₁ = 1
        let bracket = poisson_bracket(&grad_q, &grad_p);
        assert!((bracket - 1.0).abs() < 1e-10);
    }
}
