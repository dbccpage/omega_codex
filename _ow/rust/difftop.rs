// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l027__difftop.rs bytes=3873 sha256=3801fff75446149a584643720d82531119e493f444ca7180d38a70eba0bdab95
//! --- yaml
//! title: difftop
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Differential Topology
//! substrate: Rust
//! ---
//! # L027 — Differential Topology
//!
//! Global properties of smooth manifolds: Morse theory, degree of maps,
//! Euler characteristic, transversality. Where local differential geometry
//! meets global topology.
//!
//! Tower bridges:
//!   down → l023 (smooth manifolds), l021 (topology)
//!   up   → l028 (algebraic topology: CW-complexes from Morse theory)

/// Critical points of f: ℝⁿ → ℝ — points where ∇f = 0.
/// Returns approximate critical points via gradient descent + reverse.
pub fn find_critical_points<F, G>(
    _f: F,
    grad: G,
    initial_points: &[Vec<f64>],
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<Vec<f64>>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
{
    initial_points
        .iter()
        .filter_map(|x0| {
            let mut x = x0.clone();
            for _ in 0..max_iter {
                let g = grad(&x);
                let gnorm: f64 = g.iter().map(|v| v * v).sum::<f64>().sqrt();
                if gnorm < tol {
                    return Some(x);
                }
                for (xi, gi) in x.iter_mut().zip(&g) {
                    *xi -= lr * gi;
                }
            }
            None
        })
        .collect()
}

/// Morse index at a critical point: number of negative eigenvalues of Hessian.
/// This counts the "number of descending directions" = CW-cell dimension.
pub fn morse_index(hessian: &Vec<Vec<f64>>) -> usize {
    // Count negative diagonal entries (approximate — exact needs eigenvalues)
    // For diagonal Hessian (common case): count negative entries
    hessian
        .iter()
        .enumerate()
        .filter(|(i, row)| row[*i] < 0.0)
        .count()
}

/// Euler characteristic from Morse theory: χ = Σ (-1)ᵏ cₖ
/// where cₖ = number of critical points of index k.
pub fn euler_characteristic_morse(index_counts: &[usize]) -> i64 {
    index_counts
        .iter()
        .enumerate()
        .map(|(k, &c)| if k % 2 == 0 { c as i64 } else { -(c as i64) })
        .sum()
}

/// Degree of a map f: Sⁿ → Sⁿ (topological invariant).
/// For smooth maps: deg(f) = Σ_{x: f(x)=y} sign(det Df(x)) for regular value y.
pub fn map_degree(jacobian_dets: &[f64]) -> i64 {
    jacobian_dets
        .iter()
        .map(|&d| if d > 0.0 { 1 } else { -1 })
        .sum()
}

/// Whitney embedding theorem bound: any n-manifold embeds in ℝ^{2n+1}.
pub fn whitney_embedding_dim(manifold_dim: usize) -> usize {
    2 * manifold_dim + 1
}

/// Handle decomposition: n-manifold can be built from k-handles (Morse theory).
/// Returns number of handles of each index.
#[derive(Debug)]
pub struct HandleDecomposition {
    pub handles: Vec<usize>, // handles[k] = number of k-handles
}

impl HandleDecomposition {
    pub fn euler_char(&self) -> i64 {
        euler_characteristic_morse(&self.handles)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_euler_char_sphere() {
        // S² has 1 minimum (index 0) and 1 maximum (index 2): χ = 1+1 = 2
        let h = HandleDecomposition {
            handles: vec![1, 0, 1],
        };
        assert_eq!(h.euler_char(), 2);
    }

    #[test]
    fn test_euler_char_torus() {
        // T² has 1(0) + 2(1) + 1(2): χ = 1-2+1 = 0
        let h = HandleDecomposition {
            handles: vec![1, 2, 1],
        };
        assert_eq!(h.euler_char(), 0);
    }

    #[test]
    fn test_whitney_dimension() {
        assert_eq!(whitney_embedding_dim(2), 5); // surfaces embed in ℝ⁵
        assert_eq!(whitney_embedding_dim(4), 9); // 4-manifolds embed in ℝ⁹
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l027__difftop.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__difftop.rs bytes=2290 sha256=d4477b2ed7a42c241088d708b8c6f8ed6478671c60f42e1554c3c54c7c9cf8ed

pub fn find_critical_points<F, G>(
    _f: F,
    grad: G,
    initial_points: &[Vec<f64>],
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<Vec<f64>>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
{
    initial_points
        .iter()
        .filter_map(|x0| {
            let mut x = x0.clone();
            for _ in 0..max_iter {
                let g = grad(&x);
                let gnorm: f64 = g.iter().map(|v| v * v).sum::<f64>().sqrt();
                if gnorm < tol {
                    return Some(x);
                }
                for (xi, gi) in x.iter_mut().zip(&g) {
                    *xi -= lr * gi;
                }
            }
            None
        })
        .collect()
}

pub fn morse_index(hessian: &Vec<Vec<f64>>) -> usize {
    hessian
        .iter()
        .enumerate()
        .filter(|(i, row)| row[*i] < 0.0)
        .count()
}

pub fn euler_characteristic_morse(index_counts: &[usize]) -> i64 {
    index_counts
        .iter()
        .enumerate()
        .map(|(k, &c)| if k % 2 == 0 { c as i64 } else { -(c as i64) })
        .sum()
}

pub fn map_degree(jacobian_dets: &[f64]) -> i64 {
    jacobian_dets
        .iter()
        .map(|&d| if d > 0.0 { 1 } else { -1 })
        .sum()
}

pub fn whitney_embedding_dim(manifold_dim: usize) -> usize {
    2 * manifold_dim + 1
}

#[derive(Debug)]
pub struct HandleDecomposition {
    pub handles: Vec<usize>, // handles[k] = number of k-handles
}

impl HandleDecomposition {
    pub fn euler_char(&self) -> i64 {
        euler_characteristic_morse(&self.handles)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_euler_char_sphere() {
        let h = HandleDecomposition {
            handles: vec![1, 0, 1],
        };
        assert_eq!(h.euler_char(), 2);
    }

    #[test]
    fn test_euler_char_torus() {
        let h = HandleDecomposition {
            handles: vec![1, 2, 1],
        };
        assert_eq!(h.euler_char(), 0);
    }

    #[test]
    fn test_whitney_dimension() {
        assert_eq!(whitney_embedding_dim(2), 5); // surfaces embed in ℝ⁵
        assert_eq!(whitney_embedding_dim(4), 9); // 4-manifolds embed in ℝ⁹
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__difftop.rs
