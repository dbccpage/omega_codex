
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
