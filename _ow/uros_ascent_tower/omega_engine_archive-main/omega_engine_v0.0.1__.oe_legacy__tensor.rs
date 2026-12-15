
pub fn tensor_product_vec(a: &[f64], b: &[f64]) -> Vec<Vec<f64>> {
    a.iter()
        .map(|&ai| b.iter().map(|&bj| ai * bj).collect())
        .collect()
}

pub fn tensor_product_flat(a: &[f64], b: &[f64]) -> Vec<f64> {
    a.iter()
        .flat_map(|&ai| b.iter().map(move |&bj| ai * bj))
        .collect()
}

pub fn partial_trace(psi: &[f64], da: usize, db: usize) -> Vec<Vec<f64>> {
    let mut rho_a = vec![vec![0.0; da]; da];
    for i in 0..da {
        for j in 0..da {
            for k in 0..db {
                rho_a[i][j] += psi[i * db + k] * psi[j * db + k];
            }
        }
    }
    rho_a
}

pub fn schmidt_rank(psi: &[f64], da: usize, db: usize) -> usize {
    let mat: Vec<Vec<f64>> = (0..da)
        .map(|i| (0..db).map(|j| psi[i * db + j]).collect())
        .collect();
    mat.iter()
        .filter(|row| row.iter().any(|&x| x.abs() > 1e-10))
        .count()
}

pub fn kronecker(a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    let (m, n, p, q) = (a.len(), a[0].len(), b.len(), b[0].len());
    let mut result = vec![vec![0.0; n * q]; m * p];
    for i in 0..m {
        for j in 0..n {
            for k in 0..p {
                for l in 0..q {
                    result[i * p + k][j * q + l] = a[i][j] * b[k][l];
                }
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_tensor_product() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let t = tensor_product_flat(&a, &b);
        assert_eq!(t, vec![3.0, 4.0, 6.0, 8.0]);
    }
    #[test]
    fn test_partial_trace_pure() {
        let psi = vec![1.0 / f64::sqrt(2.0), 0.0, 0.0, 1.0 / f64::sqrt(2.0)];
        let rho = partial_trace(&psi, 2, 2);
        assert!((rho[0][0] - 0.5).abs() < 1e-10);
        assert!((rho[1][1] - 0.5).abs() < 1e-10);
    }
}
