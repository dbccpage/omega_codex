
pub fn gershgorin_disks(a: &Vec<Vec<f64>>) -> Vec<(f64, f64)> {
    a.iter()
        .enumerate()
        .map(|(i, row)| {
            let r: f64 = row
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x.abs())
                .sum();
            (row[i], r)
        })
        .collect()
}

pub fn spectral_radius(a: &Vec<Vec<f64>>, tol: f64, max_iter: u32) -> f64 {
    let n = a.len();
    let mut v = vec![1.0 / f64::sqrt(n as f64); n];
    let mut radius = 0.0;
    {
        let mut __iter = (0..max_iter).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let av: Vec<f64> = (0..n)
                        .map(|i| a[i].iter().zip(&v).map(|(aij, vj)| aij * vj).sum())
                        .collect();
                    let norm: f64 = av.iter().map(|x| x * x).sum::<f64>().sqrt();
                    if norm < tol {
                        return 0.0;
                    }
                    let old_r = radius;
                    radius = norm;
                    v = av.iter().map(|x| x / norm).collect();
                    if (radius - old_r).abs() < tol {
                        break;
                    }
                }
                None => break,
            }
        }
    }
    radius
}

pub fn spectral_gap(eigenvalues: &mut Vec<f64>) -> f64 {
    eigenvalues.sort_by(|a, b| b.abs().partial_cmp(&a.abs()).unwrap());
    if eigenvalues.len() < 2 {
        return 0.0;
    }
    eigenvalues[0].abs() - eigenvalues[1].abs()
}

pub fn von_neumann_entropy(eigenvalues: &[f64]) -> f64 {
    -eigenvalues
        .iter()
        .filter(|&&e| e > 1e-15)
        .map(|&e| e * e.ln())
        .sum::<f64>()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_gershgorin() {
        let a = vec![
            vec![4.0, 1.0, 0.0],
            vec![1.0, 3.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];
        let disks = gershgorin_disks(&a);
        assert_eq!(disks.len(), 3);
    }
    #[test]
    fn test_von_neumann_max_mixed() {
        let eig = vec![0.5, 0.5];
        let s = von_neumann_entropy(&eig);
        assert!((s - (2.0_f64).ln()).abs() < 1e-10);
    }
}
