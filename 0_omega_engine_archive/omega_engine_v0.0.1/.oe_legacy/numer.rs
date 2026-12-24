
pub use crate::ascent::lambdas::l017_1::interp::{lagrange as lagrange_interp, lerp};

pub fn secant<F: Fn(f64) -> f64>(f: F, x0: f64, x1: f64, tol: f64, max: u32) -> Option<f64> {
    let mut a = x0;
    let mut b = x1;
    for _ in 0..max {
        let fa = f(a);
        let fb = f(b);
        if (fb - fa).abs() < 1e-15 {
            return None;
        }
        let c = b - fb * (b - a) / (fb - fa);
        if (c - b).abs() < tol {
            return Some(c);
        }
        a = b;
        b = c;
    }
    None
}

pub fn lu_decompose(a: &mut Vec<Vec<f64>>) -> Vec<usize> {
    let n = a.len();
    let mut perm: Vec<usize> = (0..n).collect();
    for k in 0..n {
        let (pivot_row, _) = (k..n)
            .map(|i| (i, a[i][k].abs()))
            .max_by(|x, y| x.1.partial_cmp(&y.1).unwrap())
            .unwrap();
        a.swap(k, pivot_row);
        perm.swap(k, pivot_row);
        if a[k][k].abs() < 1e-15 {
            continue;
        }
        for i in (k + 1)..n {
            a[i][k] /= a[k][k];
            for j in (k + 1)..n {
                let akj = a[k][j];
                a[i][j] -= a[i][k] * akj;
            }
        }
    }
    perm
}

pub fn lu_solve(lu: &Vec<Vec<f64>>, perm: &[usize], b: &[f64]) -> Vec<f64> {
    let n = lu.len();
    let mut x: Vec<f64> = perm.iter().map(|&i| b[i]).collect();
    for i in 0..n {
        for j in 0..i {
            x[i] -= lu[i][j] * x[j];
        }
    }
    for i in (0..n).rev() {
        for j in (i + 1)..n {
            x[i] -= lu[i][j] * x[j];
        }
        x[i] /= lu[i][i];
    }
    x
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_secant_sqrt3() {
        let root = secant(|x| x * x - 3.0, 1.0, 2.0, 1e-10, 50).unwrap();
        assert!((root - 3.0_f64.sqrt()).abs() < 1e-9);
    }

    #[test]
    fn test_lerp_reexport() {
        assert!((lerp(0.0, 0.0, 1.0, 1.0, 0.5) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_lu_solve() {
        let mut a = vec![vec![2.0, 1.0], vec![5.0, 7.0]];
        let b = vec![11.0, 13.0];
        let perm = lu_decompose(&mut a);
        let x = lu_solve(&a, &perm, &b);
        assert!((2.0 * x[0] + x[1] - 11.0).abs() < 1e-8);
        assert!((5.0 * x[0] + 7.0 * x[1] - 13.0).abs() < 1e-8);
    }
}
