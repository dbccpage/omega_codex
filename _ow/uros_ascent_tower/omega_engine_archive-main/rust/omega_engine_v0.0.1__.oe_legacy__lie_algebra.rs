
pub fn lie_bracket(a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>) -> Vec<Vec<f64>> {
    let n = a.len();
    let mut r = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                r[i][j] += a[i][k] * b[k][j] - b[i][k] * a[k][j];
            }
        }
    }
    r
}

pub fn killing_form_trace(adj_x: &Vec<Vec<f64>>, adj_y: &Vec<Vec<f64>>) -> f64 {
    let n = adj_x.len();
    (0..n)
        .map(|i| (0..n).map(|k| adj_x[i][k] * adj_y[k][i]).sum::<f64>())
        .sum()
}

pub fn jacobi_residual(x: &Vec<Vec<f64>>, y: &Vec<Vec<f64>>, z: &Vec<Vec<f64>>) -> f64 {
    let xy_z = lie_bracket(&lie_bracket(x, y), z);
    let yz_x = lie_bracket(&lie_bracket(y, z), x);
    let zx_y = lie_bracket(&lie_bracket(z, x), y);
    let n = x.len();
    let mut sum = 0.0;
    for i in 0..n {
        for j in 0..n {
            sum += (xy_z[i][j] + yz_x[i][j] + zx_y[i][j]).powi(2);
        }
    }
    sum.sqrt()
}

pub fn sl2_generators() -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let e = vec![vec![0., 1.], vec![0., 0.]];
    let f = vec![vec![0., 0.], vec![1., 0.]];
    let h = vec![vec![1., 0.], vec![0., -1.]];
    (e, f, h)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_sl2_jacobi() {
        let (e, f, h) = sl2_generators();
        assert!(jacobi_residual(&e, &f, &h) < 1e-10);
    }
}
