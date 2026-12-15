
pub type Point = Vec<f64>;

pub type TangentVec = Vec<f64>;

pub fn metric_tensor_inner(g: &Vec<Vec<f64>>, u: &[f64], v: &[f64]) -> f64 {
    let n = u.len();
    (0..n)
        .flat_map(|i| (0..n).map(move |j| g[i][j] * u[i] * v[j]))
        .sum()
}

pub fn christoffel<G>(metric_fn: G, p: &[f64], h: f64) -> Vec<Vec<Vec<f64>>>
where
    G: Fn(&[f64]) -> Vec<Vec<f64>>,
{
    let n = p.len();
    let mut chr = vec![vec![vec![0.0; n]; n]; n];
    let _g = metric_fn(p);
    let mut dg = vec![vec![vec![0.0; n]; n]; n]; // dg[k][i][j] = ∂ₖgᵢⱼ
    for k in 0..n {
        let mut pp = p.to_vec();
        pp[k] += h;
        let mut pm = p.to_vec();
        pm[k] -= h;
        let gp = metric_fn(&pp);
        let gm = metric_fn(&pm);
        for i in 0..n {
            for j in 0..n {
                dg[k][i][j] = (gp[i][j] - gm[i][j]) / (2.0 * h);
            }
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                chr[k][i][j] = 0.5 * (dg[i][j][k] + dg[j][i][k] - dg[k][i][j]);
            }
        }
    }
    chr
}

pub fn geodesic_integrate<G>(
    metric_fn: G,
    p0: &[f64],
    v0: &[f64],
    dt: f64,
    n_steps: u32,
    h: f64,
) -> Vec<Point>
where
    G: Fn(&[f64]) -> Vec<Vec<f64>>,
{
    let n = p0.len();
    let mut p = p0.to_vec();
    let mut v = v0.to_vec();
    let mut path = vec![p.clone()];
    for _ in 0..n_steps {
        let chr = christoffel(&metric_fn, &p, h);
        let mut acc = vec![0.0f64; n];
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    acc[k] -= chr[k][i][j] * v[i] * v[j];
                }
            }
        }
        for i in 0..n {
            v[i] += dt * acc[i];
            p[i] += dt * v[i];
        }
        path.push(p.clone());
    }
    path
}

pub fn gauss_curvature<F: Fn(f64, f64) -> f64 + Copy>(f: F, x: f64, y: f64, h: f64) -> f64 {
    let fx = (f(x + h, y) - f(x - h, y)) / (2.0 * h);
    let fy = (f(x, y + h) - f(x, y - h)) / (2.0 * h);
    let fxx = (f(x + h, y) - 2.0 * f(x, y) + f(x - h, y)) / (h * h);
    let fyy = (f(x, y + h) - 2.0 * f(x, y) + f(x, y - h)) / (h * h);
    let fxy =
        (f(x + h, y + h) - f(x + h, y - h) - f(x - h, y + h) + f(x - h, y - h)) / (4.0 * h * h);
    (fxx * fyy - fxy * fxy) / (1.0 + fx * fx + fy * fy).powi(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gauss_curvature_sphere() {
        let f = |x: f64, y: f64| (1.0 - x * x - y * y).max(0.0).sqrt();
        let k = gauss_curvature(f, 0.0, 0.0, 1e-4);
        assert!((k - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_flat_christoffel() {
        let metric_fn = |_p: &[f64]| vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let chr = christoffel(metric_fn, &[0.0, 0.0], 1e-5);
        let total: f64 = chr
            .iter()
            .flat_map(|a| a.iter())
            .flat_map(|a| a.iter())
            .map(|x| x.abs())
            .sum();
        assert!(total < 1e-6);
    }
}
