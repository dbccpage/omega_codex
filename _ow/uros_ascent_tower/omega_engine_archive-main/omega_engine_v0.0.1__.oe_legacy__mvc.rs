
use crate::ascent::lambdas::l005::diff::deriv2;

pub fn divergence<F>(field: F, x: &[f64], h: f64) -> f64
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let n = x.len();
    let mut div = 0.0;
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    let fx = field(x);
    let _ = fx; // ensure same dimension
    for i in 0..n {
        xp[i] += h;
        xm[i] -= h;
        let fp = field(&xp);
        let fm = field(&xm);
        div += (fp[i] - fm[i]) / (2.0 * h);
        xp[i] = x[i];
        xm[i] = x[i];
    }
    div
}

pub fn curl3<F>(field: F, x: &[f64; 3], h: f64) -> [f64; 3]
where
    F: Fn(&[f64]) -> [f64; 3],
{
    let pd = |xi: usize, fi: usize| {
        let mut xp = x.to_vec();
        let mut xm = x.to_vec();
        xp[xi] += h;
        xm[xi] -= h;
        (field(&xp)[fi] - field(&xm)[fi]) / (2.0 * h)
    };
    [
        pd(1, 2) - pd(2, 1), // ∂F₃/∂y - ∂F₂/∂z
        pd(2, 0) - pd(0, 2), // ∂F₁/∂z - ∂F₃/∂x
        pd(0, 1) - pd(1, 0), // ∂F₂/∂x - ∂F₁/∂y
    ]
}

pub fn laplacian<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> f64 {
    let n = x.len();
    let mut lap = 0.0;
    for i in 0..n {
        let fi = |xi: f64| {
            let mut xv = x.to_vec();
            xv[i] = xi;
            f(&xv)
        };
        lap += deriv2(fi, x[i], h);
    }
    lap
}

pub fn directional<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], v: &[f64], h: f64) -> f64 {
    let xp: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi + h * vi).collect();
    let xm: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi - h * vi).collect();
    (f(&xp) - f(&xm)) / (2.0 * h)
}

pub fn hessian<F: Fn(&[f64]) -> f64 + Copy>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let n = x.len();
    let mut h_mat = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            if i == j {
                let _fi = |xi: f64| {
                    let mut xv = x.to_vec();
                    xv[i] = xi;
                    f(&xv)
                };
                let fi_center = f(x);
                let mut xp = x.to_vec();
                xp[i] += h;
                let mut xm = x.to_vec();
                xm[i] -= h;
                h_mat[i][j] = (f(&xp) - 2.0 * fi_center + f(&xm)) / (h * h);
            } else {
                let mut xpp = x.to_vec();
                xpp[i] += h;
                xpp[j] += h;
                let mut xpm = x.to_vec();
                xpm[i] += h;
                xpm[j] -= h;
                let mut xmp = x.to_vec();
                xmp[i] -= h;
                xmp[j] += h;
                let mut xmm = x.to_vec();
                xmm[i] -= h;
                xmm[j] -= h;
                h_mat[i][j] = (f(&xpp) - f(&xpm) - f(&xmp) + f(&xmm)) / (4.0 * h * h);
            }
        }
    }
    h_mat
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_laplacian_x2_y2() {
        let lap = laplacian(|x| x[0] * x[0] + x[1] * x[1], &[1.0, 1.0], 1e-4);
        assert!((lap - 4.0).abs() < 0.01);
    }

    #[test]
    fn test_divergence_radial() {
        let div = divergence(|x| x.to_vec(), &[1.0, 1.0, 1.0], 1e-5);
        assert!((div - 3.0).abs() < 1e-7);
    }
}
