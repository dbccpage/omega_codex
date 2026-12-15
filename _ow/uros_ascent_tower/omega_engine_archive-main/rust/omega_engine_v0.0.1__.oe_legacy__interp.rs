
pub fn lerp(x0: f64, y0: f64, x1: f64, y1: f64, x: f64) -> f64 {
    y0 + (y1 - y0) * (x - x0) / (x1 - x0)
}

pub fn lagrange(xs: &[f64], ys: &[f64], x: f64) -> f64 {
    let n = xs.len();
    (0..n)
        .map(|i| {
            let li: f64 = (0..n)
                .filter(|&j| j != i)
                .map(|j| (x - xs[j]) / (xs[i] - xs[j]))
                .product();
            ys[i] * li
        })
        .sum()
}

pub fn barycentric_weights(xs: &[f64]) -> Vec<f64> {
    let n = xs.len();
    let mut w = vec![1.0f64; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                w[i] /= xs[i] - xs[j];
            }
        }
    }
    w
}

pub fn barycentric_eval(xs: &[f64], ys: &[f64], ws: &[f64], x: f64) -> f64 {
    let n = xs.len();
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        let d = x - xs[i];
        if d.abs() < 1e-15 {
            return ys[i];
        } // exactly at a node
        let t = ws[i] / d;
        num += t * ys[i];
        den += t;
    }
    num / den
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lerp_midpoint() {
        assert!((lerp(0.0, 0.0, 1.0, 1.0, 0.5) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_lagrange_quadratic() {
        let xs = [0.0, 1.0, 2.0];
        let ys = [1.0, 0.0, 1.0];
        let y = lagrange(&xs, &ys, 1.5);
        assert!((y - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_barycentric_matches_lagrange() {
        let xs = [0.0, 1.0, 2.0, 3.0];
        let ys = [1.0, 4.0, 9.0, 16.0]; // x² + 1 shifted?  actually just f(x)=(x+1)²
        let ws = barycentric_weights(&xs);
        for &xi in &[0.5, 1.5, 2.5] {
            let lag = lagrange(&xs, &ys, xi);
            let bary = barycentric_eval(&xs, &ys, &ws, xi);
            assert!((lag - bary).abs() < 1e-8);
        }
    }
}
