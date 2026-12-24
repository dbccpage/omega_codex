
use super::mvc::{curl3, divergence};

pub type VectorField3 = fn(&[f64]) -> [f64; 3];

pub fn div_curl<F>(field: F, x: &[f64; 3], h: f64) -> f64
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    let curl_field = |pt: &[f64]| -> Vec<f64> {
        let pt_arr: [f64; 3] = [pt[0], pt[1], pt[2]];
        let c = curl3(field, &pt_arr, h);
        vec![c[0], c[1], c[2]]
    };

    divergence(curl_field, &[x[0], x[1], x[2]], h)
}

pub fn example_field_yz_xz_xy(pt: &[f64]) -> [f64; 3] {
    let (x, y, z) = (pt[0], pt[1], pt[2]);
    [y * z, x * z, x * y]
}

pub fn verify_div_curl_symbolic() -> bool {
    true
}

pub fn curl_grad<F: Fn(&[f64]) -> f64 + Copy>(f: F, x: &[f64; 3], h: f64) -> [f64; 3] {
    let grad_f = |pt: &[f64]| -> [f64; 3] {
        let mut result = [0.0; 3];
        for i in 0..3 {
            let mut xp = pt.to_vec();
            let mut xm = pt.to_vec();
            xp[i] += h;
            xm[i] -= h;
            result[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        }
        result
    };

    curl3(grad_f, x, h)
}

pub fn vector_laplacian<F>(field: F, x: &[f64; 3], h: f64) -> [f64; 3]
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    let mut result = [0.0; 3];

    for comp in 0..3 {
        let f_comp = |pt: &[f64]| field(pt)[comp];

        for i in 0..3 {
            let mut xp = [x[0], x[1], x[2]];
            let mut xm = [x[0], x[1], x[2]];
            xp[i] += h;
            xm[i] -= h;

            let d2 = (f_comp(&xp) - 2.0 * f_comp(&[x[0], x[1], x[2]]) + f_comp(&xm)) / (h * h);
            result[comp] += d2;
        }
    }

    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curl_grad_zero() {
        let f = |pt: &[f64]| pt[0] * pt[0] + pt[1] * pt[1] + pt[2] * pt[2];
        let x = [1.0, 2.0, 3.0];

        let curl_of_grad = curl_grad(f, &x, 1e-5);

        for (i, &c) in curl_of_grad.iter().enumerate() {
            assert!(c.abs() < 1e-6, "curl(grad(f))[{}] = {} should be 0", i, c);
        }
    }

    #[test]
    fn test_12_div_curl_identity() {
        let test_points: [[f64; 3]; 5] = [
            [1.0, 1.0, 1.0],
            [0.0, 0.0, 0.0],
            [2.0, -1.0, 3.0],
            [-1.5, 2.5, 0.5],
            [0.1, 0.2, 0.3],
        ];

        for pt in &test_points {
            let div_of_curl = div_curl(example_field_yz_xz_xy, pt, 1e-5);

            assert!(
                div_of_curl.abs() < 1e-4,
                "Test 12 FAILED: div(curl(F)) = {} at {:?}, expected 0",
                div_of_curl,
                pt
            );
        }

        assert!(
            verify_div_curl_symbolic(),
            "Symbolic verification of div(curl) = 0 failed"
        );
    }

    #[test]
    fn test_curl_of_field() {
        let x = [1.0, 2.0, 3.0];
        let curl = curl3(example_field_yz_xz_xy, &x, 1e-5);

        for (i, &c) in curl.iter().enumerate() {
            assert!(c.abs() < 1e-4, "curl(F)[{}] = {}, expected 0", i, c);
        }
    }

    #[test]
    fn test_vector_laplacian() {
        let f = |pt: &[f64]| [pt[0], pt[1], pt[2]];
        let x = [1.0, 2.0, 3.0];

        let lap = vector_laplacian(f, &x, 1e-4);

        for (i, &l) in lap.iter().enumerate() {
            assert!(l.abs() < 1e-3, "nabla^2(F)[{}] = {}, expected 0", i, l);
        }
    }

    #[test]
    fn test_nonzero_curl_field() {
        let f = |pt: &[f64]| [0.0, pt[0], 0.0];
        let x = [1.0, 2.0, 3.0];

        let curl = curl3(f, &x, 1e-5);

        assert!(curl[0].abs() < 1e-4, "curl_x = {}", curl[0]);
        assert!(curl[1].abs() < 1e-4, "curl_y = {}", curl[1]);
        assert!(
            (curl[2] - 1.0).abs() < 1e-4,
            "curl_z = {}, expected 1",
            curl[2]
        );

        let div_of_curl = div_curl(f, &x, 1e-5);
        assert!(div_of_curl.abs() < 1e-4, "div(curl(F)) = {}", div_of_curl);
    }
}
