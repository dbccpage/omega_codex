
use nalgebra::{DMatrix, DVector};

pub fn l2_hodge_decomposition(
    d0: &DMatrix<f64>,
    delta: &DVector<f64>,
) -> (DVector<f64>, DVector<f64>) {
    let d0_t = d0.transpose();

    let delta_0 = &d0_t * d0;

    let rho = &d0_t * delta;

    let svd = delta_0.svd(true, true);

    let f = svd
        .solve(&rho, 1e-10)
        .unwrap_or_else(|_| DVector::zeros(d0.ncols()));

    let delta_ex = d0 * f;

    let delta_harm = delta - &delta_ex;

    (delta_ex, delta_harm)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l2_hodge_decomposition_triangle() {

        let mut d0 = DMatrix::<f64>::zeros(3, 3);
        d0[(0, 0)] = -1.0;
        d0[(0, 1)] = 1.0;
        d0[(1, 1)] = -1.0;
        d0[(1, 2)] = 1.0;
        d0[(2, 2)] = -1.0;
        d0[(2, 0)] = 1.0;

        let delta = DVector::from_vec(vec![1.0, 0.0, 0.0]);

        let (delta_ex, delta_harm) = l2_hodge_decomposition(&d0, &delta);

        assert!((delta_harm[0] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[1] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[2] - 1.0 / 3.0).abs() < 1e-10);

        for i in 0..3 {
            assert!((delta_ex[i] + delta_harm[i] - delta[i]).abs() < 1e-10);
        }
    }
}
