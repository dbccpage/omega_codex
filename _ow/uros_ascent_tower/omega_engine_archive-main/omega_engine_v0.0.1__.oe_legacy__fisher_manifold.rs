
use super::info_geo::{fisher_information, natural_gradient_full_nd};

pub fn evaluate_metric<F>(step_tolerance: f64, probs_fn: F, theta: &[f64]) -> Vec<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    fisher_information(probs_fn, theta, step_tolerance)
}

pub fn compose_descent<F>(
    step_tolerance: f64,
    probs_fn: F,
    theta: &[f64],
    euclidean_grad: &[f64],
) -> Option<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let fisher_matrix = evaluate_metric(step_tolerance, probs_fn, theta);

    natural_gradient_full_nd(&fisher_matrix, euclidean_grad)
}

pub fn verify_h1_invariant(dimension: usize, matrix: &[Vec<f64>]) -> bool {
    if matrix.len() != dimension {
        return false;
    }

    let mut defect_tensor = Vec::with_capacity(dimension * dimension);
    for i in 0..dimension {
        for j in 0..dimension {
            defect_tensor.push(matrix[i][j] - matrix[j][i]);
        }
    }

    let symmetry_obstruction =
        crate::ascent::algebra::lambdas::l003_1::norm::linf_norm(&defect_tensor);

    symmetry_obstruction <= 1e-10
}
