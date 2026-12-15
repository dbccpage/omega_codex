
use super::fixed_point::{brouwer_fixed_point, SimplexPoint};

pub fn extract_fixed_point<F>(
    dimension: usize,
    tolerance: f64,
    max_iterations: u32,
    continuous_mapping: F,
) -> Option<Vec<f64>>
where
    F: Fn(&[f64]) -> Vec<f64> + Sync + Send,
{
    let simplicial_mapper = |sp: &SimplexPoint| -> SimplexPoint {
        let next_coords = continuous_mapping(&sp.coords);
        SimplexPoint::new(next_coords)
    };

    let result = brouwer_fixed_point(simplicial_mapper, dimension, tolerance, max_iterations);

    if result.converged {
        Some(result.point.coords)
    } else {
        None // Oscillatory or non-contractive geometry detected
    }
}
