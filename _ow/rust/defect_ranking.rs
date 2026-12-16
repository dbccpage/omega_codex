use crate::obstruction_engine::types::Obstruction;

pub const BOUNDARY_DEFECT_K_LIMIT: usize = 3;

pub fn compute_dominant_defects(obstruction: &Obstruction) -> (f64, Vec<usize>) {
    let mut magnitudes: Vec<(usize, f64)> = obstruction
        .delta()
        .iter()
        .enumerate()
        .map(|(index, value)| (index, value.abs()))
        .collect();

    magnitudes.sort_by(|left, right| {
        right
            .1
            .partial_cmp(&left.1)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let k = BOUNDARY_DEFECT_K_LIMIT.min(magnitudes.len());
    let boundary_defect: f64 = magnitudes.iter().take(k).map(|(_, value)| *value).sum();
    let dominant_indices: Vec<usize> = magnitudes.iter().take(k).map(|(index, _)| *index).collect();

    (boundary_defect, dominant_indices)
}
