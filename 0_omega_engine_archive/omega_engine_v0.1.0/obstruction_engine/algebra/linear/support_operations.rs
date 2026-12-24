use std::collections::HashSet;

pub fn disjoint_support(x: &[f64], y: &[f64]) -> bool {
    x.iter()
        .zip(y.iter())
        .all(|(&left, &right)| left == 0.0 || right == 0.0)
}

/// Merge two vectors with disjoint support.
///
/// For vectors x, y with disjoint support, computes x ⊕ y.
/// Returns None if supports are not disjoint or dimensions mismatch.
pub fn merge_disjoint(x: &[f64], y: &[f64]) -> Option<Vec<f64>> {
    if x.len() != y.len() {
        return None;
    }
    if !disjoint_support(x, y) {
        return None;
    }

    let merged: Vec<f64> = x
        .iter()
        .zip(y.iter())
        .map(|(&a, &b)| if a.abs() > f64::EPSILON { a } else { b })
        .collect();

    Some(merged)
}

/// Split a vector into two disjoint parts by index set.
pub fn split_by_indices(x: &[f64], indices: &HashSet<usize>) -> (Vec<f64>, Vec<f64>) {
    let x_s: Vec<f64> = x
        .iter()
        .enumerate()
        .map(|(i, &v)| if indices.contains(&i) { v } else { 0.0 })
        .collect();

    let x_sc: Vec<f64> = x
        .iter()
        .enumerate()
        .map(|(i, &v)| if !indices.contains(&i) { v } else { 0.0 })
        .collect();

    (x_s, x_sc)
}

/// Project a vector onto its support (zero out entries below threshold).
pub fn project_to_support(x: &[f64], threshold: f64) -> Vec<f64> {
    x.iter()
        .map(|&v| if v.abs() > threshold { v } else { 0.0 })
        .collect()
}

/// Check coordinate-wise additivity for the ℓ¹ norm.
///
/// Verifies: ||x ⊕ y||₁ = ||x||₁ + ||y||₁ when supp(x) ∩ supp(y) = ∅.
pub fn check_l1_coordinate_additivity(x: &[f64], y: &[f64], tol: f64) -> (bool, f64) {
    if !disjoint_support(x, y) {
        return (true, 0.0);
    }

    let merged = merge_disjoint(x, y).unwrap();
    let n_merged: f64 = merged.iter().map(|value| value.abs()).sum();
    let n_x: f64 = x.iter().map(|value| value.abs()).sum();
    let n_y: f64 = y.iter().map(|value| value.abs()).sum();

    let error = (n_merged - (n_x + n_y)).abs();
    (error < tol, error)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_merge_disjoint() {
        let x = vec![1.0, 0.0, 2.0, 0.0];
        let y = vec![0.0, 3.0, 0.0, 4.0];
        let merged = merge_disjoint(&x, &y).unwrap();
        assert_eq!(merged, vec![1.0, 3.0, 2.0, 4.0]);
    }

    #[test]
    fn test_merge_overlapping_fails() {
        let x = vec![1.0, 0.0, 2.0];
        let y = vec![0.0, 3.0, 1.0];
        assert!(merge_disjoint(&x, &y).is_none());
    }

    #[test]
    fn test_split_by_indices() {
        let x = vec![1.0, 2.0, 3.0, 4.0];
        let indices = HashSet::from([0, 2]);
        let (x_s, x_sc) = split_by_indices(&x, &indices);
        assert_eq!(x_s, vec![1.0, 0.0, 3.0, 0.0]);
        assert_eq!(x_sc, vec![0.0, 2.0, 0.0, 4.0]);
    }

    #[test]
    fn test_project_to_support() {
        let x = vec![1.0, 0.001, 2.0, 0.0001];
        let projected = project_to_support(&x, 0.01);
        assert_eq!(projected, vec![1.0, 0.0, 2.0, 0.0]);
    }

    #[test]
    fn test_l1_coordinate_additivity() {
        let x = vec![3.0, 0.0, 0.0];
        let y = vec![0.0, 4.0, 0.0];
        let (passes, error) = check_l1_coordinate_additivity(&x, &y, 1e-10);
        assert!(
            passes,
            "L1 must satisfy coordinate additivity, error={}",
            error
        );
    }
}
