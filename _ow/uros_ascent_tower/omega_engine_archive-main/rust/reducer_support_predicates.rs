use std::collections::HashSet;

/// Compute the support of a vector: {i : x[i] ≠ 0}.
pub fn support(x: &[f64]) -> HashSet<usize> {
    x.iter()
        .enumerate()
        .filter(|(_, &v)| v.abs() > f64::EPSILON)
        .map(|(i, _)| i)
        .collect()
}

/// Check if two vectors have disjoint support.
///
/// Returns true iff for all i: x[i] ≠ 0 implies y[i] = 0 (and vice versa).
pub fn disjoint_support(x: &[f64], y: &[f64]) -> bool {
    let supp_x = support(x);
    let supp_y = support(y);
    supp_x.is_disjoint(&supp_y)
}

/// Compute the overlap between two vectors' supports.
pub fn support_overlap(x: &[f64], y: &[f64]) -> HashSet<usize> {
    let supp_x = support(x);
    let supp_y = support(y);
    supp_x.intersection(&supp_y).copied().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_support_computation() {
        let x = vec![1.0, 0.0, 2.0, 0.0, -3.0];
        let supp = support(&x);
        assert_eq!(supp, HashSet::from([0, 2, 4]));
    }

    #[test]
    fn test_support_empty() {
        let x = vec![0.0, 0.0, 0.0];
        let supp = support(&x);
        assert!(supp.is_empty());
    }

    #[test]
    fn test_disjoint_support_true() {
        let x = vec![1.0, 0.0, 2.0, 0.0];
        let y = vec![0.0, 3.0, 0.0, 4.0];
        assert!(disjoint_support(&x, &y));
    }

    #[test]
    fn test_disjoint_support_false() {
        let x = vec![1.0, 0.0, 2.0, 0.0];
        let y = vec![0.0, 3.0, 1.0, 0.0];
        assert!(!disjoint_support(&x, &y));
    }

    #[test]
    fn test_support_overlap() {
        let x = vec![1.0, 2.0, 0.0, 3.0];
        let y = vec![0.0, 5.0, 6.0, 0.0];
        let overlap = support_overlap(&x, &y);
        assert_eq!(overlap, HashSet::from([1]));
    }
}
