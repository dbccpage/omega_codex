// Validation: Support Operations — disjoint support laws.

use crate::obstruction_engine::algebra::linear::support_operations::{
    merge_disjoint, project_to_support, split_by_indices,
};
use std::collections::HashSet;

#[derive(Debug, Clone, PartialEq)]
pub enum SupportViolation {
    MergeCommutativityFailed,
    SplitRecombinationFailed,
    ProjectionIdempotenceFailed,
}

pub fn validate_support_laws(
    vectors: &[Vec<f64>],
    subsets: &[HashSet<usize>],
) -> Result<(), SupportViolation> {
    
    // Merge commutativity for disjoint vectors
    vectors.iter().try_for_each(|x| {
        vectors.iter().try_for_each(|y| {
            if let Some(mxy) = merge_disjoint(x, y) {
                if let Some(myx) = merge_disjoint(y, x) {
                    return (mxy == myx)
                        .then_some(())
                        .ok_or(SupportViolation::MergeCommutativityFailed);
                }
            }
            Ok(())
        })
    })?;

    // Split recombination
    vectors.iter().try_for_each(|x| {
        subsets.iter().try_for_each(|indices| {
            let (xs, xsc) = split_by_indices(x, indices);
            let recombined = merge_disjoint(&xs, &xsc).unwrap();
            (recombined == *x)
                .then_some(())
                .ok_or(SupportViolation::SplitRecombinationFailed)
        })
    })?;

    // Projection idempotence
    let thresh = 1e-4;
    vectors.iter().try_for_each(|x| {
        let p1 = project_to_support(x, thresh);
        let p2 = project_to_support(&p1, thresh);
        (p1 == p2)
            .then_some(())
            .ok_or(SupportViolation::ProjectionIdempotenceFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_support_ops_pass() {
        let vectors = vec![
            vec![1.0, 0.0, 2.0],
            vec![0.0, 3.0, 0.0],
        ];
        let subsets = vec![
            HashSet::from([0]),
            HashSet::from([1, 2]),
        ];
        assert!(validate_support_laws(&vectors, &subsets).is_ok());
    }
}
