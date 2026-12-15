//! Cohomology Group — Layer 3 of the algebra tower.
//!
//! Represents Hⁿ(X; A) = Zⁿ / Bⁿ as an algebraic object.
//! Cocycles mod coboundaries.

// ============================================================================
// CohomologyGroup
// ============================================================================

/// A finite cohomology group in degree n over coefficient type A.
///
/// Stores representatives of cocycle and coboundary classes.
/// Hⁿ = ker(δⁿ) / im(δⁿ⁻¹).
#[derive(Debug, Clone, PartialEq)]
pub struct CohomologyGroup<A: Clone + PartialEq> {
    pub degree: i32,
    pub cocycle_representatives: Vec<A>,
    pub coboundary_representatives: Vec<A>,
}

impl<A: Clone + PartialEq> CohomologyGroup<A> {
    /// Is the cohomology group trivial (all cocycles are coboundaries)?
    pub fn is_trivial(&self) -> bool {
        self.cocycle_representatives
            .iter()
            .all(|z| self.coboundary_representatives.contains(z))
    }

    /// Rank of the cohomology group (number of non-coboundary cocycles).
    pub fn rank(&self) -> usize {
        self.cocycle_representatives
            .iter()
            .filter(|z| !self.coboundary_representatives.contains(z))
            .count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trivial_cohomology() {
        let h = CohomologyGroup {
            degree: 1,
            cocycle_representatives: vec![0i64, 1],
            coboundary_representatives: vec![0, 1],
        };
        assert!(h.is_trivial());
        assert_eq!(h.rank(), 0);
    }

    #[test]
    fn nontrivial_cohomology() {
        let h = CohomologyGroup {
            degree: 2,
            cocycle_representatives: vec![1i64, 2, 3],
            coboundary_representatives: vec![1],
        };
        assert!(!h.is_trivial());
        assert_eq!(h.rank(), 2); // 2, 3 are non-coboundary
    }

    #[test]
    fn empty_cocycles_is_trivial() {
        let h: CohomologyGroup<i64> = CohomologyGroup {
            degree: 0,
            cocycle_representatives: vec![],
            coboundary_representatives: vec![],
        };
        assert!(h.is_trivial());
        assert_eq!(h.rank(), 0);
    }

    #[test]
    fn clone_and_eq_roundtrip() {
        let h = CohomologyGroup {
            degree: 3,
            cocycle_representatives: vec![42i64],
            coboundary_representatives: vec![],
        };
        assert_eq!(h, h.clone());
    }
}
