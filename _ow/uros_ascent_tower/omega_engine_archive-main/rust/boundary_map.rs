//! Boundary Map — Layer 3 of the algebra tower.
//!
//! Connecting maps in long exact sequences.
//! δ: Hⁿ(B; A) → Hⁿ⁺¹(B; C) — the obstruction map.

// ============================================================================
// BoundaryMap
// ============================================================================

/// A boundary (connecting) map between cohomology groups.
///
/// In a long exact sequence:
///   ... → Hⁿ(X; A) → Hⁿ(X; B) → Hⁿ(X; C) → Hⁿ⁺¹(X; A) → ...
///                                    ^^^^^^^^^
///                                  boundary map δ
///
/// Law: δ is a group homomorphism.
pub trait BoundaryMap {
    type Domain: Clone + PartialEq;
    type Codomain: Clone + PartialEq;

    /// Apply the connecting homomorphism.
    fn delta(&self, x: &Self::Domain) -> Self::Codomain;

    /// The degree shift of this boundary map.
    fn degree_shift(&self) -> i32;
}

// ============================================================================
// Concrete: trivial boundary map
// ============================================================================

/// A boundary map that sends everything to zero.
pub struct ZeroBoundaryMap;

impl BoundaryMap for ZeroBoundaryMap {
    type Domain = i64;
    type Codomain = i64;

    fn delta(&self, _x: &i64) -> i64 {
        0
    }
    fn degree_shift(&self) -> i32 {
        1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_boundary_map_is_zero() {
        let bm = ZeroBoundaryMap;
        assert_eq!(bm.delta(&42), 0);
        assert_eq!(bm.delta(&0), 0);
    }

    #[test]
    fn zero_boundary_map_degree_shift() {
        assert_eq!(ZeroBoundaryMap.degree_shift(), 1);
    }

    #[test]
    fn boundary_map_trait_exists() {
        fn _assert_bm<B: BoundaryMap>() {}
    }
}
