//! Galois Connection — Layer 4 of the algebra tower.
//!
//! A Galois connection between posets (L, ≤) and (R, ≤) is a pair
//! of monotone maps (lower, upper) satisfying: lower(l) ≤ r ⟺ l ≤ upper(r).
//! Fundamental in topos theory — adjunctions between posets.

// ============================================================================
// GaloisConnection
// ============================================================================

/// A Galois connection: lower ⊣ upper between ordered types L and R.
///
/// Laws:
///   1. lower(l) ≤ r  ⟺  l ≤ upper(r)       (adjunction)
///   2. l ≤ upper(lower(l))                    (unit / closure)
///   3. lower(upper(r)) ≤ r                    (counit / kernel)
pub trait GaloisConnection {
    type Left: PartialOrd;
    type Right: PartialOrd;

    fn lower(&self, l: &Self::Left) -> Self::Right;
    fn upper(&self, r: &Self::Right) -> Self::Left;

    /// Law witness: l ≤ upper(lower(l)) — unit of the adjunction.
    fn check_unit(&self, l: &Self::Left) -> bool {
        let ul = self.upper(&self.lower(l));
        *l <= ul
    }

    /// Law witness: lower(upper(r)) ≤ r — counit of the adjunction.
    fn check_counit(&self, r: &Self::Right) -> bool {
        let lr = self.lower(&self.upper(r));
        lr <= *r
    }
}

// ============================================================================
// Concrete: Floor/Ceil connection between f64 and i64
// ============================================================================

/// Floor-ceiling Galois connection: ⌊·⌋ ⊣ embedding.
/// lower(x: i64) = x as f64, upper(r: f64) = ⌊r⌋
struct FloorConnection;

impl GaloisConnection for FloorConnection {
    type Left = i64;
    type Right = f64;

    fn lower(&self, l: &i64) -> f64 {
        *l as f64
    }
    fn upper(&self, r: &f64) -> i64 {
        r.floor() as i64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floor_connection_unit_holds() {
        let gc = FloorConnection;
        // l ≤ upper(lower(l)) = ⌊l as f64⌋ = l
        assert!(gc.check_unit(&5));
        assert!(gc.check_unit(&-3));
        assert!(gc.check_unit(&0));
    }

    #[test]
    fn floor_connection_counit_holds() {
        let gc = FloorConnection;
        // lower(upper(r)) = ⌊r⌋ as f64 ≤ r
        assert!(gc.check_counit(&3.7));
        assert!(gc.check_counit(&-1.5));
        assert!(gc.check_counit(&0.0));
    }

    #[test]
    fn floor_connection_roundtrip() {
        let gc = FloorConnection;
        assert_eq!(gc.upper(&gc.lower(&42)), 42);
    }

    #[test]
    fn floor_connection_fractional_upper() {
        let gc = FloorConnection;
        assert_eq!(gc.upper(&3.9), 3);
        assert_eq!(gc.upper(&-2.1), -3);
    }
}
