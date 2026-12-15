//! Pointed — Layer 4 of the algebra tower.
//!
//! A pointed type has a distinguished basepoint element.
//! Foundation for pointed sets, based spaces, sheaves with global sections,
//! and homotopy groups of toposes.

// ============================================================================
// Pointed
// ============================================================================

/// A type with a distinguished basepoint.
///
/// Laws:
///   1. basepoint() is a fixed element (idempotent: basepoint() == basepoint())
///   2. (no further algebraic laws — pointedness is purely structural)
pub trait Pointed: Sized {
    fn basepoint() -> Self;
}

// ============================================================================
// Concrete implementations
// ============================================================================

impl Pointed for i64 {
    fn basepoint() -> Self {
        0
    }
}

impl Pointed for f64 {
    fn basepoint() -> Self {
        0.0
    }
}

impl Pointed for bool {
    fn basepoint() -> Self {
        false
    }
}

impl Pointed for () {
    fn basepoint() -> Self {
        ()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basepoint_idempotent_i64() {
        assert_eq!(i64::basepoint(), i64::basepoint());
    }

    #[test]
    fn basepoint_idempotent_f64() {
        assert_eq!(f64::basepoint(), f64::basepoint());
    }

    #[test]
    fn basepoint_idempotent_bool() {
        assert_eq!(bool::basepoint(), bool::basepoint());
        assert_eq!(bool::basepoint(), false);
    }

    #[test]
    fn basepoint_idempotent_unit() {
        assert_eq!(<()>::basepoint(), ());
    }

    #[test]
    fn i64_basepoint_is_zero() {
        assert_eq!(i64::basepoint(), 0);
    }
}
