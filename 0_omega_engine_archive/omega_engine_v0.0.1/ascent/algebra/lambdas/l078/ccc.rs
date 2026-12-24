//! --- yaml
//! title: l078_ccc
//! file_name: l078_ccc.rs
//! file_location: omega_core/src/ascent/lambdas/l078_ccc.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! absorbed_components:
//!   - heyting.rs
//!   - monoid.rs
//!
//! content_hash: 315022c95794fbdfd3a365aaa1f63efdb6c47650fcfead5b199c66246e0e53cc
//! version: 1
//! ---
//! Cartesian Closed Categories and Heyting Algebra (absorbed heyting.rs, monoid.rs).
//!
//! HeytingAlgebra, HeytingValue, ContextTruth, and all impls are canonical in
//! `l096::heyting`. This module re-exports them to preserve backwards compatibility.

// Canonical Heyting types live in l096::heyting (single source of truth).
pub use crate::ascent::lambdas::l096::heyting::{ContextTruth, HeytingAlgebra, HeytingValue};

// ---------------------------------------------------------------------------
// Monoid Algebra (absorbed from catkit/monoid.rs per RULE 028.1)
// Canonical home: Lambda 78 — Cartesian Closed Categories
// ---------------------------------------------------------------------------

pub trait Monoid: Sized {
    fn empty() -> Self;
    fn append(self, other: Self) -> Self;
}

impl<T> Monoid for Vec<T> {
    #[inline]
    fn empty() -> Self {
        Vec::new()
    }
    #[inline]
    fn append(mut self, other: Self) -> Self {
        self.extend(other);
        self
    }
}

impl Monoid for String {
    #[inline]
    fn empty() -> Self {
        String::new()
    }
    #[inline]
    fn append(mut self, other: Self) -> Self {
        self.push_str(&other);
        self
    }
}

#[cfg(test)]
mod monoid_tests {
    use super::*;

    fn check_monoid_laws<M: Monoid + PartialEq + Clone + std::fmt::Debug>(a: M, b: M, c: M) {
        assert_eq!(
            M::empty().append(a.clone()),
            a.clone(),
            "Left identity failed"
        );
        assert_eq!(
            a.clone().append(M::empty()),
            a.clone(),
            "Right identity failed"
        );
        let left = a.clone().append(b.clone()).append(c.clone());
        let right = a.clone().append(b.clone().append(c.clone()));
        assert_eq!(left, right, "Associativity failed");
    }

    #[test]
    fn test_vec_monoid_laws() {
        check_monoid_laws::<Vec<i32>>(vec![1, 2], vec![3], vec![4, 5, 6]);
    }

    #[test]
    fn test_string_monoid_laws() {
        check_monoid_laws::<String>("hello".into(), " ".into(), "world".into());
    }
}

pub fn uros_pullback_and_product(
    p: crate::ascent::lambdas::l151::uros::TypesToposPresheaf,
) -> crate::ascent::lambdas::l151::uros::MetaTrans {
    // Replaces join_taxonomy_unified.rs
    crate::ascent::lambdas::l151::uros::MetaTrans::new(p)
}
