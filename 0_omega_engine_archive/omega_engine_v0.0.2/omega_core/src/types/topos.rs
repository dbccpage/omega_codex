//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/topos.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Passive Topos / Presheaf manifold definitions.
//! No ASTs, no execution state, no function pointers. Strictly categorical.

use super::category::{Mor, Obj};
use std::collections::BTreeSet;

/// A covariant Functor from Category C -> Set (Passive representation)
pub trait Functor {
    type Element;
    fn map_obj(&self, obj: &Obj) -> BTreeSet<Self::Element>;
    fn map_mor(&self, mor: &Mor, element: &Self::Element) -> Option<Self::Element>;
}

/// A contravariant functor C^op -> Set.
/// Purely declarative, strictly passive payload mapping.
pub trait Presheaf {
    type Element: Clone + Eq + std::hash::Hash + Ord;

    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element>;
    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element>;
}

/// Generic, active-free Adjunction boundary between two Functors
pub trait Adjunction {
    type L: Functor;
    type R: Functor;
    // Passive bounds linking structural types
}
