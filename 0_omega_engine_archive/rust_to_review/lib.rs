//! HoTT-facing spine for the Omega tower.
//!
//! This crate encodes the type-theoretic reading of the tower:
//! difference is primitive, sameness is certified zero-difference, authority is
//! an inhabited dependent type, and terminalization is an eliminator into
//! authority/refusal outcomes. It is a finite record layer, not a proof
//! assistant kernel.

pub mod difference;
pub mod identity;
pub mod primitive_difference;
pub mod tower;
pub mod truncation;

pub use tower::{HottLayerView, HottTower, OmegaLayer};
pub mod a_infinity;
pub mod quasi_category;
pub mod substitution;
