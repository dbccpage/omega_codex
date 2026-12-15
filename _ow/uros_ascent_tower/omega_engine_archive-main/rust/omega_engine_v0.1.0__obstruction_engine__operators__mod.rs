//! # Operator Taxonomy
//!
//! Three categories of pure 1-ops on Obstructions:
//!
//! - **Lambda**: Structure-preserving, Φ non-increasing morphism
//! - **Reducer**: Structure-reducing, idempotent retraction
//! - **Transform**: Structure-transforming, invertible isomorphism
//!
//! All operators are `Send + Sync`, pure, and deterministic.
//! The Meta spine (Meta-00..10) observes and classifies their effects.

pub mod encoders;
pub mod lambdas;
pub mod reducers;
// pub mod transforms;
pub mod transport;

pub mod codensity;
