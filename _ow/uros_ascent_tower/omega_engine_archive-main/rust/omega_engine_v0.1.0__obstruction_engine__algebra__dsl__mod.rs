//! Syntax Layer: Expression DSL
//!
//! Free DSL construction, operation signatures, canonical hashing
//! and simplification, feature extraction, and notation rendering.
//! This is the syntax layer — not algebra itself, but the language
//! the algebra consumes.
pub mod dsl_signatures;
pub mod expr_features;
pub mod f_algebra;
pub mod free_dsl;
