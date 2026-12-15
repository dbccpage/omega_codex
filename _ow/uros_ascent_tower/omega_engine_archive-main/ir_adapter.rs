//! IR adapter trait.
//!
//! Pure representation lift: IR → canonical algebra object.
//!
//! MUST NOT:
//! - perform validation branching
//! - encode heuristics
//! - inject metrics or scores
//! - influence acceptance or control flow
//!
//! Adapters are TOTAL functions.

use crate::obstruction_engine::types::ir::IR;
use serde::Serialize;

#[derive(Debug, thiserror::Error)]
pub enum AdapterError {
    #[error("IR conversion failed: {0}")]
    ConversionFailed(String),
}

/// Pure adapter: IR → Output
///
/// NOTE:
/// - Prefer total mappings (no failure).
/// - If failure is unavoidable, it MUST NOT be used for control decisions.
pub trait IrAdapter {
    type Output: Clone + Serialize;

    /// Lift IR into a canonical representation.
    ///
    /// SHOULD be total whenever possible.
    fn lift(ir: &IR) -> Result<Self::Output, AdapterError>;
}
