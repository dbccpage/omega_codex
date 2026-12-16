//! TransitionRef adapter.
//!
//! Pure data construction.
//! MUST NOT contain:
//! - validation logic
//! - decision logic
//! - metrics
//!
//! Adapters only perform representation translation.

use crate::obstruction_engine::types::discrete_bundle::{TransitionId, TransitionRef};

/// Adapter contract: Bundle DTO Adapter
/// Source Representation: (usize, usize, StringLike)
/// Target Representation: TransitionRef
/// Conversion Semantics: Deterministic injection of loose primitive fields into a canonical topological transition boundary.
/// Failure Contract: Infallible construction.
pub fn alloc_transition_ref(
    source: usize,
    target: usize,
    transition_id: impl Into<String>,
) -> TransitionRef {
    TransitionRef {
        source,
        target,
        transition_id: TransitionId(transition_id.into()),
    }
}
