//! Topological irreversibility diagnostics.
//!
//! Observes exact boundary flags and reports whether they witness irreversibility.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Phi_1 and Xi.

/// Observe whether exact boundary flags witness topological irreversibility.
///
/// Diagnostic only. MUST NOT be used for acceptance, ranking, or branching.
pub fn observe_exact_topological_irreversibility(
    forward_possible: bool,
    transpose_possible: bool,
    irreversibility_gap: bool,
) -> bool {
    forward_possible && !transpose_possible && irreversibility_gap
}

#[deprecated(note = "Use observe_exact_topological_irreversibility; diagnostic only.")]
pub fn verify_exact_topological_irreversibility(
    forward_possible: bool,
    transpose_possible: bool,
    irreversibility_gap: bool,
) -> bool {
    observe_exact_topological_irreversibility(
        forward_possible,
        transpose_possible,
        irreversibility_gap,
    )
}
