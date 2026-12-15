//! Frustration diagnostic rendering.
//!
//! Converts diagnostic metrics into human-readable descriptions.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Phi_1 and Xi.

/// Render a diagnostic summary of frustrated edges.
pub fn render_ring3_diagnostic(frustrated_edge_count: usize, total_vertices: usize) -> String {
    format!(
        "Localized {} frustrated edges across {} vertices.",
        frustrated_edge_count, total_vertices
    )
}

#[deprecated(note = "Use render_ring3_diagnostic; rendering only.")]
pub fn generate_ring3_diagnostic(frustrated_edge_count: usize, total_vertices: usize) -> String {
    render_ring3_diagnostic(frustrated_edge_count, total_vertices)
}
