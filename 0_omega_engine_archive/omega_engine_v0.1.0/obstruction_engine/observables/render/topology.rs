//! Topological rendering utilities.
//!
//! Converts diagnostic topology classifications into human-readable descriptions.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Phi_1 and Xi.

use crate::obstruction_engine::observables::topology_lift::TopologicalSpace;

/// Render a human-readable description of a topology basis.
///
/// Diagnostic only.
pub fn render_basis_description(space_type: &TopologicalSpace) -> String {
    match space_type {
        TopologicalSpace::Discrete => "All singleton sets".to_string(),
        TopologicalSpace::Metric => "Open balls B(x, r) = { y : d(x,y) < r }".to_string(),
        TopologicalSpace::Hausdorff => "Separating neighborhoods for distinct points".to_string(),
        TopologicalSpace::CompactHausdorff => {
            "Finite subcover exists for every open cover".to_string()
        }
        _ => "Standard basis".to_string(),
    }
}

#[deprecated(note = "Use render_basis_description; rendering only.")]
pub fn get_basis_description(space_type: &TopologicalSpace) -> String {
    render_basis_description(space_type)
}
