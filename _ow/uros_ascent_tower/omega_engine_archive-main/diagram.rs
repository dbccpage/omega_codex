//! Diagram diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone)]
pub struct ExecutionClass {
    pub label: String,
}

#[derive(Debug, Clone)]
pub struct DiagramStructuralDiagnostic {
    pub unfolded_cell_count: usize,
    pub execution_class_count: usize,

    /// Removed integer H¹ count — use h₁ from solve_l1_hodge instead.
    pub execution_classes: Vec<ExecutionClass>,
}

#[deprecated(note = "Use DiagramStructuralDiagnostic; integer H¹ removed.")]
pub type DiagramStructuralReport = DiagramStructuralDiagnostic;
