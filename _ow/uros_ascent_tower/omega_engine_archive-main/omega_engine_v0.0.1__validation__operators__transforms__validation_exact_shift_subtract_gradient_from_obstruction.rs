use crate::engine::action_exact_shift::ExactShiftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExactShiftAdmissibilityViolation {
    /// Gradient vector is empty â€” no meaningful transformation can occur.
    EmptyGradient,
    /// All gradient components are zero â€” produces degenerate identity behavior.
    DegenerateIdentityGradient,
}

/// Explicit validator for ExactShiftTransform structural admissibility.
pub fn validate_exact_shift_structural_admissibility(
    op: &ExactShiftTransform,
) -> Result<(), ExactShiftAdmissibilityViolation> {
    if op.exact_gradient.is_empty() {
        return Err(ExactShiftAdmissibilityViolation::EmptyGradient);
    }
    if op.exact_gradient.iter().all(|v| *v == 0.0) {
        return Err(ExactShiftAdmissibilityViolation::DegenerateIdentityGradient);
    }
    Ok(())
}
