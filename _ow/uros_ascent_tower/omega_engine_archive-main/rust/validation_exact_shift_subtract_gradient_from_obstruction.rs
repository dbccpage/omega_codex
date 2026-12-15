// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_exact_shift_subtract_gradient_from_obstruction.rs bytes=877 sha256=a4cdbe11bf3758dfa0475e1993d665ba085fba57670cb48e983ef18610d2c636
use crate::obstruction_engine::engine::action_exact_shift::ExactShiftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExactShiftAdmissibilityViolation {
    /// Gradient vector is empty — no meaningful transformation can occur.
    EmptyGradient,
    /// All gradient components are zero — produces degenerate identity behavior.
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_exact_shift_subtract_gradient_from_obstruction.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_exact_shift_subtract_gradient_from_obstruction.rs bytes=867 sha256=6056d0ace5190361fc8cc318f4196e9dbe161328e85c7ce38fa71a4190019a50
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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_exact_shift_subtract_gradient_from_obstruction.rs
