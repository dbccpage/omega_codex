use crate::obstruction_engine::operators::transforms::transform_xor_mask::XorMaskTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum XorMaskAdmissibilityViolation {
    /// Mask value of 0 acts as a degenerate identity transform.
    DegenerateIdentityMask,
}

/// Explicit validator for XorMaskTransform constraints.
pub fn validate_xor_mask_structural_admissibility(
    op: &XorMaskTransform,
) -> Result<(), XorMaskAdmissibilityViolation> {
    // mask == 0 produces identity behavior and is excluded by canonical-form rules
    if op.mask == 0 {
        return Err(XorMaskAdmissibilityViolation::DegenerateIdentityMask);
    }

    Ok(())
}
