// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_xor_mask.rs bytes=673 sha256=bc20baa7aaec036edb2e8fc3a4b10dd68fb93bb7827b124ce0516da82e15ff89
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_xor_mask.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_xor_mask.rs bytes=653 sha256=fc9e25e854704319c81d746c4bc6cfdceb43a02ac0a68a1a1ac9b25e2c47a37d
use crate::operators::transforms::transform_xor_mask::XorMaskTransform;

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
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_xor_mask.rs
