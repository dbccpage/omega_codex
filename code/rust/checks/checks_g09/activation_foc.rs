//! Binary64 compatibility port of LGGR I's activation_density_foc.
//! This belongs to the repository check crate, not the exact mathematical kernel.
//! It tests a residual against a strict tolerance; it does not detect an optimum.
//! Preserve the source operation order and IEEE comparisons, including NaN/infinity.

pub const DEFAULT_TOLERANCE: f64 = 1e-4;

/// Same argument order and default tolerance as the archived Python helper.
pub fn activation_density_foc(
    defect: f64,
    capability_derivative: f64,
    defect_derivative: f64,
    capability: f64,
) -> bool {
    activation_density_foc_with_tolerance(
        defect,
        capability_derivative,
        defect_derivative,
        capability,
        DEFAULT_TOLERANCE,
    )
}

/// The source performs two separately rounded products, subtraction, absolute
/// value and a strict comparison. Do not replace this by a fused operation or
/// silently add finite/range/positive-tolerance admission checks.
pub fn activation_density_foc_with_tolerance(
    defect: f64,
    capability_derivative: f64,
    defect_derivative: f64,
    capability: f64,
    tolerance: f64,
) -> bool {
    let lhs = capability_derivative * (1.0 - defect);
    let rhs = capability * defect_derivative;
    (lhs - rhs).abs() < tolerance
}
