//! Trace distance for validated complete quantum density states.
use engine_functional::operator_theory::trace_norm_certificate::{
    trace_norm_enclosure, TraceNormError,
};
use engine_number_theory::rational::rq;

/// Certified distance for complete density operators, preserving coherences.
pub fn trace_distance_enclosure(
    rho: &crate::density_matrix::ExactDensityMatrix,
    sigma: &crate::density_matrix::ExactDensityMatrix,
    bits: u32,
) -> Result<engine_kernel::interval::Interval, TraceNormError> {
    Ok(trace_norm_enclosure(
        rho.as_operator().sub(sigma.as_operator())?.as_matrix(),
        bits,
    )?
    .mul_scalar(&rq(1, 2)))
}
