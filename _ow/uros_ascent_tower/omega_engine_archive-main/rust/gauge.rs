//! Gauge optimization diagnostic rendering.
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

/// Render a diagnostic summary of gauge optimization behavior.
///
/// The `tolerance` parameter is for display text selection only.
/// MUST NOT be repurposed as a decision gate or acceptance threshold.
pub fn render_ring2_diagnostic(
    tv_initial: f64,
    tv_best: f64,
    reduction_fraction: f64,
    tolerance: f64,
) -> String {
    if tv_best <= tolerance {
        "Gauge optimization removed all sign variation.".to_string()
    } else if reduction_fraction > 0.0 {
        format!(
            "Gauge optimization reduced total variation from {:.3} to {:.3}.",
            tv_initial, tv_best
        )
    } else {
        format!("Gauge optimization could not improve TV={:.3}.", tv_initial)
    }
}

#[deprecated(note = "Use render_ring2_diagnostic; rendering only.")]
pub fn generate_ring2_diagnostic(
    tv_initial: f64,
    tv_best: f64,
    reduction_fraction: f64,
    tolerance: f64,
) -> String {
    render_ring2_diagnostic(tv_initial, tv_best, reduction_fraction, tolerance)
}
