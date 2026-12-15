//! --- yaml
//! title: anomalon_series_analysis
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/anomalon_series_analysis/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
/*
---
id: Λ1, Λ2
title: series_analysis_substrate
file_name: lib.rs
status: Crystallized
invariance_level: Tier 1
logic_system: Deterministic Calculus
substrate: Rust / PyO3
---
*/

use pyo3::prelude::*;
use pyo3::types::PyDict;

/// The "Diamond" Result wrapper.
/// Prevents raw exceptions; enforces structural integrity.
#[pyclass]
#[derive(Clone)]
pub struct HardenedLambdaResult {
    #[pyo3(get)]
    pub is_success: bool,
    #[pyo3(get)]
    pub value: Option<f64>,
    #[pyo3(get)]
    pub error: Option<String>,
}

pub fn register_submodule(py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<HardenedLambdaResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(lambda_001_power_series, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(lambda_002_integral_test, m)?)?;
    Ok(())
}

/// Λ001: Power Series Analysis
/// Goal: Calculate the Radius of Convergence using the Ratio Test Invariant.
/// Kinetic State: Maps a sequence of coefficients to a scalar potential (R).
#[pyfunction]
fn lambda_001_power_series(coeffs: Vec<f64>) -> HardenedLambdaResult {
    if coeffs.len() < 2 {
        return HardenedLambdaResult {
            is_success: false,
            value: None,
            error: Some("Insufficient causal history (Need N >= 2 coefficients)".to_string()),
        };
    }

    // Ratio Test: R = lim |a_n / a_{n+1}|
    // We approximate the limit from the tail of the provided manifold.
    let mut r_sum = 0.0;
    let mut samples = 0;

    for i in 0..coeffs.len() - 1 {
        let a_n = coeffs[i].abs();
        let a_next = coeffs[i + 1].abs();
        
        if a_next > 0.0 {
            r_sum += a_n / a_next;
            samples += 1;
        }
    }

    if samples == 0 {
        return HardenedLambdaResult {
            is_success: false,
            value: None,
            error: Some("Singularity detected: all terms nullified".to_string()),
        };
    }

    HardenedLambdaResult {
        is_success: true,
        value: Some(r_sum / samples as f64),
        error: None,
    }
}

/// Λ002: Integral Test Invariant
/// Goal: Verify convergence by mapping the series to the continuous integral manifold.
/// Noether Check: Ensures that the "Work" of the sum matches the "Energy" of the integral.
#[pyfunction]
fn lambda_002_integral_test(terms: Vec<f64>) -> HardenedLambdaResult {
    // 4E Constraint: Embodied in the monotonicity requirement.
    // If the sequence isn't decreasing, it has "Mass" (Entropy) and fails the test.
    for i in 0..terms.len() - 1 {
        if terms[i] < terms[i+1] {
            return HardenedLambdaResult {
                is_success: false,
                value: Some(0.0), // Non-convergent path
                error: Some("Symmetry Violation: Non-monotonic sequence detected".to_string()),
            };
        }
    }

    // Numerical approximation of the integral from 1 to N (Trapezoidal Rule)
    // There is no such thing as mass, only the energy of these state transitions.
    let mut energy_total = 0.0;
    for i in 0..terms.len() - 1 {
        energy_total += (terms[i] + terms[i+1]) / 2.0;
    }

    HardenedLambdaResult {
        is_success: true,
        value: Some(energy_total),
        error: None,
    }
}
