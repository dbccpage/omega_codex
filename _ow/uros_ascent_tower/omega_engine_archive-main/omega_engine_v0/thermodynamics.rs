//! --- yaml
//! title: thermodynamics
//! file_name: thermodynamics.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/thermodynamics.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use flate2::write::ZlibEncoder;
use flate2::Compression;
use std::io::Write;

/// THERMODYNAMICS ENGINE (PHYSICS KERNEL)
/// Implements Variational Free Energy and Kolmogorov Complexity checks.
/// Ref: "The Thermodynamic Gate" (Source 631, 1092).

/// Calculates the Kolmogorov Complexity Proxy (Compression Ratio).
/// Returns a value between 0.0 (highly compressible/repetitive) and >1.0 (high entropy/random).
/// Formula: kappa = |zlib(utf8(s))| / |utf8(s)|
pub fn calculate_kolmogorov_proxy(input: &str) -> f64 {
    let bytes = input.as_bytes();
    if bytes.is_empty() { return 0.0; }

    let mut encoder = ZlibEncoder::new(Vec::new(), Compression::best());
    // Write all bytes to the encoder
    match encoder.write_all(bytes) {
        Ok(_) => {},
        Err(_) => return 0.0, // Should not happen with Vec writer
    }
    
    // Finish compression
    let compressed_bytes = match encoder.finish() {
        Ok(b) => b,
        Err(_) => return 0.0,
    };

    // Ratio: Compressed Size / Raw Size
    // Low value (< 0.15) = Model Collapse / Repetitive Goo.
    // High value (> 0.8) = Potentially High Entropy / Randomness.
    (compressed_bytes.len() as f64) / (bytes.len() as f64)
}


/// Variational Free Energy (VFE) Calculator
/// Implements F = Complexity - Accuracy
/// Source: Friston 2010 (Free Energy Principle)
pub fn calculate_vfe(
    posterior_q: &[f64],      // Q(s): Agent's current belief
    prior_p: &[f64],          // P(s): Agent's prior belief
    likelihood_dist: &[f64]   // P(o|s): Row of A-matrix for observed 'o'
) -> Result<f64, String> {
    
    if posterior_q.len() != prior_p.len() || posterior_q.len() != likelihood_dist.len() {
        return Err("Distribution dimension mismatch".to_string());
    }

    // 1. Complexity: KL Divergence D_KL(Q || P)
    // "How much did we change our mind?"
    // D_KL = Sum Q(s) * ln(Q(s)/P(s))
    let complexity: f64 = posterior_q.iter().zip(prior_p.iter())
        .map(|(q, p)| {
            if *q <= 1e-9 || *p <= 1e-9 { 0.0 } // Handle numerical stability (log(0))
            else { q * (q.ln() - p.ln()) }
        })
        .sum();

    // 2. Accuracy: Expected Log Likelihood E_Q[ln P(o|s)]
    // "How well does our belief explain the observation?"
    let accuracy: f64 = posterior_q.iter().zip(likelihood_dist.iter())
        .map(|(q, p_o_given_s)| {
            if *p_o_given_s <= 1e-9 { -10.0 } // Penalty for impossible observation (log(0) -> -inf, clamped)
            else { q * p_o_given_s.ln() }
        })
        .sum();

    // VFE = Complexity - Accuracy
    // (Note: Accuracy is subtracted because we want to MAXIMIZE accuracy/log-likelihood
    //  and MINIMIZE Free Energy)
    Ok(complexity - accuracy)
}
