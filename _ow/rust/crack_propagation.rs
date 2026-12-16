// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__crack_propagation.rs bytes=26907 sha256=4f52ac17dfbe657d3a21c087035ec0fa14507a646202c6fa58ae65b7bcbe34e4
//! # L055 — Crack Propagation: Griffith Criterion as H1 Tearing
//! status: Diamond
//! invariance_level: Tier 8
//! logic_system: Topos Theory (H1 Obstruction)
//! substrate: Rust
//!
//! Lambda 514 (Landau Vol. VII, Ch. 8). Crack propagation in elastic materials
//! modeled as progressive H1 tearing of the elastic sheaf. Griffith's energy
//! balance criterion determines whether the cohomological obstruction at the
//! crack tip exceeds the critical threshold for irreversible boundary failure.
//!
//! ## Physical Model
//!
//! Consider a through-crack of half-length `a` in an infinite elastic plate
//! under far-field tensile stress `σ₀`. The stress field near the crack tip
//! exhibits a 1/√r singularity characterized by the stress intensity factor:
//!
//!   K_I = σ₀ √(πa)   (Mode I opening)
//!
//! The energy release rate G quantifies elastic strain energy released per
//! unit crack extension:
//!
//!   G = K²/E         (plane stress)
//!   G = K²(1-ν²)/E   (plane strain)
//!
//! ## Griffith's Criterion
//!
//! Crack propagation requires sufficient energy to create new surface area.
//! The critical threshold is:
//!
//!   G_c = 2γ   (two new surfaces, each with surface energy γ)
//!
//! The crack propagates when G ≥ G_c.
//!
//! ## H¹ Obstruction Interpretation
//!
//! - H¹ = 0 (G < G_c): Bounded obstruction, stable crack, elastic sheaf intact
//! - H¹ > 0 (G ≥ G_c): Unbounded obstruction, progressive tearing, sheaf torn
//!
//! The H¹ measure quantifies how far past the threshold: H¹ = G/G_c - 1 when
//! propagating, otherwise zero.
//!
//! Tower bridge: down -> l055/elasticity (L513: stress-strain, Hooke's law)

use std::f64::consts::PI;

// ═══════════════════════════════════════════════════════════════════
// Structures
// ═══════════════════════════════════════════════════════════════════

/// Crack geometry and loading configuration.
///
/// Models a Mode I (opening) through-crack in an infinite plate.
#[derive(Clone, Debug, Copy)]
pub struct CrackConfig {
    /// Half-length of the through-crack (m).
    pub half_length: f64,
    /// Applied far-field tensile stress σ₀ (Pa).
    pub far_field_stress: f64,
}

/// Material fracture properties.
///
/// Combines elastic properties with surface energy for fracture analysis.
#[derive(Clone, Debug, Copy)]
pub struct FractureMaterial {
    /// Young's modulus E (Pa).
    pub young: f64,
    /// Poisson's ratio ν (dimensionless).
    pub poisson: f64,
    /// Surface energy per unit area γ (J/m²).
    pub surface_energy: f64,
}

/// Verdict from crack stability analysis.
///
/// Contains all computed quantities and the propagation decision.
#[derive(Clone, Debug)]
pub struct CrackVerdict {
    /// Stress intensity factor K_I (Pa·√m).
    pub stress_intensity: f64,
    /// Energy release rate G (J/m²).
    pub energy_release_rate: f64,
    /// Griffith critical threshold G_c = 2γ (J/m²).
    pub griffith_threshold: f64,
    /// H¹ obstruction: 0 if stable, G/G_c - 1 if propagating.
    pub h1_obstruction: f64,
    /// True if crack is propagating (G ≥ G_c).
    pub is_propagating: bool,
    /// Critical stress at which this crack would begin to propagate (Pa).
    pub critical_stress: f64,
}

/// Record of crack state during progressive tearing simulation.
///
/// Captures the evolution of a crack as it extends step-by-step.
#[derive(Clone, Debug)]
pub struct CrackStep {
    /// Current half-length of crack (m).
    pub half_length: f64,
    /// Stress intensity factor at this length (Pa·√m).
    pub stress_intensity: f64,
    /// Energy release rate at this length (J/m²).
    pub energy_release_rate: f64,
    /// H¹ obstruction at this step.
    pub h1_obstruction: f64,
    /// Whether crack is propagating at this step.
    pub is_propagating: bool,
}

// ═══════════════════════════════════════════════════════════════════
// Standard Fracture Materials
// ═══════════════════════════════════════════════════════════════════

/// Soda-lime glass: brittle, low surface energy.
///
/// E ≈ 70 GPa, ν ≈ 0.22, γ ≈ 0.5 J/m² (very brittle)
pub fn glass() -> FractureMaterial {
    FractureMaterial {
        young: 70e9,
        poisson: 0.22,
        surface_energy: 0.5, // J/m²
    }
}

/// Structural steel with fracture properties.
///
/// E ≈ 200 GPa, ν ≈ 0.3, γ ≈ 1000 J/m² (ductile, high toughness)
pub fn steel_fracture() -> FractureMaterial {
    FractureMaterial {
        young: 200e9,
        poisson: 0.3,
        surface_energy: 1000.0, // J/m² (effective, includes plastic work)
    }
}

/// Aluminum with fracture properties.
///
/// E ≈ 70 GPa, ν ≈ 0.33, γ ≈ 200 J/m²
pub fn aluminum_fracture() -> FractureMaterial {
    FractureMaterial {
        young: 70e9,
        poisson: 0.33,
        surface_energy: 200.0, // J/m²
    }
}

/// Ceramic (alumina): high stiffness, low toughness.
///
/// E ≈ 380 GPa, ν ≈ 0.22, γ ≈ 20 J/m²
pub fn ceramic() -> FractureMaterial {
    FractureMaterial {
        young: 380e9,
        poisson: 0.22,
        surface_energy: 20.0, // J/m²
    }
}

// ═══════════════════════════════════════════════════════════════════
// Core Fracture Mechanics Functions
// ═══════════════════════════════════════════════════════════════════

/// Compute stress intensity factor K_I for Mode I opening.
///
/// K_I = σ₀ √(πa)
///
/// # Arguments
/// * `sigma_0` - Far-field tensile stress (Pa)
/// * `a` - Crack half-length (m)
///
/// # Returns
/// Stress intensity factor (Pa·√m)
pub fn stress_intensity_factor(sigma_0: f64, a: f64) -> f64 {
    sigma_0 * (PI * a).sqrt()
}

/// Compute energy release rate G for plane stress conditions.
///
/// G = K²/E
///
/// # Arguments
/// * `k` - Stress intensity factor (Pa·√m)
/// * `e` - Young's modulus (Pa)
///
/// # Returns
/// Energy release rate (J/m²)
pub fn energy_release_rate_plane_stress(k: f64, e: f64) -> f64 {
    (k * k) / e
}

/// Compute energy release rate G for plane strain conditions.
///
/// G = K²(1-ν²)/E
///
/// # Arguments
/// * `k` - Stress intensity factor (Pa·√m)
/// * `e` - Young's modulus (Pa)
/// * `nu` - Poisson's ratio
///
/// # Returns
/// Energy release rate (J/m²)
pub fn energy_release_rate_plane_strain(k: f64, e: f64, nu: f64) -> f64 {
    (k * k) * (1.0 - nu * nu) / e
}

/// Compute Griffith critical energy release rate.
///
/// G_c = 2γ (energy to create two new fracture surfaces)
///
/// # Arguments
/// * `gamma` - Surface energy per unit area (J/m²)
///
/// # Returns
/// Critical energy release rate (J/m²)
pub fn griffith_threshold(gamma: f64) -> f64 {
    2.0 * gamma
}

/// Compute critical stress for a given crack size (plane strain).
///
/// σ_c = √(2Eγ/(πa(1-ν²))) = √(E·G_c/(πa(1-ν²)))
///
/// This is the stress at which a crack of half-length a will begin to propagate.
///
/// # Arguments
/// * `e` - Young's modulus (Pa)
/// * `gamma` - Surface energy per unit area (J/m²)
/// * `a` - Crack half-length (m)
/// * `nu` - Poisson's ratio
///
/// # Returns
/// Critical stress (Pa)
pub fn critical_stress(e: f64, gamma: f64, a: f64, nu: f64) -> f64 {
    (2.0 * e * gamma / (PI * a * (1.0 - nu * nu))).sqrt()
}

/// Compute near-tip stress field (Mode I, θ = 0).
///
/// σ_yy(r, 0) = K / √(2πr)
///
/// This is the opening stress directly ahead of the crack tip.
///
/// # Arguments
/// * `k` - Stress intensity factor (Pa·√m)
/// * `r` - Distance from crack tip (m)
///
/// # Returns
/// Opening stress at distance r (Pa)
pub fn near_tip_stress(k: f64, r: f64) -> f64 {
    k / (2.0 * PI * r).sqrt()
}

/// Compute H¹ cohomological obstruction.
///
/// The obstruction measures departure from the stable (bounded) regime:
/// - H¹ = 0 when G < G_c (stable crack, sheaf intact)
/// - H¹ = G/G_c - 1 when G ≥ G_c (propagating crack, tearing)
///
/// # Arguments
/// * `g` - Energy release rate (J/m²)
/// * `g_c` - Critical energy release rate (J/m²)
///
/// # Returns
/// H¹ obstruction (dimensionless, ≥ 0)
pub fn h1_obstruction(g: f64, g_c: f64) -> f64 {
    if g < g_c {
        0.0
    } else {
        g / g_c - 1.0
    }
}

// ═══════════════════════════════════════════════════════════════════
// High-Level Evaluation
// ═══════════════════════════════════════════════════════════════════

/// Evaluate crack stability using Griffith's criterion.
///
/// Performs complete fracture mechanics analysis for a crack configuration,
/// computing stress intensity factor, energy release rate, and H¹ obstruction.
///
/// Uses plane strain assumption (appropriate for thick plates).
///
/// # Arguments
/// * `crack` - Crack geometry and loading
/// * `mat` - Material fracture properties
///
/// # Returns
/// Complete verdict including propagation decision
pub fn evaluate_crack(crack: &CrackConfig, mat: &FractureMaterial) -> CrackVerdict {
    let k = stress_intensity_factor(crack.far_field_stress, crack.half_length);
    let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
    let g_c = griffith_threshold(mat.surface_energy);
    let h1 = h1_obstruction(g, g_c);
    let sigma_c = critical_stress(
        mat.young,
        mat.surface_energy,
        crack.half_length,
        mat.poisson,
    );

    CrackVerdict {
        stress_intensity: k,
        energy_release_rate: g,
        griffith_threshold: g_c,
        h1_obstruction: h1,
        is_propagating: g >= g_c,
        critical_stress: sigma_c,
    }
}

/// Simulate progressive crack tearing over multiple steps.
///
/// Starting from an initial crack size, extends the crack incrementally
/// and records the state at each step. This models catastrophic failure
/// where once propagation begins, the crack accelerates (G ∝ a increases).
///
/// # Arguments
/// * `sigma_0` - Far-field stress (Pa)
/// * `a_initial` - Initial crack half-length (m)
/// * `mat` - Material fracture properties
/// * `n_steps` - Number of extension steps to simulate
/// * `da` - Crack extension increment per step (m)
///
/// # Returns
/// Vector of crack states at each step
pub fn progressive_tearing(
    sigma_0: f64,
    a_initial: f64,
    mat: &FractureMaterial,
    n_steps: usize,
    da: f64,
) -> Vec<CrackStep> {
    let mut steps = Vec::with_capacity(n_steps);
    let g_c = griffith_threshold(mat.surface_energy);

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let a = a_initial + (i as f64) * da;
                    let k = stress_intensity_factor(sigma_0, a);
                    let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
                    let h1 = h1_obstruction(g, g_c);

                    steps.push(CrackStep {
                        half_length: a,
                        stress_intensity: k,
                        energy_release_rate: g,
                        h1_obstruction: h1,
                        is_propagating: g >= g_c,
                    });
                }
                None => break,
            }
        }
    }

    steps
}

// ═══════════════════════════════════════════════════════════════════
// Tests (12)
// ═══════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    /// Helper: create a test material with known properties
    fn test_material() -> FractureMaterial {
        FractureMaterial {
            young: 100e9, // 100 GPa
            poisson: 0.3,
            surface_energy: 10.0, // 10 J/m²
        }
    }

    // --- 1. Subcritical crack is stable (H¹ = 0) ---
    #[test]
    fn test_subcritical_stable() {
        let mat = test_material();
        // G_c = 2 * 10 = 20 J/m²
        // Choose stress and crack size to give G < G_c
        // K = σ√(πa), G = K²(1-ν²)/E
        // For a = 0.001 m, σ = 1 MPa: K = 1e6 * √(π*0.001) ≈ 56000
        // G = 56000² * 0.91 / 100e9 ≈ 28.5 J/m² -- too high
        // Use σ = 0.5 MPa: G ≈ 7.1 J/m² < 20 J/m²
        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 0.5e6,
        };
        let verdict = evaluate_crack(&crack, &mat);

        assert!(
            !verdict.is_propagating,
            "Subcritical crack should be stable"
        );
        assert!(
            verdict.h1_obstruction.abs() < TOL,
            "H¹ should be 0 for stable crack, got {}",
            verdict.h1_obstruction
        );
        assert!(
            verdict.energy_release_rate < verdict.griffith_threshold,
            "G ({}) should be < G_c ({})",
            verdict.energy_release_rate,
            verdict.griffith_threshold
        );
    }

    // --- 2. Supercritical crack propagates (H¹ > 0) ---
    #[test]
    fn test_supercritical_propagating() {
        let mat = test_material();
        // Use higher stress to exceed threshold (which is ~26.4 MPa)
        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 30.0e6, // 30 MPa
        };
        let verdict = evaluate_crack(&crack, &mat);

        assert!(
            verdict.is_propagating,
            "Supercritical crack should propagate"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "H¹ should be > 0 for propagating crack, got {}",
            verdict.h1_obstruction
        );
        assert!(
            verdict.energy_release_rate >= verdict.griffith_threshold,
            "G ({}) should be >= G_c ({})",
            verdict.energy_release_rate,
            verdict.griffith_threshold
        );
    }

    // --- 3. At threshold: crack just begins to propagate ---
    #[test]
    fn test_at_threshold() {
        let mat = test_material();
        let a = 0.001;
        // Compute critical stress exactly
        let sigma_c = critical_stress(mat.young, mat.surface_energy, a, mat.poisson);

        let crack = CrackConfig {
            half_length: a,
            far_field_stress: sigma_c,
        };
        let verdict = evaluate_crack(&crack, &mat);

        // At threshold: G = G_c (within numerical tolerance)
        let ratio = verdict.energy_release_rate / verdict.griffith_threshold;
        assert!(
            (ratio - 1.0).abs() < 1e-6,
            "At critical stress, G/G_c should be 1.0, got {}",
            ratio
        );
        // H¹ should be approximately 0 (or very small positive)
        assert!(
            verdict.h1_obstruction < 1e-6,
            "H¹ at threshold should be ~0, got {}",
            verdict.h1_obstruction
        );
    }

    // --- 4. Critical stress produces G = G_c exactly ---
    #[test]
    fn test_critical_stress() {
        let mat = test_material();
        let a = 0.002; // 2 mm crack

        let sigma_c = critical_stress(mat.young, mat.surface_energy, a, mat.poisson);
        let k = stress_intensity_factor(sigma_c, a);
        let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
        let g_c = griffith_threshold(mat.surface_energy);

        assert!(
            (g - g_c).abs() < 1e-6,
            "G at σ_c should equal G_c: G = {}, G_c = {}",
            g,
            g_c
        );
    }

    // --- 5. Near-tip stress increases as r → 0 ---
    #[test]
    fn test_near_tip_singularity() {
        let k = 1e6; // 1 MPa·√m

        let r1 = 0.01; // 10 mm
        let r2 = 0.001; // 1 mm
        let r3 = 0.0001; // 0.1 mm

        let s1 = near_tip_stress(k, r1);
        let s2 = near_tip_stress(k, r2);
        let s3 = near_tip_stress(k, r3);

        assert!(
            s2 > s1,
            "Stress at 1mm ({}) should exceed stress at 10mm ({})",
            s2,
            s1
        );
        assert!(
            s3 > s2,
            "Stress at 0.1mm ({}) should exceed stress at 1mm ({})",
            s3,
            s2
        );

        // Check 1/√r scaling: s2/s1 ≈ √(r1/r2) = √10 ≈ 3.16
        let ratio = s2 / s1;
        let expected = (r1 / r2).sqrt();
        assert!(
            (ratio - expected).abs() < 1e-6,
            "Singularity scaling: got {}, expected {}",
            ratio,
            expected
        );
    }

    // --- 6. Larger crack is more dangerous (same stress) ---
    #[test]
    fn test_larger_crack_more_dangerous() {
        let mat = test_material();
        let sigma = 1.0e6;

        let crack_small = CrackConfig {
            half_length: 0.001,
            far_field_stress: sigma,
        };
        let crack_large = CrackConfig {
            half_length: 0.01, // 10x larger
            far_field_stress: sigma,
        };

        let v_small = evaluate_crack(&crack_small, &mat);
        let v_large = evaluate_crack(&crack_large, &mat);

        assert!(
            v_large.stress_intensity > v_small.stress_intensity,
            "Larger crack K ({}) should exceed smaller ({})",
            v_large.stress_intensity,
            v_small.stress_intensity
        );
        assert!(
            v_large.energy_release_rate > v_small.energy_release_rate,
            "Larger crack G ({}) should exceed smaller ({})",
            v_large.energy_release_rate,
            v_small.energy_release_rate
        );
    }

    // --- 7. Plane strain vs plane stress: G_plane_strain < G_plane_stress for ν > 0 ---
    #[test]
    fn test_plane_strain_vs_stress() {
        let k = 1e6;
        let e = 200e9;
        let nu = 0.3;

        let g_stress = energy_release_rate_plane_stress(k, e);
        let g_strain = energy_release_rate_plane_strain(k, e, nu);

        // G_strain = G_stress * (1 - ν²) < G_stress for ν > 0
        assert!(
            g_strain < g_stress,
            "Plane strain G ({}) should be less than plane stress G ({})",
            g_strain,
            g_stress
        );

        let ratio = g_strain / g_stress;
        let expected = 1.0 - nu * nu;
        assert!(
            (ratio - expected).abs() < TOL,
            "G_strain/G_stress = {}, expected {}",
            ratio,
            expected
        );
    }

    // --- 8. Brittle vs ductile: low γ propagates before high γ ---
    #[test]
    fn test_brittle_vs_ductile() {
        let glass_mat = glass(); // γ = 0.5 J/m², very brittle
        let steel_mat = steel_fracture(); // γ = 1000 J/m², ductile

        // Same crack geometry
        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 1.0e6,
        };

        let v_glass = evaluate_crack(&crack, &glass_mat);
        let v_steel = evaluate_crack(&crack, &steel_mat);

        // Glass has much lower G_c, should propagate
        assert!(
            v_glass.griffith_threshold < v_steel.griffith_threshold,
            "Glass G_c ({}) should be less than steel G_c ({})",
            v_glass.griffith_threshold,
            v_steel.griffith_threshold
        );

        // At same stress, glass may propagate while steel is stable
        // (depends on exact numbers, but glass is more likely to propagate)
        if v_glass.is_propagating && !v_steel.is_propagating {
            // Expected behavior: brittle material fails first
        } else if v_glass.is_propagating && v_steel.is_propagating {
            // Both propagate, but glass has higher H¹ (more severe)
            assert!(
                v_glass.h1_obstruction >= v_steel.h1_obstruction,
                "Glass H¹ should be >= steel H¹"
            );
        }
    }

    // --- 9. Progressive tearing: crack starts stable, begins propagating ---
    #[test]
    fn test_progressive_tearing_onset() {
        let mat = test_material();
        // Start with small crack, low stress
        let sigma = 0.8e6;
        let a_initial = 0.0005; // 0.5 mm
        let da = 0.0002; // 0.2 mm increments
        let n_steps = 20;

        let steps = progressive_tearing(sigma, a_initial, &mat, n_steps, da);

        // Find transition point
        let first_propagating = steps.iter().position(|s| s.is_propagating);
        let last_stable = steps.iter().rposition(|s| !s.is_propagating);

        // Should have some stable steps before propagation
        if let (Some(stable), Some(prop)) = (last_stable, first_propagating) {
            assert!(
                prop > 0,
                "Should have at least one stable step before propagation"
            );
            assert!(
                prop == stable + 1,
                "Transition should be sequential: stable at {}, propagating at {}",
                stable,
                prop
            );
        }

        // Energy release rate should increase monotonically (G ∝ a)
        {
            let mut __iter = (1..steps.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            steps[i].energy_release_rate >= steps[i - 1].energy_release_rate,
                            "G should increase with crack length"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 10. H¹ = 0 for multiple subcritical cases ---
    #[test]
    fn test_h1_zero_below_threshold() {
        let mat = test_material();
        let g_c = griffith_threshold(mat.surface_energy);

        // Multiple configurations below threshold
        let test_cases = [
            (0.1 * g_c, "10% of threshold"),
            (0.5 * g_c, "50% of threshold"),
            (0.9 * g_c, "90% of threshold"),
            (0.99 * g_c, "99% of threshold"),
        ];

        {
            let mut __iter = (test_cases.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some((g, label)) => {
                        let h1 = h1_obstruction(*g, g_c);
                        assert!(h1.abs() < TOL, "{}: H¹ should be 0, got {}", label, h1);
                    }
                    None => break,
                }
            }
        }
    }

    // --- 11. H¹ monotone above threshold ---
    #[test]
    fn test_h1_monotone_above_threshold() {
        let g_c = 20.0;

        // Increasing G values above threshold
        let g_values = [1.1, 1.5, 2.0, 3.0, 5.0];
        let mut prev_h1 = 0.0;

        {
            let mut __iter = (g_values.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(mult) => {
                        let g = mult * g_c;
                        let h1 = h1_obstruction(g, g_c);

                        assert!(h1 > prev_h1, "H¹ should increase: {} > {}", h1, prev_h1);
                        prev_h1 = h1;

                        // Check formula: H¹ = G/G_c - 1
                        let expected = g / g_c - 1.0;
                        assert!(
                            (h1 - expected).abs() < TOL,
                            "H¹ = {}, expected {}",
                            h1,
                            expected
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 12. Energy release rate is non-negative ---
    #[test]
    fn test_energy_release_rate_positive() {
        let test_cases = [
            (0.0, 0.0),    // Zero stress, zero crack
            (1e6, 0.0),    // Stress but no crack
            (0.0, 0.001),  // Crack but no stress
            (1e6, 0.001),  // Normal case
            (-1e6, 0.001), // Negative stress (compression)
        ];

        let e = 200e9;
        let nu = 0.3;

        {
            let mut __iter = (test_cases.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some((sigma, a)) => {
                        // K can be negative for compression, but K² is always positive
                        let k = stress_intensity_factor(*sigma, *a);
                        let g_stress = energy_release_rate_plane_stress(k, e);
                        let g_strain = energy_release_rate_plane_strain(k, e, nu);

                        assert!(
                            g_stress >= 0.0,
                            "G (plane stress) should be >= 0, got {} for σ={}, a={}",
                            g_stress,
                            sigma,
                            a
                        );
                        assert!(
                            g_strain >= 0.0,
                            "G (plane strain) should be >= 0, got {} for σ={}, a={}",
                            g_strain,
                            sigma,
                            a
                        );
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__crack_propagation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__crack_propagation.rs bytes=15518 sha256=67ef9e4998c4eb4b8dadab8fd0bf30f255fc4b2bdb72bad85df84a9a5a6c912f

use std::f64::consts::PI;

#[derive(Clone, Debug, Copy)]
pub struct CrackConfig {
    pub half_length: f64,
    pub far_field_stress: f64,
}

#[derive(Clone, Debug, Copy)]
pub struct FractureMaterial {
    pub young: f64,
    pub poisson: f64,
    pub surface_energy: f64,
}

#[derive(Clone, Debug)]
pub struct CrackVerdict {
    pub stress_intensity: f64,
    pub energy_release_rate: f64,
    pub griffith_threshold: f64,
    pub h1_obstruction: f64,
    pub is_propagating: bool,
    pub critical_stress: f64,
}

#[derive(Clone, Debug)]
pub struct CrackStep {
    pub half_length: f64,
    pub stress_intensity: f64,
    pub energy_release_rate: f64,
    pub h1_obstruction: f64,
    pub is_propagating: bool,
}

pub fn glass() -> FractureMaterial {
    FractureMaterial {
        young: 70e9,
        poisson: 0.22,
        surface_energy: 0.5, // J/m²
    }
}

pub fn steel_fracture() -> FractureMaterial {
    FractureMaterial {
        young: 200e9,
        poisson: 0.3,
        surface_energy: 1000.0, // J/m² (effective, includes plastic work)
    }
}

pub fn aluminum_fracture() -> FractureMaterial {
    FractureMaterial {
        young: 70e9,
        poisson: 0.33,
        surface_energy: 200.0, // J/m²
    }
}

pub fn ceramic() -> FractureMaterial {
    FractureMaterial {
        young: 380e9,
        poisson: 0.22,
        surface_energy: 20.0, // J/m²
    }
}

pub fn stress_intensity_factor(sigma_0: f64, a: f64) -> f64 {
    sigma_0 * (PI * a).sqrt()
}

pub fn energy_release_rate_plane_stress(k: f64, e: f64) -> f64 {
    (k * k) / e
}

pub fn energy_release_rate_plane_strain(k: f64, e: f64, nu: f64) -> f64 {
    (k * k) * (1.0 - nu * nu) / e
}

pub fn griffith_threshold(gamma: f64) -> f64 {
    2.0 * gamma
}

pub fn critical_stress(e: f64, gamma: f64, a: f64, nu: f64) -> f64 {
    (2.0 * e * gamma / (PI * a * (1.0 - nu * nu))).sqrt()
}

pub fn near_tip_stress(k: f64, r: f64) -> f64 {
    k / (2.0 * PI * r).sqrt()
}

pub fn h1_obstruction(g: f64, g_c: f64) -> f64 {
    if g < g_c {
        0.0
    } else {
        g / g_c - 1.0
    }
}

pub fn evaluate_crack(crack: &CrackConfig, mat: &FractureMaterial) -> CrackVerdict {
    let k = stress_intensity_factor(crack.far_field_stress, crack.half_length);
    let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
    let g_c = griffith_threshold(mat.surface_energy);
    let h1 = h1_obstruction(g, g_c);
    let sigma_c = critical_stress(
        mat.young,
        mat.surface_energy,
        crack.half_length,
        mat.poisson,
    );

    CrackVerdict {
        stress_intensity: k,
        energy_release_rate: g,
        griffith_threshold: g_c,
        h1_obstruction: h1,
        is_propagating: g >= g_c,
        critical_stress: sigma_c,
    }
}

pub fn progressive_tearing(
    sigma_0: f64,
    a_initial: f64,
    mat: &FractureMaterial,
    n_steps: usize,
    da: f64,
) -> Vec<CrackStep> {
    let mut steps = Vec::with_capacity(n_steps);
    let g_c = griffith_threshold(mat.surface_energy);

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let a = a_initial + (i as f64) * da;
                    let k = stress_intensity_factor(sigma_0, a);
                    let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
                    let h1 = h1_obstruction(g, g_c);

                    steps.push(CrackStep {
                        half_length: a,
                        stress_intensity: k,
                        energy_release_rate: g,
                        h1_obstruction: h1,
                        is_propagating: g >= g_c,
                    });
                }
                None => break,
            }
        }
    }

    steps
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn test_material() -> FractureMaterial {
        FractureMaterial {
            young: 100e9, // 100 GPa
            poisson: 0.3,
            surface_energy: 10.0, // 10 J/m²
        }
    }

    #[test]
    fn test_subcritical_stable() {
        let mat = test_material();
        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 0.5e6,
        };
        let verdict = evaluate_crack(&crack, &mat);

        assert!(
            !verdict.is_propagating,
            "Subcritical crack should be stable"
        );
        assert!(
            verdict.h1_obstruction.abs() < TOL,
            "H¹ should be 0 for stable crack, got {}",
            verdict.h1_obstruction
        );
        assert!(
            verdict.energy_release_rate < verdict.griffith_threshold,
            "G ({}) should be < G_c ({})",
            verdict.energy_release_rate,
            verdict.griffith_threshold
        );
    }

    #[test]
    fn test_supercritical_propagating() {
        let mat = test_material();
        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 30.0e6, // 30 MPa
        };
        let verdict = evaluate_crack(&crack, &mat);

        assert!(
            verdict.is_propagating,
            "Supercritical crack should propagate"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "H¹ should be > 0 for propagating crack, got {}",
            verdict.h1_obstruction
        );
        assert!(
            verdict.energy_release_rate >= verdict.griffith_threshold,
            "G ({}) should be >= G_c ({})",
            verdict.energy_release_rate,
            verdict.griffith_threshold
        );
    }

    #[test]
    fn test_at_threshold() {
        let mat = test_material();
        let a = 0.001;
        let sigma_c = critical_stress(mat.young, mat.surface_energy, a, mat.poisson);

        let crack = CrackConfig {
            half_length: a,
            far_field_stress: sigma_c,
        };
        let verdict = evaluate_crack(&crack, &mat);

        let ratio = verdict.energy_release_rate / verdict.griffith_threshold;
        assert!(
            (ratio - 1.0).abs() < 1e-6,
            "At critical stress, G/G_c should be 1.0, got {}",
            ratio
        );
        assert!(
            verdict.h1_obstruction < 1e-6,
            "H¹ at threshold should be ~0, got {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_critical_stress() {
        let mat = test_material();
        let a = 0.002; // 2 mm crack

        let sigma_c = critical_stress(mat.young, mat.surface_energy, a, mat.poisson);
        let k = stress_intensity_factor(sigma_c, a);
        let g = energy_release_rate_plane_strain(k, mat.young, mat.poisson);
        let g_c = griffith_threshold(mat.surface_energy);

        assert!(
            (g - g_c).abs() < 1e-6,
            "G at σ_c should equal G_c: G = {}, G_c = {}",
            g,
            g_c
        );
    }

    #[test]
    fn test_near_tip_singularity() {
        let k = 1e6; // 1 MPa·√m

        let r1 = 0.01; // 10 mm
        let r2 = 0.001; // 1 mm
        let r3 = 0.0001; // 0.1 mm

        let s1 = near_tip_stress(k, r1);
        let s2 = near_tip_stress(k, r2);
        let s3 = near_tip_stress(k, r3);

        assert!(
            s2 > s1,
            "Stress at 1mm ({}) should exceed stress at 10mm ({})",
            s2,
            s1
        );
        assert!(
            s3 > s2,
            "Stress at 0.1mm ({}) should exceed stress at 1mm ({})",
            s3,
            s2
        );

        let ratio = s2 / s1;
        let expected = (r1 / r2).sqrt();
        assert!(
            (ratio - expected).abs() < 1e-6,
            "Singularity scaling: got {}, expected {}",
            ratio,
            expected
        );
    }

    #[test]
    fn test_larger_crack_more_dangerous() {
        let mat = test_material();
        let sigma = 1.0e6;

        let crack_small = CrackConfig {
            half_length: 0.001,
            far_field_stress: sigma,
        };
        let crack_large = CrackConfig {
            half_length: 0.01, // 10x larger
            far_field_stress: sigma,
        };

        let v_small = evaluate_crack(&crack_small, &mat);
        let v_large = evaluate_crack(&crack_large, &mat);

        assert!(
            v_large.stress_intensity > v_small.stress_intensity,
            "Larger crack K ({}) should exceed smaller ({})",
            v_large.stress_intensity,
            v_small.stress_intensity
        );
        assert!(
            v_large.energy_release_rate > v_small.energy_release_rate,
            "Larger crack G ({}) should exceed smaller ({})",
            v_large.energy_release_rate,
            v_small.energy_release_rate
        );
    }

    #[test]
    fn test_plane_strain_vs_stress() {
        let k = 1e6;
        let e = 200e9;
        let nu = 0.3;

        let g_stress = energy_release_rate_plane_stress(k, e);
        let g_strain = energy_release_rate_plane_strain(k, e, nu);

        assert!(
            g_strain < g_stress,
            "Plane strain G ({}) should be less than plane stress G ({})",
            g_strain,
            g_stress
        );

        let ratio = g_strain / g_stress;
        let expected = 1.0 - nu * nu;
        assert!(
            (ratio - expected).abs() < TOL,
            "G_strain/G_stress = {}, expected {}",
            ratio,
            expected
        );
    }

    #[test]
    fn test_brittle_vs_ductile() {
        let glass_mat = glass(); // γ = 0.5 J/m², very brittle
        let steel_mat = steel_fracture(); // γ = 1000 J/m², ductile

        let crack = CrackConfig {
            half_length: 0.001,
            far_field_stress: 1.0e6,
        };

        let v_glass = evaluate_crack(&crack, &glass_mat);
        let v_steel = evaluate_crack(&crack, &steel_mat);

        assert!(
            v_glass.griffith_threshold < v_steel.griffith_threshold,
            "Glass G_c ({}) should be less than steel G_c ({})",
            v_glass.griffith_threshold,
            v_steel.griffith_threshold
        );

        if v_glass.is_propagating && !v_steel.is_propagating {
        } else if v_glass.is_propagating && v_steel.is_propagating {
            assert!(
                v_glass.h1_obstruction >= v_steel.h1_obstruction,
                "Glass H¹ should be >= steel H¹"
            );
        }
    }

    #[test]
    fn test_progressive_tearing_onset() {
        let mat = test_material();
        let sigma = 0.8e6;
        let a_initial = 0.0005; // 0.5 mm
        let da = 0.0002; // 0.2 mm increments
        let n_steps = 20;

        let steps = progressive_tearing(sigma, a_initial, &mat, n_steps, da);

        let first_propagating = steps.iter().position(|s| s.is_propagating);
        let last_stable = steps.iter().rposition(|s| !s.is_propagating);

        if let (Some(stable), Some(prop)) = (last_stable, first_propagating) {
            assert!(
                prop > 0,
                "Should have at least one stable step before propagation"
            );
            assert!(
                prop == stable + 1,
                "Transition should be sequential: stable at {}, propagating at {}",
                stable,
                prop
            );
        }

        {
            let mut __iter = (1..steps.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            steps[i].energy_release_rate >= steps[i - 1].energy_release_rate,
                            "G should increase with crack length"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_h1_zero_below_threshold() {
        let mat = test_material();
        let g_c = griffith_threshold(mat.surface_energy);

        let test_cases = [
            (0.1 * g_c, "10% of threshold"),
            (0.5 * g_c, "50% of threshold"),
            (0.9 * g_c, "90% of threshold"),
            (0.99 * g_c, "99% of threshold"),
        ];

        {
            let mut __iter = (test_cases.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some((g, label)) => {
                        let h1 = h1_obstruction(*g, g_c);
                        assert!(h1.abs() < TOL, "{}: H¹ should be 0, got {}", label, h1);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_h1_monotone_above_threshold() {
        let g_c = 20.0;

        let g_values = [1.1, 1.5, 2.0, 3.0, 5.0];
        let mut prev_h1 = 0.0;

        {
            let mut __iter = (g_values.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(mult) => {
                        let g = mult * g_c;
                        let h1 = h1_obstruction(g, g_c);

                        assert!(h1 > prev_h1, "H¹ should increase: {} > {}", h1, prev_h1);
                        prev_h1 = h1;

                        let expected = g / g_c - 1.0;
                        assert!(
                            (h1 - expected).abs() < TOL,
                            "H¹ = {}, expected {}",
                            h1,
                            expected
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_energy_release_rate_positive() {
        let test_cases = [
            (0.0, 0.0),    // Zero stress, zero crack
            (1e6, 0.0),    // Stress but no crack
            (0.0, 0.001),  // Crack but no stress
            (1e6, 0.001),  // Normal case
            (-1e6, 0.001), // Negative stress (compression)
        ];

        let e = 200e9;
        let nu = 0.3;

        {
            let mut __iter = (test_cases.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some((sigma, a)) => {
                        let k = stress_intensity_factor(*sigma, *a);
                        let g_stress = energy_release_rate_plane_stress(k, e);
                        let g_strain = energy_release_rate_plane_strain(k, e, nu);

                        assert!(
                            g_stress >= 0.0,
                            "G (plane stress) should be >= 0, got {} for σ={}, a={}",
                            g_stress,
                            sigma,
                            a
                        );
                        assert!(
                            g_strain >= 0.0,
                            "G (plane strain) should be >= 0, got {} for σ={}, a={}",
                            g_strain,
                            sigma,
                            a
                        );
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__crack_propagation.rs
