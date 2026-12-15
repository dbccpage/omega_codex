// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__bundle.rs bytes=11111 sha256=385163b0aee50b702cfa13a1b3f7ceb9255b554418164260143126042def5419
//! # L023_3 — Algebraic Topology: Fiber Bundles & Characteristic Classes
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Algebraic Topology
//! substrate: Rust
//!
//! ## Operators implemented
//!
//! | Operator              | Definition                                          |
//! |-----------------------|-----------------------------------------------------|
//! | `euler_characteristic`| χ = Σ (−1)ᵢ βᵢ from Betti numbers                 |
//! | `chern_number`        | c₁ = (1/2π) ∫ F (integer for Dirac monopole)       |
//! | `pontryagin_class`    | p₁ = −c₂(T_ℝ ⊗ ℂ) obstruction                    |
//! | `clutching_fn_winding`| Winding number of S¹ → GL(n) clutching function    |
//! | `berry_phase`         | γ = ∮ ⟨n|d|n⟩  (discrete path)                    |
//! | `transition_fn_detect`| Detect Čech 1-cocycle from transition function data |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l020 (quotient / gluing constructions)
//! down → l028 (coboundary — cocycle condition)
//! lateral → l023 (algebraic topology base)
//! lateral → l023_2 (string topology)
//! up → l173 (ReasoningSheaf — bundle obstruction maps to H¹)
//! ```

use std::f64::consts::TAU; // 2π

// ---------------------------------------------------------------------------
// 1. Euler Characteristic from Betti Numbers
// ---------------------------------------------------------------------------

/// Euler characteristic χ = Σᵢ (−1)ⁱ βᵢ.
///
/// Input: Betti numbers b[0], b[1], ... (b[i] = rank of Hᵢ).
///
/// χ(S²) = 2 (b=[1,0,1]), χ(T²) = 0 (b=[1,2,1]), χ(S¹) = 0 (b=[1,1]).
pub fn euler_characteristic(betti: &[i64]) -> i64 {
    betti
        .iter()
        .enumerate()
        .map(|(i, &b)| if i % 2 == 0 { b } else { -b })
        .sum()
}

// ---------------------------------------------------------------------------
// 2. Chern Number (first Chern class c₁)
// ---------------------------------------------------------------------------

/// First Chern number of a line bundle over a discretised base space.
///
/// `curvatures[i]` = local Berry curvature F_{xy}ᵢ (in radians/area).
/// c₁ = (1/2π) ∫ F = Σᵢ Fᵢ · Aᵢ / (2π).
///
/// Must be integer for a topologically non-trivial bundle.
/// Returns the real value — round to nearest integer to get the Chern number.
pub fn chern_number_approx(curvatures: &[f64], cell_areas: &[f64]) -> f64 {
    let integral: f64 = curvatures.iter().zip(cell_areas).map(|(f, a)| f * a).sum();
    integral / TAU
}

/// Round Chern number to the nearest integer (quantisation).
pub fn chern_number_integer(curvatures: &[f64], cell_areas: &[f64]) -> i64 {
    chern_number_approx(curvatures, cell_areas).round() as i64
}

// ---------------------------------------------------------------------------
// 3. Pontryagin Number (first Pontryagin class p₁ obstruction indicator)
// ---------------------------------------------------------------------------

/// First Pontryagin number p₁[M] for a 4-manifold, evaluated from
/// a discrete Pontryagin density ρᵢ over n cells.
///
/// p₁ = (1/8π²) ∫ Tr(R ∧ R).
///
/// The input `pontryagin_density[i]` is Tr(R ∧ R) at cell i (in rad²/vol²).
pub fn pontryagin_number(pontryagin_density: &[f64], cell_volumes: &[f64]) -> f64 {
    let integral: f64 = pontryagin_density
        .iter()
        .zip(cell_volumes)
        .map(|(r, v)| r * v)
        .sum();
    integral / (8.0 * std::f64::consts::PI * std::f64::consts::PI)
}

// ---------------------------------------------------------------------------
// 4. Winding Number of a Clutching Function S¹ → U(1)
// ---------------------------------------------------------------------------

/// Winding number of a U(1)-valued function on S¹.
///
/// `phases[i]` = arg(g(e^{2πi·t})) in radians, sampled uniformly on S¹.
/// Total winding = (1/2π) Σᵢ Δφᵢ, where Δφᵢ is the phase increment.
///
/// The winding number classifies line bundles over S²: it equals c₁.
pub fn winding_number(phases: &[f64]) -> i64 {
    let n = phases.len();
    let total: f64 = (0..n)
        .map(|i| {
            let mut delta = phases[(i + 1) % n] - phases[i];
            // Wrap to (-π, π] — undo any branch cut
            while delta > std::f64::consts::PI {
                delta -= TAU;
            }
            while delta < -std::f64::consts::PI {
                delta += TAU;
            }
            delta
        })
        .sum();
    (total / TAU).round() as i64
}

// ---------------------------------------------------------------------------
// 5. Berry Phase (holonomy of a connection on a line bundle)
// ---------------------------------------------------------------------------

/// Berry phase γ = Im ln Π⟨n(k)|n(k+1)⟩ accumulated around a discrete loop.
///
/// `overlaps[i]` = ⟨n(kᵢ)|n(kᵢ₊₁)⟩ as (re, im) pairs.
/// The product of overlaps gives the holonomy. Returns γ ∈ (−π, π].
///
/// For a Dirac monopole with c₁ = 1, the Berry phase around the equator is ±π.
pub fn berry_phase(overlaps: &[(f64, f64)]) -> f64 {
    // Product of complex overlaps
    let (mut re, mut im) = (1.0_f64, 0.0_f64);
    for &(or_, oi) in overlaps {
        let new_re = re * or_ - im * oi;
        let new_im = re * oi + im * or_;
        re = new_re;
        im = new_im;
    }
    im.atan2(re) // arg(product) = Berry phase mod 2π
}

// ---------------------------------------------------------------------------
// 6. Čech 1-Cocycle Detection (transition function consistency)
// ---------------------------------------------------------------------------

/// Check that a collection of transition functions forms a valid
/// Čech 1-cocycle: g_{ij} · g_{jk} = g_{ik} on triple overlaps.
///
/// `transitions[(i,j)]` = U(1) phase of g_{ij} (in radians).
/// Triples `(i, j, k)` to check.
///
/// Returns `Ok(())` if all triple-overlap conditions hold, else
/// `Err(vec_of_failing_triples)`.
pub fn check_cech_cocycle(
    transitions: &std::collections::HashMap<(usize, usize), f64>,
    triples: &[(usize, usize, usize)],
    tol: f64,
) -> Result<(), Vec<(usize, usize, usize)>> {
    let mut failures = Vec::new();
    for &(i, j, k) in triples {
        let gij = transitions.get(&(i, j)).copied().unwrap_or(0.0);
        let gjk = transitions.get(&(j, k)).copied().unwrap_or(0.0);
        let gik = transitions.get(&(i, k)).copied().unwrap_or(0.0);
        // U(1): g_{ij} · g_{jk} = g_{ik} ↔ φ_{ij} + φ_{jk} = φ_{ik} (mod 2π)
        let mut diff = gij + gjk - gik;
        while diff > std::f64::consts::PI {
            diff -= TAU;
        }
        while diff < -std::f64::consts::PI {
            diff += TAU;
        }
        if diff.abs() > tol {
            failures.push((i, j, k));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures)
    }
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    // --- Euler characteristic ---

    #[test]
    fn test_euler_sphere_s2() {
        // S²: b = [1, 0, 1] → χ = 1 - 0 + 1 = 2
        assert_eq!(euler_characteristic(&[1, 0, 1]), 2);
    }

    #[test]
    fn test_euler_torus_t2() {
        // T²: b = [1, 2, 1] → χ = 1 - 2 + 1 = 0
        assert_eq!(euler_characteristic(&[1, 2, 1]), 0);
    }

    #[test]
    fn test_euler_circle() {
        // S¹: b = [1, 1] → χ = 0
        assert_eq!(euler_characteristic(&[1, 1]), 0);
    }

    #[test]
    fn test_euler_point() {
        assert_eq!(euler_characteristic(&[1]), 1);
    }

    // --- Chern number ---

    #[test]
    fn test_chern_number_trivial_bundle() {
        // F = 0 everywhere → c₁ = 0
        let f = vec![0.0_f64; 10];
        let a = vec![1.0_f64; 10];
        assert_eq!(chern_number_integer(&f, &a), 0);
    }

    #[test]
    fn test_chern_number_unit_monopole() {
        // Uniform curvature F = 2π/S on n cells with S = total area → c₁ = 1
        let n = 1000usize;
        let total_area = 1.0_f64;
        let cell_area = total_area / n as f64;
        let curvature = TAU / total_area; // F = 2π everywhere
        let f = vec![curvature; n];
        let a = vec![cell_area; n];
        assert_eq!(
            chern_number_integer(&f, &a),
            1,
            "Dirac monopole should give c₁=1"
        );
    }

    // --- Winding number ---

    #[test]
    fn test_winding_number_once_around() {
        // Phases linearly increasing from 0 to 2π → w = 1
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| TAU * i as f64 / n as f64).collect();
        assert_eq!(winding_number(&phases), 1);
    }

    #[test]
    fn test_winding_number_constant() {
        // All same phase → w = 0
        let phases = vec![1.0_f64; 50];
        assert_eq!(winding_number(&phases), 0);
    }

    #[test]
    fn test_winding_number_opposite() {
        // Going backwards: w = -1
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| -(TAU * i as f64 / n as f64)).collect();
        assert_eq!(winding_number(&phases), -1);
    }

    // --- Berry phase ---

    #[test]
    fn test_berry_phase_trivial_loop() {
        // All overlaps = (1, 0) → product = 1 → γ = 0
        let overlaps = vec![(1.0_f64, 0.0_f64); 20];
        let gamma = berry_phase(&overlaps);
        assert!(gamma.abs() < 1e-12);
    }

    #[test]
    fn test_berry_phase_half_turn() {
        // Accumulate π over 4 steps: each overlap at angle π/4
        let theta = std::f64::consts::PI / 4.0;
        let overlaps = vec![(theta.cos(), theta.sin()); 4];
        let gamma = berry_phase(&overlaps);
        assert!(
            (gamma - std::f64::consts::PI).abs() < 1e-12,
            "Expected π, got {}",
            gamma
        );
    }

    // --- Čech cocycle ---

    #[test]
    fn test_cech_cocycle_trivial_bundle() {
        // All transition functions = 0 → trivial bundle, cocycle satisfied
        let mut t = HashMap::new();
        t.insert((0, 1), 0.0_f64);
        t.insert((1, 2), 0.0_f64);
        t.insert((0, 2), 0.0_f64);
        assert!(check_cech_cocycle(&t, &[(0, 1, 2)], 1e-10).is_ok());
    }

    #[test]
    fn test_cech_cocycle_failing() {
        // g_{01} + g_{12} ≠ g_{02} → cocycle fails
        let mut t = HashMap::new();
        t.insert((0, 1), 0.1_f64);
        t.insert((1, 2), 0.2_f64);
        t.insert((0, 2), 0.5_f64); // 0.1 + 0.2 ≠ 0.5
        let result = check_cech_cocycle(&t, &[(0, 1, 2)], 1e-6);
        assert!(result.is_err(), "Cocycle should fail");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__bundle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__bundle.rs bytes=5482 sha256=15464e093bf7bafd6b51f49c2b50c7650e8490cc761e564a9f4f5392f78b181a

use std::f64::consts::TAU; // 2π

pub fn euler_characteristic(betti: &[i64]) -> i64 {
    betti
        .iter()
        .enumerate()
        .map(|(i, &b)| if i % 2 == 0 { b } else { -b })
        .sum()
}

pub fn chern_number_approx(curvatures: &[f64], cell_areas: &[f64]) -> f64 {
    let integral: f64 = curvatures.iter().zip(cell_areas).map(|(f, a)| f * a).sum();
    integral / TAU
}

pub fn chern_number_integer(curvatures: &[f64], cell_areas: &[f64]) -> i64 {
    chern_number_approx(curvatures, cell_areas).round() as i64
}

pub fn pontryagin_number(pontryagin_density: &[f64], cell_volumes: &[f64]) -> f64 {
    let integral: f64 = pontryagin_density
        .iter()
        .zip(cell_volumes)
        .map(|(r, v)| r * v)
        .sum();
    integral / (8.0 * std::f64::consts::PI * std::f64::consts::PI)
}

pub fn winding_number(phases: &[f64]) -> i64 {
    let n = phases.len();
    let total: f64 = (0..n)
        .map(|i| {
            let mut delta = phases[(i + 1) % n] - phases[i];
            while delta > std::f64::consts::PI {
                delta -= TAU;
            }
            while delta < -std::f64::consts::PI {
                delta += TAU;
            }
            delta
        })
        .sum();
    (total / TAU).round() as i64
}

pub fn berry_phase(overlaps: &[(f64, f64)]) -> f64 {
    let (mut re, mut im) = (1.0_f64, 0.0_f64);
    for &(or_, oi) in overlaps {
        let new_re = re * or_ - im * oi;
        let new_im = re * oi + im * or_;
        re = new_re;
        im = new_im;
    }
    im.atan2(re) // arg(product) = Berry phase mod 2π
}

pub fn check_cech_cocycle(
    transitions: &std::collections::HashMap<(usize, usize), f64>,
    triples: &[(usize, usize, usize)],
    tol: f64,
) -> Result<(), Vec<(usize, usize, usize)>> {
    let mut failures = Vec::new();
    for &(i, j, k) in triples {
        let gij = transitions.get(&(i, j)).copied().unwrap_or(0.0);
        let gjk = transitions.get(&(j, k)).copied().unwrap_or(0.0);
        let gik = transitions.get(&(i, k)).copied().unwrap_or(0.0);
        let mut diff = gij + gjk - gik;
        while diff > std::f64::consts::PI {
            diff -= TAU;
        }
        while diff < -std::f64::consts::PI {
            diff += TAU;
        }
        if diff.abs() > tol {
            failures.push((i, j, k));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn test_euler_sphere_s2() {
        assert_eq!(euler_characteristic(&[1, 0, 1]), 2);
    }

    #[test]
    fn test_euler_torus_t2() {
        assert_eq!(euler_characteristic(&[1, 2, 1]), 0);
    }

    #[test]
    fn test_euler_circle() {
        assert_eq!(euler_characteristic(&[1, 1]), 0);
    }

    #[test]
    fn test_euler_point() {
        assert_eq!(euler_characteristic(&[1]), 1);
    }

    #[test]
    fn test_chern_number_trivial_bundle() {
        let f = vec![0.0_f64; 10];
        let a = vec![1.0_f64; 10];
        assert_eq!(chern_number_integer(&f, &a), 0);
    }

    #[test]
    fn test_chern_number_unit_monopole() {
        let n = 1000usize;
        let total_area = 1.0_f64;
        let cell_area = total_area / n as f64;
        let curvature = TAU / total_area; // F = 2π everywhere
        let f = vec![curvature; n];
        let a = vec![cell_area; n];
        assert_eq!(
            chern_number_integer(&f, &a),
            1,
            "Dirac monopole should give c₁=1"
        );
    }

    #[test]
    fn test_winding_number_once_around() {
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| TAU * i as f64 / n as f64).collect();
        assert_eq!(winding_number(&phases), 1);
    }

    #[test]
    fn test_winding_number_constant() {
        let phases = vec![1.0_f64; 50];
        assert_eq!(winding_number(&phases), 0);
    }

    #[test]
    fn test_winding_number_opposite() {
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| -(TAU * i as f64 / n as f64)).collect();
        assert_eq!(winding_number(&phases), -1);
    }

    #[test]
    fn test_berry_phase_trivial_loop() {
        let overlaps = vec![(1.0_f64, 0.0_f64); 20];
        let gamma = berry_phase(&overlaps);
        assert!(gamma.abs() < 1e-12);
    }

    #[test]
    fn test_berry_phase_half_turn() {
        let theta = std::f64::consts::PI / 4.0;
        let overlaps = vec![(theta.cos(), theta.sin()); 4];
        let gamma = berry_phase(&overlaps);
        assert!(
            (gamma - std::f64::consts::PI).abs() < 1e-12,
            "Expected π, got {}",
            gamma
        );
    }

    #[test]
    fn test_cech_cocycle_trivial_bundle() {
        let mut t = HashMap::new();
        t.insert((0, 1), 0.0_f64);
        t.insert((1, 2), 0.0_f64);
        t.insert((0, 2), 0.0_f64);
        assert!(check_cech_cocycle(&t, &[(0, 1, 2)], 1e-10).is_ok());
    }

    #[test]
    fn test_cech_cocycle_failing() {
        let mut t = HashMap::new();
        t.insert((0, 1), 0.1_f64);
        t.insert((1, 2), 0.2_f64);
        t.insert((0, 2), 0.5_f64); // 0.1 + 0.2 ≠ 0.5
        let result = check_cech_cocycle(&t, &[(0, 1, 2)], 1e-6);
        assert!(result.is_err(), "Cocycle should fail");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__bundle.rs
