// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__euler_lagrange.rs bytes=5165 sha256=1f692fbaf62fd7164661dfcc96f6f33791b76c07c1de627a980bb5418e0bd7ff
//! # Variational Calculus Primitives
//!
//! Action functional and sheaf gluing defect for extremal path analysis.
//!
//! ## Tower bridges
//!
//! ```text
//! down → l002 (simpson integration for S[q])
//! down → l005 (deriv_central for q̇)
//! down → l019_4::rk4 (ODE integration for local extremals)
//! up   → l173 (ReasoningSheaf — gluing defect feeds H¹ obstruction)
//! up   → l028 (coboundary — overlap defect as ℓ¹ cocycle)
//! ```

/// Action functional: S[q] = ∫₀ᵀ L(q(t), q̇(t), t) dt
///
/// Composes l005::deriv_central (velocity) + l002::simpson (integration).
/// The Lagrangian L is passed as a closure (q, q_dot, t) → f64.
pub fn action_functional<L: Fn(f64, f64, f64) -> f64>(path: &[f64], dt: f64, lagrangian: L) -> f64 {
    let n = path.len() - 1;
    let t_final = n as f64 * dt;

    // Compose: evaluate L(q(t), q̇(t), t) at each sample point, integrate via Simpson
    // We use l002::simpson by constructing the integrand as a continuous function
    // that interpolates the discrete path.
    crate::ascent::lambdas::l002::integral::simpson(
        |t| {
            // Interpolate q(t) from discrete path
            let idx_f = t / dt;
            let idx = (idx_f as usize).min(n - 1);
            let frac = idx_f - idx as f64;
            let q = path[idx] * (1.0 - frac) + path[(idx + 1).min(n)] * frac;

            // Velocity via central difference (l005 composition)
            let q_dot = if idx > 0 && idx < n {
                crate::ascent::lambdas::l005::diff::deriv_central(
                    |s| {
                        let i = (s / dt) as usize;
                        let i = i.min(n - 1);
                        let f = s / dt - i as f64;
                        path[i] * (1.0 - f) + path[(i + 1).min(n)] * f
                    },
                    t,
                    dt,
                )
            } else {
                // Forward/backward at boundaries
                if idx == 0 {
                    (path[1] - path[0]) / dt
                } else {
                    (path[n] - path[n - 1]) / dt
                }
            };

            lagrangian(q, q_dot, t)
        },
        0.0,
        t_final,
        if n % 2 == 0 { n } else { n - 1 }, // Simpson needs even n
    )
}

/// L∞ gluing defect: max|q_i(t) - q_j(t)| over overlap region.
///
/// For a configuration-space sheaf, zero defect ⟹ local sections glue
/// ⟹ global section exists (H¹ = 0).
pub fn gluing_defect(section_a: &[f64], section_b: &[f64]) -> f64 {
    section_a
        .iter()
        .zip(section_b.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max)
}

/// Total gluing defect across all overlap pairs.
///
/// `overlaps`: (section_i, section_j, start_in_i, start_in_j).
pub fn total_gluing_defect(
    sections: &[Vec<f64>],
    overlaps: &[(usize, usize, usize, usize)],
) -> f64 {
    overlaps
        .iter()
        .map(|&(i, j, start_i, start_j)| {
            let len = (sections[i].len() - start_i).min(sections[j].len() - start_j);
            gluing_defect(
                &sections[i][start_i..start_i + len],
                &sections[j][start_j..start_j + len],
            )
        })
        .sum()
}

// Tests live in tests/ascent_tests/lambda_501_euler_lagrange.rs

#[cfg(test)]
mod tests {
    use super::*;

    // A free particle: L = ½ẋ². For uniform motion q(t) = v·t, S = ½v²T.
    #[test]
    fn test_action_functional_free_particle() {
        let dt = 0.01_f64;
        let v = 2.0_f64; // uniform speed
        let t_final = 1.0_f64;
        let n = (t_final / dt) as usize;
        let path: Vec<f64> = (0..=n).map(|i| v * i as f64 * dt).collect();
        // L = ½ q̇², expected S ≈ ½ v² T = ½ * 4 * 1 = 2.0
        let s = action_functional(&path, dt, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!((s - 2.0).abs() < 0.05, "Expected S≈2.0, got {}", s);
    }

    #[test]
    fn test_action_functional_constant_path() {
        // q(t) = c → q̇ = 0 → L = ½ * 0 = 0 ⟹ S = 0
        let path = vec![3.0_f64; 101];
        let s = action_functional(&path, 0.01, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!(s.abs() < 1e-6, "Constant path should give S≈0, got {}", s);
    }

    #[test]
    fn test_gluing_defect_identical_sections() {
        let s = vec![1.0_f64, 2.0, 3.0];
        assert_eq!(gluing_defect(&s, &s), 0.0);
    }

    #[test]
    fn test_gluing_defect_known_value() {
        let a = vec![0.0_f64, 1.0, 2.0];
        let b = vec![0.5_f64, 1.5, 2.5];
        // max|a_i - b_i| = 0.5 for all pairs
        assert!((gluing_defect(&a, &b) - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_total_gluing_defect_single_overlap() {
        let sections = vec![vec![0.0_f64, 1.0, 2.0], vec![0.5_f64, 1.5, 2.5]];
        let overlaps = vec![(0usize, 1usize, 0usize, 0usize)];
        let d = total_gluing_defect(&sections, &overlaps);
        assert!((d - 0.5).abs() < 1e-14, "Expected 0.5, got {}", d);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__euler_lagrange.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__euler_lagrange.rs bytes=3454 sha256=6cd94ce38501e631c47b3b7ca319d4859ec3072486e84fbe1e0974fc28a6566b

pub fn action_functional<L: Fn(f64, f64, f64) -> f64>(path: &[f64], dt: f64, lagrangian: L) -> f64 {
    let n = path.len() - 1;
    let t_final = n as f64 * dt;

    crate::ascent::lambdas::l002::integral::simpson(
        |t| {
            let idx_f = t / dt;
            let idx = (idx_f as usize).min(n - 1);
            let frac = idx_f - idx as f64;
            let q = path[idx] * (1.0 - frac) + path[(idx + 1).min(n)] * frac;

            let q_dot = if idx > 0 && idx < n {
                crate::ascent::lambdas::l005::diff::deriv_central(
                    |s| {
                        let i = (s / dt) as usize;
                        let i = i.min(n - 1);
                        let f = s / dt - i as f64;
                        path[i] * (1.0 - f) + path[(i + 1).min(n)] * f
                    },
                    t,
                    dt,
                )
            } else {
                if idx == 0 {
                    (path[1] - path[0]) / dt
                } else {
                    (path[n] - path[n - 1]) / dt
                }
            };

            lagrangian(q, q_dot, t)
        },
        0.0,
        t_final,
        if n % 2 == 0 { n } else { n - 1 }, // Simpson needs even n
    )
}

pub fn gluing_defect(section_a: &[f64], section_b: &[f64]) -> f64 {
    section_a
        .iter()
        .zip(section_b.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max)
}

pub fn total_gluing_defect(
    sections: &[Vec<f64>],
    overlaps: &[(usize, usize, usize, usize)],
) -> f64 {
    overlaps
        .iter()
        .map(|&(i, j, start_i, start_j)| {
            let len = (sections[i].len() - start_i).min(sections[j].len() - start_j);
            gluing_defect(
                &sections[i][start_i..start_i + len],
                &sections[j][start_j..start_j + len],
            )
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_action_functional_free_particle() {
        let dt = 0.01_f64;
        let v = 2.0_f64; // uniform speed
        let t_final = 1.0_f64;
        let n = (t_final / dt) as usize;
        let path: Vec<f64> = (0..=n).map(|i| v * i as f64 * dt).collect();
        let s = action_functional(&path, dt, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!((s - 2.0).abs() < 0.05, "Expected S≈2.0, got {}", s);
    }

    #[test]
    fn test_action_functional_constant_path() {
        let path = vec![3.0_f64; 101];
        let s = action_functional(&path, 0.01, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!(s.abs() < 1e-6, "Constant path should give S≈0, got {}", s);
    }

    #[test]
    fn test_gluing_defect_identical_sections() {
        let s = vec![1.0_f64, 2.0, 3.0];
        assert_eq!(gluing_defect(&s, &s), 0.0);
    }

    #[test]
    fn test_gluing_defect_known_value() {
        let a = vec![0.0_f64, 1.0, 2.0];
        let b = vec![0.5_f64, 1.5, 2.5];
        assert!((gluing_defect(&a, &b) - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_total_gluing_defect_single_overlap() {
        let sections = vec![vec![0.0_f64, 1.0, 2.0], vec![0.5_f64, 1.5, 2.5]];
        let overlaps = vec![(0usize, 1usize, 0usize, 0usize)];
        let d = total_gluing_defect(&sections, &overlaps);
        assert!((d - 0.5).abs() < 1e-14, "Expected 0.5, got {}", d);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__euler_lagrange.rs
