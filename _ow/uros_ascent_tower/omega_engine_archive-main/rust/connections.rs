// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__connections.rs bytes=10231 sha256=7c58fe5298ebc9ce1e0ad8513d3c10cea7475410dbdc32057e9f24e7c86b6add
//! # L055 — Connections on Fiber Bundles
//! status: Coal
//! A connection on a fiber bundle specifies how to differentiate sections.
//! The curvature F = d + [,] measures the failure of parallel transport.
//!
//! ## Key results implemented:
//! - For U(1) line bundles: F = dA (abelian, no bracket term)
//! - Monopole connection on S^2: A_N, A_S with transition on equator
//! - Transition function winding number = topological charge
//!
//! Tower: down -> l054 (vector bundles), up -> l056 (characteristic classes), l172 (holonomy)

/// Connection 1-form: ω ∈ Ω¹(M; 𝔤) for gauge group G.
/// Here: represented as a matrix-valued 1-form at each point.
#[derive(Debug, Clone)]
pub struct Connection {
    pub one_form: Vec<Vec<Vec<f64>>>,
} // [point][basis_dir][matrix_entry]

impl Connection {
    pub fn flat(n_points: usize, n_dirs: usize, fiber_dim: usize) -> Self {
        Self {
            one_form: vec![vec![vec![0.0; fiber_dim * fiber_dim]; n_dirs]; n_points],
        }
    }
}

/// Curvature 2-form: F = dω + ω∧ω.
/// For a U(1) connection: F = dA (Faraday tensor).
/// Nonzero F → nontrivial holonomy.
pub fn curvature_u1(a: &[f64], dx: f64) -> Vec<f64> {
    // F_{ij} = ∂_i A_j - ∂_j A_i for 1-form A
    let n = a.len();
    (1..n).map(|i| (a[i] - a[i - 1]) / dx).collect() // dA via finite differences
}

/// Holonomy of a U(1) connection around a loop: exp(i ∮ A·dx).
pub fn u1_holonomy(a_field: &[f64], dx: f64) -> (f64, f64) {
    // (cos θ, sin θ)
    let theta: f64 = a_field.iter().map(|&a| a * dx).sum();
    (theta.cos(), theta.sin())
}

/// Chern number c₁: integral of curvature F over compact surface = integer.
pub fn chern_number_approx(curvature: &[f64], area_element: f64) -> f64 {
    curvature.iter().sum::<f64>() * area_element / (2.0 * std::f64::consts::PI)
}

// ============================================================================
// Monopole Connection — Problem 4 Implementation
// ============================================================================

/// Dirac monopole connection on S^2 (north patch).
///
/// A_N = g_m * (1 - cos(theta)) * d(phi)
///
/// where g_m is the monopole charge, theta is polar angle, phi is azimuthal.
/// This is singular at the south pole (theta = pi).
///
/// Returns the phi-component A_phi of the connection 1-form.
pub fn monopole_connection_north(g_m: f64, theta: f64) -> f64 {
    g_m * (1.0 - theta.cos())
}

/// Dirac monopole connection on S^2 (south patch).
///
/// A_S = -g_m * (1 + cos(theta)) * d(phi)
///
/// This is singular at the north pole (theta = 0).
///
/// Returns the phi-component A_phi of the connection 1-form.
pub fn monopole_connection_south(g_m: f64, theta: f64) -> f64 {
    -g_m * (1.0 + theta.cos())
}

/// Transition function on the equator (theta = pi/2).
///
/// g_NS = exp(-2i * g_m * phi)
///
/// Returns (cos(arg), sin(arg)) where arg = -2 * g_m * phi.
pub fn monopole_transition_function(g_m: f64, phi: f64) -> (f64, f64) {
    let arg = -2.0 * g_m * phi;
    (arg.cos(), arg.sin())
}

/// Compute the winding number of a U(1) transition function.
///
/// For g(phi) = exp(i * n * phi), the winding number is n.
/// This is the number of times g wraps around U(1) as phi goes 0 -> 2pi.
///
/// For the monopole: winding = -2 * g_m, so c_1 = 2 * g_m.
///
/// The winding number MUST be an integer for a well-defined bundle.
/// This is the topological quantization condition.
pub fn transition_winding_number(g_m: f64) -> f64 {
    // For monopole transition g_NS = exp(-2i g_m phi):
    // As phi goes 0 -> 2pi, the argument changes by -4 pi g_m.
    // Winding number = argument change / 2pi = -2 g_m.
    -2.0 * g_m
}

/// Check if a monopole charge satisfies Dirac quantization.
///
/// The Dirac quantization condition requires:
///   2 * g_m * g_e = n (integer)
///
/// For unit electric charge g_e = 1: g_m must be a half-integer.
/// The winding number 2*g_m must be an integer.
///
/// Returns (is_quantized, nearest_quantized_charge).
pub fn dirac_quantization_check(g_m: f64, tolerance: f64) -> (bool, f64) {
    // Winding number must be integer
    let winding = transition_winding_number(g_m);
    let nearest_int = winding.round();
    let is_quantized = (winding - nearest_int).abs() < tolerance;
    let quantized_charge = -nearest_int / 2.0;
    (is_quantized, quantized_charge)
}

/// Curvature of the monopole connection.
///
/// F = dA = g_m * sin(theta) * d(theta) ^ d(phi)
///
/// The curvature 2-form on S^2. Its integral gives 4*pi*g_m = 2*pi * c_1.
pub fn monopole_curvature(g_m: f64, theta: f64) -> f64 {
    g_m * theta.sin()
}

/// Integrate monopole curvature over S^2 to get the first Chern number.
///
/// c_1 = (i/2pi) * integral_S^2 F = (1/2pi) * integral_0^2pi dphi * integral_0^pi dtheta * g_m * sin(theta)
///     = (1/2pi) * 2pi * 2 * g_m = 2 * g_m
///
/// This is exact (not numerical) for the monopole.
pub fn monopole_chern_number(g_m: f64) -> f64 {
    2.0 * g_m
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_flat_connection_no_curvature() {
        let a = vec![0.0; 10];
        let f = curvature_u1(&a, 0.1);
        assert!(f.iter().all(|x| x.abs() < 1e-10));
    }

    // ========================================================================
    // Problem 4 Tests: Holonomy and Characteristic Classes
    // ========================================================================

    #[test]
    fn test_monopole_connection_patches_agree_on_equator() {
        // At theta = pi/2 (equator), A_N and A_S should differ by a gauge transform
        let g_m = 1.0;
        let theta = PI / 2.0;
        let a_n = monopole_connection_north(g_m, theta);
        let a_s = monopole_connection_south(g_m, theta);
        // A_S - A_N = -2 g_m (the gauge transform contribution)
        let diff = a_s - a_n;
        assert!(
            (diff - (-2.0 * g_m)).abs() < 1e-10,
            "Connection patches must differ by gauge transform on equator"
        );
    }

    #[test]
    fn test_monopole_chern_number_unit_charge() {
        // Monopole with g_m = 0.5 (minimal Dirac monopole) has c_1 = 1
        let c1 = monopole_chern_number(0.5);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "Minimal monopole must have c_1 = 1"
        );
    }

    #[test]
    fn test_monopole_chern_number_charge_3() {
        // Monopole with g_m = 1.5 has c_1 = 3
        let c1 = monopole_chern_number(1.5);
        assert!((c1 - 3.0).abs() < 1e-10, "g_m = 1.5 must give c_1 = 3");
    }

    #[test]
    fn test_dirac_quantization_valid() {
        // Half-integer monopole charges are quantized
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0, 2.5]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let (is_q, _) = dirac_quantization_check(g_m, 1e-10);
                        assert!(is_q, "g_m = {} should satisfy Dirac quantization", g_m);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_dirac_quantization_invalid() {
        // Non-half-integer charges fail quantization
        let (is_q, nearest) = dirac_quantization_check(0.3, 1e-10);
        assert!(!is_q, "g_m = 0.3 should NOT satisfy Dirac quantization");
        assert!(
            (nearest - 0.5).abs() < 1e-10,
            "Nearest quantized charge should be 0.5"
        );
    }

    #[test]
    fn test_transition_winding_number_integrality() {
        // For quantized monopoles, winding number must be integer
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let winding = transition_winding_number(g_m);
                        let rounded = winding.round();
                        assert!(
                            (winding - rounded).abs() < 1e-10,
                            "Winding number {} for g_m = {} must be integer",
                            winding,
                            g_m
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_transition_function_periodicity() {
        // Transition function must be single-valued: g(2pi) = g(0)
        let g_m = 1.0; // quantized
        let (re_0, im_0) = monopole_transition_function(g_m, 0.0);
        let (re_2pi, im_2pi) = monopole_transition_function(g_m, 2.0 * PI);
        assert!(
            (re_0 - re_2pi).abs() < 1e-10 && (im_0 - im_2pi).abs() < 1e-10,
            "Transition function must be periodic for quantized charge"
        );
    }

    #[test]
    fn test_curvature_integrates_to_chern_number() {
        // Numerical integration of F over S^2 should give 2*pi*c_1
        let g_m = 1.0;
        let n_theta = 100;
        let n_phi = 100;
        let d_theta = PI / (n_theta as f64);
        let d_phi = 2.0 * PI / (n_phi as f64);

        let mut integral = 0.0;
        {
            let mut __iter = (0..n_theta).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let theta = (i as f64 + 0.5) * d_theta;
                        let f = monopole_curvature(g_m, theta);
                        // The integrand is independent of phi, so we multiply by n_phi
                        integral += f * d_theta * d_phi * (n_phi as f64);
                    }
                    None => break,
                }
            }
        }

        // integral = 4*pi*g_m, so c_1 = integral / (2*pi)
        let c1 = integral / (2.0 * PI);
        assert!(
            (c1 - 2.0 * g_m).abs() < 0.1,
            "Numerical c_1 = {} should equal 2*g_m = {}",
            c1,
            2.0 * g_m
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__connections.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__connections.rs bytes=5894 sha256=4b7e713b52dffd8067fe0f76dea96cd7cddc7c3de478bb28b781752c140e70c4

#[derive(Debug, Clone)]
pub struct Connection {
    pub one_form: Vec<Vec<Vec<f64>>>,
} // [point][basis_dir][matrix_entry]

impl Connection {
    pub fn flat(n_points: usize, n_dirs: usize, fiber_dim: usize) -> Self {
        Self {
            one_form: vec![vec![vec![0.0; fiber_dim * fiber_dim]; n_dirs]; n_points],
        }
    }
}

pub fn curvature_u1(a: &[f64], dx: f64) -> Vec<f64> {
    let n = a.len();
    (1..n).map(|i| (a[i] - a[i - 1]) / dx).collect() // dA via finite differences
}

pub fn u1_holonomy(a_field: &[f64], dx: f64) -> (f64, f64) {
    let theta: f64 = a_field.iter().map(|&a| a * dx).sum();
    (theta.cos(), theta.sin())
}

pub fn chern_number_approx(curvature: &[f64], area_element: f64) -> f64 {
    curvature.iter().sum::<f64>() * area_element / (2.0 * std::f64::consts::PI)
}

pub fn monopole_connection_north(g_m: f64, theta: f64) -> f64 {
    g_m * (1.0 - theta.cos())
}

pub fn monopole_connection_south(g_m: f64, theta: f64) -> f64 {
    -g_m * (1.0 + theta.cos())
}

pub fn monopole_transition_function(g_m: f64, phi: f64) -> (f64, f64) {
    let arg = -2.0 * g_m * phi;
    (arg.cos(), arg.sin())
}

pub fn transition_winding_number(g_m: f64) -> f64 {
    -2.0 * g_m
}

pub fn dirac_quantization_check(g_m: f64, tolerance: f64) -> (bool, f64) {
    let winding = transition_winding_number(g_m);
    let nearest_int = winding.round();
    let is_quantized = (winding - nearest_int).abs() < tolerance;
    let quantized_charge = -nearest_int / 2.0;
    (is_quantized, quantized_charge)
}

pub fn monopole_curvature(g_m: f64, theta: f64) -> f64 {
    g_m * theta.sin()
}

pub fn monopole_chern_number(g_m: f64) -> f64 {
    2.0 * g_m
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_flat_connection_no_curvature() {
        let a = vec![0.0; 10];
        let f = curvature_u1(&a, 0.1);
        assert!(f.iter().all(|x| x.abs() < 1e-10));
    }

    #[test]
    fn test_monopole_connection_patches_agree_on_equator() {
        let g_m = 1.0;
        let theta = PI / 2.0;
        let a_n = monopole_connection_north(g_m, theta);
        let a_s = monopole_connection_south(g_m, theta);
        let diff = a_s - a_n;
        assert!(
            (diff - (-2.0 * g_m)).abs() < 1e-10,
            "Connection patches must differ by gauge transform on equator"
        );
    }

    #[test]
    fn test_monopole_chern_number_unit_charge() {
        let c1 = monopole_chern_number(0.5);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "Minimal monopole must have c_1 = 1"
        );
    }

    #[test]
    fn test_monopole_chern_number_charge_3() {
        let c1 = monopole_chern_number(1.5);
        assert!((c1 - 3.0).abs() < 1e-10, "g_m = 1.5 must give c_1 = 3");
    }

    #[test]
    fn test_dirac_quantization_valid() {
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0, 2.5]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let (is_q, _) = dirac_quantization_check(g_m, 1e-10);
                        assert!(is_q, "g_m = {} should satisfy Dirac quantization", g_m);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_dirac_quantization_invalid() {
        let (is_q, nearest) = dirac_quantization_check(0.3, 1e-10);
        assert!(!is_q, "g_m = 0.3 should NOT satisfy Dirac quantization");
        assert!(
            (nearest - 0.5).abs() < 1e-10,
            "Nearest quantized charge should be 0.5"
        );
    }

    #[test]
    fn test_transition_winding_number_integrality() {
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let winding = transition_winding_number(g_m);
                        let rounded = winding.round();
                        assert!(
                            (winding - rounded).abs() < 1e-10,
                            "Winding number {} for g_m = {} must be integer",
                            winding,
                            g_m
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_transition_function_periodicity() {
        let g_m = 1.0; // quantized
        let (re_0, im_0) = monopole_transition_function(g_m, 0.0);
        let (re_2pi, im_2pi) = monopole_transition_function(g_m, 2.0 * PI);
        assert!(
            (re_0 - re_2pi).abs() < 1e-10 && (im_0 - im_2pi).abs() < 1e-10,
            "Transition function must be periodic for quantized charge"
        );
    }

    #[test]
    fn test_curvature_integrates_to_chern_number() {
        let g_m = 1.0;
        let n_theta = 100;
        let n_phi = 100;
        let d_theta = PI / (n_theta as f64);
        let d_phi = 2.0 * PI / (n_phi as f64);

        let mut integral = 0.0;
        {
            let mut __iter = (0..n_theta).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let theta = (i as f64 + 0.5) * d_theta;
                        let f = monopole_curvature(g_m, theta);
                        integral += f * d_theta * d_phi * (n_phi as f64);
                    }
                    None => break,
                }
            }
        }

        let c1 = integral / (2.0 * PI);
        assert!(
            (c1 - 2.0 * g_m).abs() < 0.1,
            "Numerical c_1 = {} should equal 2*g_m = {}",
            c1,
            2.0 * g_m
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__connections.rs
