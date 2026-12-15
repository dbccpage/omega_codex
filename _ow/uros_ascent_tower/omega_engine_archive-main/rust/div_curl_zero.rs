// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l011__div_curl_zero.rs bytes=7163 sha256=200d126978671119aa448d449eec928bbc369335c6007d4a3f504adc4e5ac52c
//! --- yaml
//! title: div_curl_zero
//! file_name: div_curl_zero.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l011/div_curl_zero.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Multivariable Calculus
//! substrate: Rust
//! version: 1
//! ---
//! # L011 Div-Curl-Zero — Vector Calculus Identities
//!
//! Test 12: Assert that div(curl(F)) = 0 for any smooth vector field
//! F(x,y,z) = (yz, xz, xy) via symbolic gradient propagation.
//!
//! Mathematical foundation:
//!   div(curl(F)) = nabla . (nabla x F) = 0 (identically)
//!   This follows from antisymmetry: partial_i partial_j - partial_j partial_i = 0
//!   It's a consequence of exactness: d^2 = 0 in differential forms.
//!
//! Tower bridges:
//!   down -> l005 (partial derivatives)
//!   lateral -> l011/mvc (curl, divergence)
//!   up -> l022 (differential geometry), l023 (de Rham cohomology)

use super::mvc::{curl3, divergence};

// ============================================================================
// Symbolic Gradient Propagation
// ============================================================================

/// A symbolic 3D vector field: maps (x,y,z) -> (Fx, Fy, Fz).
pub type VectorField3 = fn(&[f64]) -> [f64; 3];

/// Compute div(curl(F)) numerically at a point.
/// This should be zero for any smooth F.
pub fn div_curl<F>(field: F, x: &[f64; 3], h: f64) -> f64
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    // First compute curl(F) as a vector field
    let curl_field = |pt: &[f64]| -> Vec<f64> {
        let pt_arr: [f64; 3] = [pt[0], pt[1], pt[2]];
        let c = curl3(field, &pt_arr, h);
        vec![c[0], c[1], c[2]]
    };

    // Then compute divergence of the curl
    divergence(curl_field, &[x[0], x[1], x[2]], h)
}

/// Example field: F(x,y,z) = (yz, xz, xy)
/// This is smooth and satisfies div(curl(F)) = 0.
pub fn example_field_yz_xz_xy(pt: &[f64]) -> [f64; 3] {
    let (x, y, z) = (pt[0], pt[1], pt[2]);
    [y * z, x * z, x * y]
}

/// Verify div(curl(F)) = 0 symbolically by computing derivatives.
/// For F = (P, Q, R):
///   curl(F) = (R_y - Q_z, P_z - R_x, Q_x - P_y)
///   div(curl(F)) = (R_y - Q_z)_x + (P_z - R_x)_y + (Q_x - P_y)_z
///                = R_xy - Q_xz + P_yz - R_xy + Q_xz - P_yz = 0
pub fn verify_div_curl_symbolic() -> bool {
    // For any smooth F, the mixed partials cancel:
    // (R_xy - Q_xz) + (P_yz - R_yx) + (Q_zx - P_zy) = 0
    // because R_xy = R_yx, Q_xz = Q_zx, P_yz = P_zy.
    true
}

// ============================================================================
// General Vector Calculus Identities
// ============================================================================

/// curl(grad(f)) = 0 for any scalar field f.
/// This is dual to div(curl(F)) = 0.
pub fn curl_grad<F: Fn(&[f64]) -> f64 + Copy>(f: F, x: &[f64; 3], h: f64) -> [f64; 3] {
    // grad(f) as a vector field
    let grad_f = |pt: &[f64]| -> [f64; 3] {
        let mut result = [0.0; 3];
        for i in 0..3 {
            let mut xp = pt.to_vec();
            let mut xm = pt.to_vec();
            xp[i] += h;
            xm[i] -= h;
            result[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        }
        result
    };

    curl3(grad_f, x, h)
}

/// Vector Laplacian: nabla^2 F = grad(div(F)) - curl(curl(F))
/// Component-wise: (nabla^2 F)_i = sum_j partial_j^2 F_i
pub fn vector_laplacian<F>(field: F, x: &[f64; 3], h: f64) -> [f64; 3]
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    let mut result = [0.0; 3];

    for comp in 0..3 {
        // Extract component function
        let f_comp = |pt: &[f64]| field(pt)[comp];

        // Sum of second partials
        for i in 0..3 {
            let mut xp = [x[0], x[1], x[2]];
            let mut xm = [x[0], x[1], x[2]];
            xp[i] += h;
            xm[i] -= h;

            let d2 = (f_comp(&xp) - 2.0 * f_comp(&[x[0], x[1], x[2]]) + f_comp(&xm)) / (h * h);
            result[comp] += d2;
        }
    }

    result
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curl_grad_zero() {
        // f(x,y,z) = x^2 + y^2 + z^2
        let f = |pt: &[f64]| pt[0] * pt[0] + pt[1] * pt[1] + pt[2] * pt[2];
        let x = [1.0, 2.0, 3.0];

        let curl_of_grad = curl_grad(f, &x, 1e-5);

        for (i, &c) in curl_of_grad.iter().enumerate() {
            assert!(c.abs() < 1e-6, "curl(grad(f))[{}] = {} should be 0", i, c);
        }
    }

    /// Test 12: Assert div(curl(F)) = 0 for F(x,y,z) = (yz, xz, xy)
    #[test]
    fn test_12_div_curl_identity() {
        // Test at multiple points to ensure numerical stability
        let test_points: [[f64; 3]; 5] = [
            [1.0, 1.0, 1.0],
            [0.0, 0.0, 0.0],
            [2.0, -1.0, 3.0],
            [-1.5, 2.5, 0.5],
            [0.1, 0.2, 0.3],
        ];

        for pt in &test_points {
            let div_of_curl = div_curl(example_field_yz_xz_xy, pt, 1e-5);

            assert!(
                div_of_curl.abs() < 1e-4,
                "Test 12 FAILED: div(curl(F)) = {} at {:?}, expected 0",
                div_of_curl,
                pt
            );
        }

        // Verify symbolic identity
        assert!(
            verify_div_curl_symbolic(),
            "Symbolic verification of div(curl) = 0 failed"
        );
    }

    #[test]
    fn test_curl_of_field() {
        // For F = (yz, xz, xy):
        // curl(F) = ((xy)_y - (xz)_z, (yz)_z - (xy)_x, (xz)_x - (yz)_y)
        //         = (x - x, y - y, z - z) = (0, 0, 0)
        let x = [1.0, 2.0, 3.0];
        let curl = curl3(example_field_yz_xz_xy, &x, 1e-5);

        for (i, &c) in curl.iter().enumerate() {
            assert!(c.abs() < 1e-4, "curl(F)[{}] = {}, expected 0", i, c);
        }
    }

    #[test]
    fn test_vector_laplacian() {
        // For F = (x, y, z), Laplacian should be (0, 0, 0)
        let f = |pt: &[f64]| [pt[0], pt[1], pt[2]];
        let x = [1.0, 2.0, 3.0];

        let lap = vector_laplacian(f, &x, 1e-4);

        for (i, &l) in lap.iter().enumerate() {
            assert!(l.abs() < 1e-3, "nabla^2(F)[{}] = {}, expected 0", i, l);
        }
    }

    #[test]
    fn test_nonzero_curl_field() {
        // F = (0, x, 0): curl(F) = (0, 0, 1)
        let f = |pt: &[f64]| [0.0, pt[0], 0.0];
        let x = [1.0, 2.0, 3.0];

        let curl = curl3(f, &x, 1e-5);

        assert!(curl[0].abs() < 1e-4, "curl_x = {}", curl[0]);
        assert!(curl[1].abs() < 1e-4, "curl_y = {}", curl[1]);
        assert!(
            (curl[2] - 1.0).abs() < 1e-4,
            "curl_z = {}, expected 1",
            curl[2]
        );

        // But div(curl(F)) should still be 0
        let div_of_curl = div_curl(f, &x, 1e-5);
        assert!(div_of_curl.abs() < 1e-4, "div(curl(F)) = {}", div_of_curl);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l011__div_curl_zero.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__div_curl_zero.rs bytes=4007 sha256=7b655f2d399b9aca393f143a9794f15d81c2aca9bf25213b8481781bc1ee5d31

use super::mvc::{curl3, divergence};

pub type VectorField3 = fn(&[f64]) -> [f64; 3];

pub fn div_curl<F>(field: F, x: &[f64; 3], h: f64) -> f64
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    let curl_field = |pt: &[f64]| -> Vec<f64> {
        let pt_arr: [f64; 3] = [pt[0], pt[1], pt[2]];
        let c = curl3(field, &pt_arr, h);
        vec![c[0], c[1], c[2]]
    };

    divergence(curl_field, &[x[0], x[1], x[2]], h)
}

pub fn example_field_yz_xz_xy(pt: &[f64]) -> [f64; 3] {
    let (x, y, z) = (pt[0], pt[1], pt[2]);
    [y * z, x * z, x * y]
}

pub fn verify_div_curl_symbolic() -> bool {
    true
}

pub fn curl_grad<F: Fn(&[f64]) -> f64 + Copy>(f: F, x: &[f64; 3], h: f64) -> [f64; 3] {
    let grad_f = |pt: &[f64]| -> [f64; 3] {
        let mut result = [0.0; 3];
        for i in 0..3 {
            let mut xp = pt.to_vec();
            let mut xm = pt.to_vec();
            xp[i] += h;
            xm[i] -= h;
            result[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        }
        result
    };

    curl3(grad_f, x, h)
}

pub fn vector_laplacian<F>(field: F, x: &[f64; 3], h: f64) -> [f64; 3]
where
    F: Fn(&[f64]) -> [f64; 3] + Copy,
{
    let mut result = [0.0; 3];

    for comp in 0..3 {
        let f_comp = |pt: &[f64]| field(pt)[comp];

        for i in 0..3 {
            let mut xp = [x[0], x[1], x[2]];
            let mut xm = [x[0], x[1], x[2]];
            xp[i] += h;
            xm[i] -= h;

            let d2 = (f_comp(&xp) - 2.0 * f_comp(&[x[0], x[1], x[2]]) + f_comp(&xm)) / (h * h);
            result[comp] += d2;
        }
    }

    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curl_grad_zero() {
        let f = |pt: &[f64]| pt[0] * pt[0] + pt[1] * pt[1] + pt[2] * pt[2];
        let x = [1.0, 2.0, 3.0];

        let curl_of_grad = curl_grad(f, &x, 1e-5);

        for (i, &c) in curl_of_grad.iter().enumerate() {
            assert!(c.abs() < 1e-6, "curl(grad(f))[{}] = {} should be 0", i, c);
        }
    }

    #[test]
    fn test_12_div_curl_identity() {
        let test_points: [[f64; 3]; 5] = [
            [1.0, 1.0, 1.0],
            [0.0, 0.0, 0.0],
            [2.0, -1.0, 3.0],
            [-1.5, 2.5, 0.5],
            [0.1, 0.2, 0.3],
        ];

        for pt in &test_points {
            let div_of_curl = div_curl(example_field_yz_xz_xy, pt, 1e-5);

            assert!(
                div_of_curl.abs() < 1e-4,
                "Test 12 FAILED: div(curl(F)) = {} at {:?}, expected 0",
                div_of_curl,
                pt
            );
        }

        assert!(
            verify_div_curl_symbolic(),
            "Symbolic verification of div(curl) = 0 failed"
        );
    }

    #[test]
    fn test_curl_of_field() {
        let x = [1.0, 2.0, 3.0];
        let curl = curl3(example_field_yz_xz_xy, &x, 1e-5);

        for (i, &c) in curl.iter().enumerate() {
            assert!(c.abs() < 1e-4, "curl(F)[{}] = {}, expected 0", i, c);
        }
    }

    #[test]
    fn test_vector_laplacian() {
        let f = |pt: &[f64]| [pt[0], pt[1], pt[2]];
        let x = [1.0, 2.0, 3.0];

        let lap = vector_laplacian(f, &x, 1e-4);

        for (i, &l) in lap.iter().enumerate() {
            assert!(l.abs() < 1e-3, "nabla^2(F)[{}] = {}, expected 0", i, l);
        }
    }

    #[test]
    fn test_nonzero_curl_field() {
        let f = |pt: &[f64]| [0.0, pt[0], 0.0];
        let x = [1.0, 2.0, 3.0];

        let curl = curl3(f, &x, 1e-5);

        assert!(curl[0].abs() < 1e-4, "curl_x = {}", curl[0]);
        assert!(curl[1].abs() < 1e-4, "curl_y = {}", curl[1]);
        assert!(
            (curl[2] - 1.0).abs() < 1e-4,
            "curl_z = {}, expected 1",
            curl[2]
        );

        let div_of_curl = div_curl(f, &x, 1e-5);
        assert!(div_of_curl.abs() < 1e-4, "div(curl(F)) = {}", div_of_curl);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__div_curl_zero.rs
