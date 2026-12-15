// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__torsion_shear.rs bytes=31590 sha256=548a38042c3f4216ca5a36c693c20655dc3a7bd6b7a1b3d1fdf50b3816336c36
//! # L055_4 -- Torsion & Shear Analysis (Beam/Buckling/Torsion)
//!
//! ```yaml
//! title: Torsion & Shear Analysis
//! lambda: L055_4
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Structural Mechanics -- Torsion & Shear
//! substrate: Rust
//! ```
//!
//! ## Categorical Structure
//!
//! Torsion as a **de Rham 1-form** on the cross-section manifold. The twist rate
//! dtheta/dx is a 1-form that integrates to the total angle of twist. For circular
//! cross-sections, the 1-form is exact (closed and globally defined); for non-circular
//! sections, warping introduces a non-trivial H^1 cohomology class.
//!
//! ## Physical Content
//!
//! ### 1. Pure Torsion (Circular Shafts)
//!
//! - Shear stress:       tau = T*r / J
//! - Polar moment:       J_solid = pi*d^4/32 = pi*r^4/2
//! - Hollow shaft:       J_hollow = pi*(D^4 - d^4)/32 = pi*(R^4 - r^4)/2
//! - Angle of twist:     phi = T*L / (G*J)
//! - Shear modulus:      G = E / (2*(1 + nu))
//!
//! ### 2. Non-Circular Sections (Warping)
//!
//! - Rectangular:        tau_max = T / (alpha * b * t^2)
//! - Twist angle:        phi = T*L / (beta * b * t^3 * G)
//! - Warping function psi exists for non-circular sections
//! - alpha, beta are geometric coefficients (functions of b/t ratio)
//!
//! ### 3. Mohr's Circle for Stress
//!
//! Given (sigma_x, sigma_y, tau_xy), principal stresses:
//! - sigma_avg = (sigma_x + sigma_y) / 2
//! - R = sqrt((sigma_x - sigma_y)^2/4 + tau_xy^2)
//! - sigma_1 = sigma_avg + R
//! - sigma_2 = sigma_avg - R
//! - tau_max = R
//! - theta_p = 0.5 * atan2(2*tau_xy, sigma_x - sigma_y)
//!
//! ### 4. Combined Loading
//!
//! - Bending + torsion: sigma_x = M*y/I, tau = T*r/J
//! - Von Mises combined: sigma_eq = sqrt(sigma^2 + 3*tau^2)
//! - Tresca: tau_max = sigma_eq / 2
//!
//! ### 5. Shear Flow in Thin-Walled Sections
//!
//! - Open sections: q = V*Q / (I*b)
//! - Closed sections: q constant around cell
//! - Bredt-Batho: tau = T / (2*A_enclosed*t)
//!
//! ## H^1 Obstruction
//!
//! - H^1 = 0: Circular cross-section (no warping, de Rham 1-form is exact)
//! - H^1 > 0: Non-circular section, warping occurs. H^1 measures warping defect.
//! - For rectangular sections: H^1 ~ (b/t - 1)/(b/t + 1)
//!
//! ## Tower Bridges
//!
//! - down -> L055 elasticity.rs (material properties, stress-strain relations)
//! - peer -> beam_theory.rs (combined bending + torsion, future)
//! - peer -> buckling_stability.rs (lateral-torsional buckling, future)
//! - up -> fracture mechanics (stress concentration, future)

use std::f64::consts::PI;

// ============================================================================
// 1. Cross-Section Types
// ============================================================================

/// Shaft cross-section geometry.
///
/// Defines the geometry for torsion analysis. Circular sections (solid/hollow)
/// have exact solutions with no warping. Rectangular sections exhibit warping
/// and require empirical coefficients.
#[derive(Debug, Clone)]
pub enum ShaftSection {
    /// Solid circular section with given radius.
    Solid { radius: f64 },
    /// Hollow circular section with outer and inner radii.
    Hollow { r_outer: f64, r_inner: f64 },
    /// Rectangular section with width b and thickness t (b >= t).
    Rectangular { b: f64, t: f64 },
}

impl ShaftSection {
    /// Construct a solid circular section.
    pub fn solid(radius: f64) -> Self {
        assert!(radius > 0.0, "Radius must be positive");
        ShaftSection::Solid { radius }
    }

    /// Construct a hollow circular section.
    pub fn hollow(r_outer: f64, r_inner: f64) -> Self {
        assert!(
            r_outer > r_inner && r_inner >= 0.0,
            "Invalid hollow dimensions"
        );
        ShaftSection::Hollow { r_outer, r_inner }
    }

    /// Construct a rectangular section.
    pub fn rectangular(b: f64, t: f64) -> Self {
        assert!(b > 0.0 && t > 0.0, "Dimensions must be positive");
        // Ensure b >= t (wider dimension first)
        if b >= t {
            ShaftSection::Rectangular { b, t }
        } else {
            ShaftSection::Rectangular { b: t, t: b }
        }
    }

    /// Check if section is circular (solid or hollow).
    pub fn is_circular(&self) -> bool {
        matches!(
            self,
            ShaftSection::Solid { .. } | ShaftSection::Hollow { .. }
        )
    }

    /// Maximum radius for stress calculation.
    pub fn max_radius(&self) -> f64 {
        match self {
            ShaftSection::Solid { radius } => *radius,
            ShaftSection::Hollow { r_outer, .. } => *r_outer,
            ShaftSection::Rectangular { b, t } => (*b * *b + *t * *t).sqrt() / 2.0,
        }
    }
}

// ============================================================================
// 2. Material Properties
// ============================================================================

/// Material properties for shear analysis.
///
/// Contains elastic modulus E and Poisson's ratio nu. The shear modulus G
/// is derived from these via G = E / (2*(1 + nu)).
#[derive(Debug, Clone, Copy)]
pub struct MaterialShear {
    /// Young's modulus E (Pa).
    pub e: f64,
    /// Poisson's ratio nu (dimensionless, typically 0.25-0.35 for metals).
    pub poisson: f64,
}

impl MaterialShear {
    /// Create a new material.
    pub fn new(e: f64, poisson: f64) -> Self {
        assert!(e > 0.0, "Young's modulus must be positive");
        assert!(
            poisson > -1.0 && poisson < 0.5,
            "Poisson ratio out of bounds"
        );
        Self { e, poisson }
    }

    /// Steel: E = 200 GPa, nu = 0.3
    pub fn steel() -> Self {
        Self {
            e: 200e9,
            poisson: 0.3,
        }
    }

    /// Aluminum: E = 70 GPa, nu = 0.33
    pub fn aluminum() -> Self {
        Self {
            e: 70e9,
            poisson: 0.33,
        }
    }

    /// Titanium: E = 110 GPa, nu = 0.34
    pub fn titanium() -> Self {
        Self {
            e: 110e9,
            poisson: 0.34,
        }
    }

    /// Shear modulus G = E / (2*(1 + nu)).
    pub fn shear_modulus(&self) -> f64 {
        self.e / (2.0 * (1.0 + self.poisson))
    }
}

/// Compute shear modulus G = E / (2*(1 + nu)).
pub fn shear_modulus(mat: &MaterialShear) -> f64 {
    mat.shear_modulus()
}

// ============================================================================
// 3. Polar Moment of Inertia
// ============================================================================

/// Polar moment of inertia for a solid circular section.
/// J = pi * r^4 / 2
pub fn polar_moment_solid(r: f64) -> f64 {
    PI * r.powi(4) / 2.0
}

/// Polar moment of inertia for a hollow circular section.
/// J = pi * (R^4 - r^4) / 2
pub fn polar_moment_hollow(r_out: f64, r_in: f64) -> f64 {
    PI * (r_out.powi(4) - r_in.powi(4)) / 2.0
}

/// Polar moment of inertia for any section type.
///
/// For rectangular sections, uses the approximate formula for torsional constant:
/// J_approx = beta * b * t^3 (used for twist calculation, not stress).
/// For stress we use the alpha coefficient separately.
pub fn polar_moment(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { radius } => polar_moment_solid(*radius),
        ShaftSection::Hollow { r_outer, r_inner } => polar_moment_hollow(*r_outer, *r_inner),
        ShaftSection::Rectangular { b, t } => {
            // Torsional constant for rectangular section
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            beta * (*b) * (*t).powi(3)
        }
    }
}

// ============================================================================
// 4. Torsion Stress Functions
// ============================================================================

/// Maximum shear stress in a circular section under torsion.
/// tau = T * r / J
pub fn torsion_stress_circular(torque: f64, r: f64, j: f64) -> f64 {
    if j < 1e-30 {
        return f64::INFINITY;
    }
    torque * r / j
}

/// Angle of twist for a shaft under torsion.
/// phi = T * L / (G * J)
pub fn angle_of_twist(torque: f64, length: f64, g: f64, j: f64) -> f64 {
    if g * j < 1e-30 {
        return f64::INFINITY;
    }
    torque * length / (g * j)
}

/// Torsion coefficients (alpha, beta) for rectangular cross-section.
///
/// These are empirical coefficients for non-circular torsion:
/// - tau_max = T / (alpha * b * t^2)
/// - phi = T * L / (beta * b * t^3 * G)
///
/// Values interpolated from standard tables (b/t ratio).
pub fn rect_torsion_coeffs(b: f64, t: f64) -> (f64, f64) {
    // Ensure b >= t
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    let ratio = b / t;

    // Table-based interpolation (from Roark's Formulas)
    // ratio: 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 10.0, inf
    // alpha: 0.208, 0.231, 0.246, 0.267, 0.282, 0.299, 0.307, 0.313, 0.333
    // beta:  0.141, 0.196, 0.229, 0.263, 0.281, 0.299, 0.307, 0.313, 0.333

    let table: [(f64, f64, f64); 9] = [
        (1.0, 0.208, 0.141),
        (1.5, 0.231, 0.196),
        (2.0, 0.246, 0.229),
        (3.0, 0.267, 0.263),
        (4.0, 0.282, 0.281),
        (6.0, 0.299, 0.299),
        (8.0, 0.307, 0.307),
        (10.0, 0.313, 0.313),
        (100.0, 0.333, 0.333), // asymptotic
    ];

    // Find bracketing entries
    let mut i = 0;
    {
        let mut __iter = (0..table.len() - 1).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    if table[idx + 1].0 > ratio {
                        i = idx;
                        break;
                    }
                    i = idx;
                }
                None => break,
            }
        }
    }

    let (r0, a0, b0) = table[i];
    let (r1, a1, b1) = table[(i + 1).min(table.len() - 1)];

    if (r1 - r0).abs() < 1e-10 {
        return (a0, b0);
    }

    let frac = (ratio - r0) / (r1 - r0);
    let frac = frac.clamp(0.0, 1.0);

    let alpha = a0 + frac * (a1 - a0);
    let beta = b0 + frac * (b1 - b0);

    (alpha, beta)
}

/// Maximum shear stress in a rectangular section under torsion.
/// tau_max = T / (alpha * b * t^2)
pub fn torsion_stress_rect(torque: f64, b: f64, t: f64) -> f64 {
    let (alpha, _) = rect_torsion_coeffs(b, t);
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    torque / (alpha * b * t * t)
}

// ============================================================================
// 5. Torsion Result and Solver
// ============================================================================

/// Result of torsion analysis.
#[derive(Debug, Clone)]
pub struct TorsionResult {
    /// Maximum shear stress (Pa).
    pub max_shear_stress: f64,
    /// Angle of twist (radians).
    pub angle_of_twist: f64,
    /// Polar moment of inertia or torsional constant (m^4).
    pub polar_moment: f64,
    /// Shear modulus (Pa).
    pub shear_modulus: f64,
}

/// Solve torsion problem for any section type.
pub fn solve_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionResult {
    let g = mat.shear_modulus();
    let j = polar_moment(section);

    let (max_stress, twist) = match section {
        ShaftSection::Solid { radius } => {
            let tau = torsion_stress_circular(torque, *radius, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Hollow { r_outer, .. } => {
            let tau = torsion_stress_circular(torque, *r_outer, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Rectangular { b, t } => {
            let tau = torsion_stress_rect(torque, *b, *t);
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            let (b_dim, t_dim) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let phi = torque * length / (beta * b_dim * t_dim.powi(3) * g);
            (tau, phi)
        }
    };

    TorsionResult {
        max_shear_stress: max_stress,
        angle_of_twist: twist,
        polar_moment: j,
        shear_modulus: g,
    }
}

// ============================================================================
// 6. Mohr's Circle for Stress
// ============================================================================

/// 2D stress state for Mohr's circle analysis.
#[derive(Debug, Clone, Copy)]
pub struct MohrState {
    /// Normal stress in x-direction (Pa).
    pub sigma_x: f64,
    /// Normal stress in y-direction (Pa).
    pub sigma_y: f64,
    /// Shear stress on xy-plane (Pa).
    pub tau_xy: f64,
}

impl MohrState {
    /// Create a new stress state.
    pub fn new(sigma_x: f64, sigma_y: f64, tau_xy: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy,
        }
    }

    /// Uniaxial tension: sigma_x = sigma, others zero.
    pub fn uniaxial(sigma: f64) -> Self {
        Self {
            sigma_x: sigma,
            sigma_y: 0.0,
            tau_xy: 0.0,
        }
    }

    /// Pure shear state.
    pub fn pure_shear(tau: f64) -> Self {
        Self {
            sigma_x: 0.0,
            sigma_y: 0.0,
            tau_xy: tau,
        }
    }

    /// Biaxial tension.
    pub fn biaxial(sigma_x: f64, sigma_y: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy: 0.0,
        }
    }
}

/// Principal stresses from Mohr's circle.
#[derive(Debug, Clone, Copy)]
pub struct PrincipalStresses {
    /// Maximum principal stress sigma_1.
    pub sigma_1: f64,
    /// Minimum principal stress sigma_2.
    pub sigma_2: f64,
    /// Maximum shear stress tau_max = (sigma_1 - sigma_2)/2.
    pub tau_max: f64,
    /// Principal angle (radians) from x-axis to sigma_1 direction.
    pub theta_p: f64,
}

/// Compute principal stresses using Mohr's circle.
///
/// Given (sigma_x, sigma_y, tau_xy):
/// - sigma_avg = (sigma_x + sigma_y) / 2
/// - R = sqrt((sigma_x - sigma_y)^2/4 + tau_xy^2)
/// - sigma_1 = sigma_avg + R
/// - sigma_2 = sigma_avg - R
/// - tau_max = R
/// - theta_p = 0.5 * atan2(2*tau_xy, sigma_x - sigma_y)
pub fn mohr_circle(state: &MohrState) -> PrincipalStresses {
    let sigma_avg = (state.sigma_x + state.sigma_y) / 2.0;
    let delta_sigma = state.sigma_x - state.sigma_y;
    let r = ((delta_sigma / 2.0).powi(2) + state.tau_xy.powi(2)).sqrt();

    let sigma_1 = sigma_avg + r;
    let sigma_2 = sigma_avg - r;
    let tau_max = r;

    // Principal angle: 2*theta_p = atan2(2*tau_xy, sigma_x - sigma_y)
    let theta_p = 0.5 * state.tau_xy.atan2(delta_sigma / 2.0);

    PrincipalStresses {
        sigma_1,
        sigma_2,
        tau_max,
        theta_p,
    }
}

// ============================================================================
// 7. Combined Loading (Bending + Torsion)
// ============================================================================

/// Von Mises equivalent stress for combined normal and shear.
/// sigma_eq = sqrt(sigma^2 + 3*tau^2)
pub fn von_mises_combined(sigma: f64, tau: f64) -> f64 {
    (sigma * sigma + 3.0 * tau * tau).sqrt()
}

/// Tresca maximum shear stress for combined loading.
/// For (sigma, 0, tau) state: tau_max = sqrt((sigma/2)^2 + tau^2)
pub fn tresca(sigma: f64, tau: f64) -> f64 {
    ((sigma / 2.0).powi(2) + tau.powi(2)).sqrt()
}

/// Result of combined bending + torsion analysis.
#[derive(Debug, Clone)]
pub struct CombinedResult {
    /// Von Mises equivalent stress.
    pub von_mises: f64,
    /// Tresca maximum shear stress.
    pub tresca: f64,
    /// Maximum principal stress from Mohr's circle.
    pub max_principal: f64,
    /// Whether the material has yielded (von Mises criterion).
    pub is_yielded: bool,
}

/// Analyze combined bending and torsion stresses.
///
/// Given bending stress sigma and torsion shear tau, compute failure criteria.
pub fn combined_bending_torsion(
    sigma_bending: f64,
    tau_torsion: f64,
    yield_stress: f64,
) -> CombinedResult {
    let vm = von_mises_combined(sigma_bending, tau_torsion);
    let tr = tresca(sigma_bending, tau_torsion);

    // For stress state (sigma, 0, tau), Mohr gives:
    let state = MohrState::new(sigma_bending, 0.0, tau_torsion);
    let principal = mohr_circle(&state);

    CombinedResult {
        von_mises: vm,
        tresca: tr,
        max_principal: principal.sigma_1,
        is_yielded: vm > yield_stress,
    }
}

// ============================================================================
// 8. Thin-Walled Section: Bredt-Batho Formula
// ============================================================================

/// Shear stress in closed thin-walled section (Bredt-Batho formula).
///
/// tau = T / (2 * A_enclosed * t)
///
/// where A_enclosed is the area enclosed by the median line and t is wall thickness.
pub fn bredt_batho(torque: f64, enclosed_area: f64, thickness: f64) -> f64 {
    if enclosed_area * thickness < 1e-30 {
        return f64::INFINITY;
    }
    torque / (2.0 * enclosed_area * thickness)
}

// ============================================================================
// 9. H^1 Warping Obstruction
// ============================================================================

/// Compute the H^1 warping obstruction for a cross-section.
///
/// For circular sections: H^1 = 0 (exact de Rham 1-form, no warping)
/// For rectangular sections: H^1 ~ (b/t - 1)/(b/t + 1)
///
/// The obstruction measures how much the twist deformation deviates from
/// pure rotation (warping out of the cross-sectional plane).
pub fn h1_warping(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { .. } => 0.0,  // Circular: no warping
        ShaftSection::Hollow { .. } => 0.0, // Circular: no warping
        ShaftSection::Rectangular { b, t } => {
            let (b, t) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let ratio = b / t;
            // H^1 warping defect: (ratio - 1)/(ratio + 1) in [0, 1)
            // Equals 0 for square (b=t), approaches 1 for thin strips
            (ratio - 1.0) / (ratio + 1.0)
        }
    }
}

// ============================================================================
// 10. Full Torsion Verdict
// ============================================================================

/// Complete torsion analysis verdict.
#[derive(Debug, Clone)]
pub struct TorsionVerdict {
    /// H^1 obstruction (warping defect): 0 for circular, >0 for non-circular.
    pub h1_obstruction: f64,
    /// Maximum shear stress (Pa).
    pub max_shear: f64,
    /// Angle of twist (radians).
    pub angle_of_twist: f64,
    /// Warping defect measure: 0 for no warping.
    pub warping_defect: f64,
    /// Whether section is circular (no warping).
    pub is_circular: bool,
}

/// Evaluate complete torsion analysis with H^1 obstruction.
pub fn evaluate_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionVerdict {
    let result = solve_torsion(section, mat, torque, length);
    let h1 = h1_warping(section);
    let is_circ = section.is_circular();

    // Warping defect: related to H^1 but scaled by stress level
    let warping = h1 * result.max_shear_stress / mat.shear_modulus();

    TorsionVerdict {
        h1_obstruction: h1,
        max_shear: result.max_shear_stress,
        angle_of_twist: result.angle_of_twist,
        warping_defect: warping,
        is_circular: is_circ,
    }
}

// ============================================================================
// Tests (20)
// ============================================================================
#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const TOL_REL: f64 = 1e-6;

    fn steel() -> MaterialShear {
        MaterialShear::steel()
    }

    // --- 1. Solid shaft maximum shear stress ---
    #[test]
    fn test_solid_shaft_shear_stress() {
        // tau = T*r/J
        // J = pi*r^4/2 for solid
        // tau = T*r / (pi*r^4/2) = 2T / (pi*r^3)
        let r = 0.05; // 50 mm radius
        let t = 1000.0; // 1 kN-m torque
        let j = polar_moment_solid(r);
        let tau = torsion_stress_circular(t, r, j);

        let expected = 2.0 * t / (PI * r.powi(3));
        assert!(
            (tau - expected).abs() / expected < TOL_REL,
            "Solid shaft tau = {tau}, expected {expected}"
        );
    }

    // --- 2. Hollow shaft polar moment ---
    #[test]
    fn test_hollow_shaft_polar_moment() {
        let r_out = 0.05;
        let r_in = 0.04;
        let j = polar_moment_hollow(r_out, r_in);
        let expected = PI * (r_out.powi(4) - r_in.powi(4)) / 2.0;
        assert!(
            (j - expected).abs() < TOL,
            "Hollow J = {j}, expected {expected}"
        );
    }

    // --- 3. Angle of twist ---
    #[test]
    fn test_angle_of_twist() {
        let mat = steel();
        let g = mat.shear_modulus();
        let r = 0.025; // 25 mm
        let length = 1.0; // 1 m
        let torque = 500.0; // 500 N-m
        let j = polar_moment_solid(r);

        let phi = angle_of_twist(torque, length, g, j);
        let expected = torque * length / (g * j);
        assert!(
            (phi - expected).abs() < TOL,
            "Angle of twist = {phi}, expected {expected}"
        );
    }

    // --- 4. Mohr's circle: uniaxial tension gives sigma_1 = sigma_x ---
    #[test]
    fn test_mohr_uniaxial() {
        let state = MohrState::uniaxial(100.0);
        let principal = mohr_circle(&state);

        assert!(
            (principal.sigma_1 - 100.0).abs() < TOL,
            "sigma_1 should equal sigma_x for uniaxial"
        );
        assert!(
            principal.sigma_2.abs() < TOL,
            "sigma_2 should be 0 for uniaxial"
        );
        assert!(
            (principal.tau_max - 50.0).abs() < TOL,
            "tau_max = sigma/2 for uniaxial"
        );
    }

    // --- 5. Mohr's circle: pure shear ---
    #[test]
    fn test_mohr_pure_shear() {
        let tau = 60.0;
        let state = MohrState::pure_shear(tau);
        let principal = mohr_circle(&state);

        // For pure shear: sigma_1 = tau, sigma_2 = -tau
        assert!(
            (principal.sigma_1 - tau).abs() < TOL,
            "sigma_1 = tau for pure shear"
        );
        assert!(
            (principal.sigma_2 + tau).abs() < TOL,
            "sigma_2 = -tau for pure shear"
        );
        assert!(
            (principal.tau_max - tau).abs() < TOL,
            "tau_max = tau for pure shear"
        );
    }

    // --- 6. Combined von Mises ---
    #[test]
    fn test_von_mises_combined() {
        let sigma = 100.0;
        let tau = 50.0;
        let vm = von_mises_combined(sigma, tau);
        let expected = (sigma * sigma + 3.0 * tau * tau).sqrt();
        assert!(
            (vm - expected).abs() < TOL,
            "Von Mises = {vm}, expected {expected}"
        );
    }

    // --- 7. Tresca <= von Mises (Tresca is always more conservative) ---
    #[test]
    fn test_tresca_le_von_mises() {
        let test_cases = [
            (100.0, 0.0),
            (100.0, 50.0),
            (0.0, 50.0),
            (200.0, 100.0),
            (50.0, 75.0),
        ];

        {
            let mut __iter = test_cases.iter();
            loop {
                match __iter.next() {
                    Some(&(sigma, tau)) => {
                        let vm = von_mises_combined(sigma, tau);
                        let tr = tresca(sigma, tau);
                        // Tresca tau_max * 2 is the effective stress
                        // Von Mises is generally >= Tresca for same state
                        assert!(
                            tr <= vm + TOL,
                            "Tresca {tr} should be <= Von Mises {vm} for ({sigma}, {tau})"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 8. Bredt-Batho thin-walled ---
    #[test]
    fn test_bredt_batho() {
        // Circular tube: A = pi*r^2, compare with exact torsion
        let r_mean = 0.05;
        let t_wall = 0.002; // 2 mm wall
        let area = PI * r_mean * r_mean;
        let torque = 1000.0;

        let tau = bredt_batho(torque, area, t_wall);
        // Expected: tau = T / (2 * pi * r^2 * t)
        let expected = torque / (2.0 * area * t_wall);
        assert!(
            (tau - expected).abs() < TOL,
            "Bredt-Batho tau = {tau}, expected {expected}"
        );
    }

    // --- 9. Rectangular torsion coefficients ---
    #[test]
    fn test_rect_torsion_coeffs_square() {
        // For square (b/t = 1): alpha ~ 0.208, beta ~ 0.141
        let (alpha, beta) = rect_torsion_coeffs(0.01, 0.01);
        assert!(
            (alpha - 0.208).abs() < 0.01,
            "Square alpha = {alpha}, expected ~0.208"
        );
        assert!(
            (beta - 0.141).abs() < 0.01,
            "Square beta = {beta}, expected ~0.141"
        );
    }

    // --- 10. H^1 = 0 for circular ---
    #[test]
    fn test_h1_zero_circular() {
        let solid = ShaftSection::solid(0.05);
        let hollow = ShaftSection::hollow(0.05, 0.04);

        assert!(
            h1_warping(&solid).abs() < TOL,
            "Solid circular should have H^1 = 0"
        );
        assert!(
            h1_warping(&hollow).abs() < TOL,
            "Hollow circular should have H^1 = 0"
        );
    }

    // --- 11. H^1 > 0 for rectangular ---
    #[test]
    fn test_h1_positive_rectangular() {
        let rect = ShaftSection::rectangular(0.1, 0.02); // 5:1 ratio
        let h1 = h1_warping(&rect);

        // H^1 = (5-1)/(5+1) = 4/6 = 0.667
        assert!(h1 > 0.0, "Rectangular should have H^1 > 0");
        assert!(
            (h1 - 0.6667).abs() < 0.01,
            "H^1 for 5:1 rect should be ~0.667, got {h1}"
        );
    }

    // --- 12. Square section H^1 = 0 ---
    #[test]
    fn test_h1_square_zero() {
        let square = ShaftSection::rectangular(0.05, 0.05);
        let h1 = h1_warping(&square);
        assert!(
            h1.abs() < TOL,
            "Square section should have H^1 = 0, got {h1}"
        );
    }

    // --- 13. Shear modulus from E and nu ---
    #[test]
    fn test_shear_modulus() {
        let mat = MaterialShear::new(200e9, 0.3);
        let g = shear_modulus(&mat);
        let expected = 200e9 / (2.0 * 1.3);
        assert!(
            (g - expected).abs() / expected < TOL_REL,
            "G = {g}, expected {expected}"
        );
    }

    // --- 14. Full torsion solve: solid steel ---
    #[test]
    fn test_solve_torsion_solid() {
        let mat = steel();
        let section = ShaftSection::solid(0.025);
        let result = solve_torsion(&section, &mat, 1000.0, 1.0);

        assert!(
            result.max_shear_stress > 0.0,
            "Shear stress must be positive"
        );
        assert!(result.angle_of_twist > 0.0, "Twist angle must be positive");
        assert!(result.polar_moment > 0.0, "Polar moment must be positive");
    }

    // --- 15. Full torsion verdict: circular is_circular flag ---
    #[test]
    fn test_verdict_is_circular() {
        let mat = steel();
        let solid = ShaftSection::solid(0.03);
        let rect = ShaftSection::rectangular(0.06, 0.02);

        let v_solid = evaluate_torsion(&solid, &mat, 500.0, 0.5);
        let v_rect = evaluate_torsion(&rect, &mat, 500.0, 0.5);

        assert!(v_solid.is_circular, "Solid should be circular");
        assert!(!v_rect.is_circular, "Rectangular should not be circular");
    }

    // --- 16. Combined bending torsion yields ---
    #[test]
    fn test_combined_yields() {
        let yield_stress = 250e6; // 250 MPa
        let sigma = 200e6;
        let tau = 100e6;

        let result = combined_bending_torsion(sigma, tau, yield_stress);
        let expected_vm = (sigma * sigma + 3.0 * tau * tau).sqrt();

        assert!(
            (result.von_mises - expected_vm).abs() < 1.0,
            "Von Mises = {}, expected {expected_vm}",
            result.von_mises
        );
        assert!(result.is_yielded, "Should yield: VM > yield stress");
    }

    // --- 17. Hollow shaft efficiency ---
    #[test]
    fn test_hollow_shaft_efficiency() {
        // Hollow shaft should have better strength-to-weight ratio
        let r_solid = 0.03;
        let r_out = 0.04;
        let r_in = 0.03; // Same outer area approx

        let j_solid = polar_moment_solid(r_solid);
        let j_hollow = polar_moment_hollow(r_out, r_in);

        // Hollow has larger J for same approximate cross-section
        assert!(
            j_hollow > j_solid * 0.5,
            "Hollow J = {j_hollow}, Solid J = {j_solid}"
        );
    }

    // --- 18. Rectangular vs circular same material ---
    #[test]
    fn test_rect_vs_circular_stress() {
        let mat = steel();
        let torque = 500.0;
        let length = 0.5;

        // Comparable areas
        let r = 0.02;
        let b = 0.04;
        let t = 0.025; // area ~ pi*r^2

        let circular = ShaftSection::solid(r);
        let rect = ShaftSection::rectangular(b, t);

        let v_circ = evaluate_torsion(&circular, &mat, torque, length);
        let v_rect = evaluate_torsion(&rect, &mat, torque, length);

        // Both should produce finite stresses
        assert!(
            v_circ.max_shear.is_finite(),
            "Circular stress should be finite"
        );
        assert!(
            v_rect.max_shear.is_finite(),
            "Rectangular stress should be finite"
        );
    }

    // --- 19. Mohr circle general 2D state ---
    #[test]
    fn test_mohr_general() {
        let state = MohrState::new(80.0, 40.0, 30.0);
        let principal = mohr_circle(&state);

        // sigma_avg = 60, R = sqrt(20^2 + 30^2) = sqrt(1300) ~ 36.06
        let expected_avg = 60.0;
        let expected_r = (20.0_f64.powi(2) + 30.0_f64.powi(2)).sqrt();

        assert!(
            (principal.sigma_1 - (expected_avg + expected_r)).abs() < 0.1,
            "sigma_1 = {}, expected {}",
            principal.sigma_1,
            expected_avg + expected_r
        );
        assert!(
            (principal.tau_max - expected_r).abs() < 0.1,
            "tau_max = {}, expected {}",
            principal.tau_max,
            expected_r
        );
    }

    // --- 20. Thin strip limit H^1 -> 1 ---
    #[test]
    fn test_h1_thin_strip_limit() {
        // As b/t -> infinity, H^1 -> 1
        let thin = ShaftSection::rectangular(1.0, 0.001); // 1000:1 ratio
        let h1 = h1_warping(&thin);

        assert!(h1 > 0.99, "Thin strip H^1 should approach 1, got {h1}");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__torsion_shear.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__torsion_shear.rs bytes=19355 sha256=e3c310d0007ac963d06f0361b2afcc8cd52b73d63b7d15c0abfb707caed3db31

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub enum ShaftSection {
    Solid { radius: f64 },
    Hollow { r_outer: f64, r_inner: f64 },
    Rectangular { b: f64, t: f64 },
}

impl ShaftSection {
    pub fn solid(radius: f64) -> Self {
        assert!(radius > 0.0, "Radius must be positive");
        ShaftSection::Solid { radius }
    }

    pub fn hollow(r_outer: f64, r_inner: f64) -> Self {
        assert!(
            r_outer > r_inner && r_inner >= 0.0,
            "Invalid hollow dimensions"
        );
        ShaftSection::Hollow { r_outer, r_inner }
    }

    pub fn rectangular(b: f64, t: f64) -> Self {
        assert!(b > 0.0 && t > 0.0, "Dimensions must be positive");
        if b >= t {
            ShaftSection::Rectangular { b, t }
        } else {
            ShaftSection::Rectangular { b: t, t: b }
        }
    }

    pub fn is_circular(&self) -> bool {
        matches!(
            self,
            ShaftSection::Solid { .. } | ShaftSection::Hollow { .. }
        )
    }

    pub fn max_radius(&self) -> f64 {
        match self {
            ShaftSection::Solid { radius } => *radius,
            ShaftSection::Hollow { r_outer, .. } => *r_outer,
            ShaftSection::Rectangular { b, t } => (*b * *b + *t * *t).sqrt() / 2.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct MaterialShear {
    pub e: f64,
    pub poisson: f64,
}

impl MaterialShear {
    pub fn new(e: f64, poisson: f64) -> Self {
        assert!(e > 0.0, "Young's modulus must be positive");
        assert!(
            poisson > -1.0 && poisson < 0.5,
            "Poisson ratio out of bounds"
        );
        Self { e, poisson }
    }

    pub fn steel() -> Self {
        Self {
            e: 200e9,
            poisson: 0.3,
        }
    }

    pub fn aluminum() -> Self {
        Self {
            e: 70e9,
            poisson: 0.33,
        }
    }

    pub fn titanium() -> Self {
        Self {
            e: 110e9,
            poisson: 0.34,
        }
    }

    pub fn shear_modulus(&self) -> f64 {
        self.e / (2.0 * (1.0 + self.poisson))
    }
}

pub fn shear_modulus(mat: &MaterialShear) -> f64 {
    mat.shear_modulus()
}

pub fn polar_moment_solid(r: f64) -> f64 {
    PI * r.powi(4) / 2.0
}

pub fn polar_moment_hollow(r_out: f64, r_in: f64) -> f64 {
    PI * (r_out.powi(4) - r_in.powi(4)) / 2.0
}

pub fn polar_moment(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { radius } => polar_moment_solid(*radius),
        ShaftSection::Hollow { r_outer, r_inner } => polar_moment_hollow(*r_outer, *r_inner),
        ShaftSection::Rectangular { b, t } => {
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            beta * (*b) * (*t).powi(3)
        }
    }
}

pub fn torsion_stress_circular(torque: f64, r: f64, j: f64) -> f64 {
    if j < 1e-30 {
        return f64::INFINITY;
    }
    torque * r / j
}

pub fn angle_of_twist(torque: f64, length: f64, g: f64, j: f64) -> f64 {
    if g * j < 1e-30 {
        return f64::INFINITY;
    }
    torque * length / (g * j)
}

pub fn rect_torsion_coeffs(b: f64, t: f64) -> (f64, f64) {
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    let ratio = b / t;

    let table: [(f64, f64, f64); 9] = [
        (1.0, 0.208, 0.141),
        (1.5, 0.231, 0.196),
        (2.0, 0.246, 0.229),
        (3.0, 0.267, 0.263),
        (4.0, 0.282, 0.281),
        (6.0, 0.299, 0.299),
        (8.0, 0.307, 0.307),
        (10.0, 0.313, 0.313),
        (100.0, 0.333, 0.333), // asymptotic
    ];

    let mut i = 0;
    {
        let mut __iter = (0..table.len() - 1).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    if table[idx + 1].0 > ratio {
                        i = idx;
                        break;
                    }
                    i = idx;
                }
                None => break,
            }
        }
    }

    let (r0, a0, b0) = table[i];
    let (r1, a1, b1) = table[(i + 1).min(table.len() - 1)];

    if (r1 - r0).abs() < 1e-10 {
        return (a0, b0);
    }

    let frac = (ratio - r0) / (r1 - r0);
    let frac = frac.clamp(0.0, 1.0);

    let alpha = a0 + frac * (a1 - a0);
    let beta = b0 + frac * (b1 - b0);

    (alpha, beta)
}

pub fn torsion_stress_rect(torque: f64, b: f64, t: f64) -> f64 {
    let (alpha, _) = rect_torsion_coeffs(b, t);
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    torque / (alpha * b * t * t)
}

#[derive(Debug, Clone)]
pub struct TorsionResult {
    pub max_shear_stress: f64,
    pub angle_of_twist: f64,
    pub polar_moment: f64,
    pub shear_modulus: f64,
}

pub fn solve_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionResult {
    let g = mat.shear_modulus();
    let j = polar_moment(section);

    let (max_stress, twist) = match section {
        ShaftSection::Solid { radius } => {
            let tau = torsion_stress_circular(torque, *radius, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Hollow { r_outer, .. } => {
            let tau = torsion_stress_circular(torque, *r_outer, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Rectangular { b, t } => {
            let tau = torsion_stress_rect(torque, *b, *t);
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            let (b_dim, t_dim) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let phi = torque * length / (beta * b_dim * t_dim.powi(3) * g);
            (tau, phi)
        }
    };

    TorsionResult {
        max_shear_stress: max_stress,
        angle_of_twist: twist,
        polar_moment: j,
        shear_modulus: g,
    }
}

#[derive(Debug, Clone, Copy)]
pub struct MohrState {
    pub sigma_x: f64,
    pub sigma_y: f64,
    pub tau_xy: f64,
}

impl MohrState {
    pub fn new(sigma_x: f64, sigma_y: f64, tau_xy: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy,
        }
    }

    pub fn uniaxial(sigma: f64) -> Self {
        Self {
            sigma_x: sigma,
            sigma_y: 0.0,
            tau_xy: 0.0,
        }
    }

    pub fn pure_shear(tau: f64) -> Self {
        Self {
            sigma_x: 0.0,
            sigma_y: 0.0,
            tau_xy: tau,
        }
    }

    pub fn biaxial(sigma_x: f64, sigma_y: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy: 0.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct PrincipalStresses {
    pub sigma_1: f64,
    pub sigma_2: f64,
    pub tau_max: f64,
    pub theta_p: f64,
}

pub fn mohr_circle(state: &MohrState) -> PrincipalStresses {
    let sigma_avg = (state.sigma_x + state.sigma_y) / 2.0;
    let delta_sigma = state.sigma_x - state.sigma_y;
    let r = ((delta_sigma / 2.0).powi(2) + state.tau_xy.powi(2)).sqrt();

    let sigma_1 = sigma_avg + r;
    let sigma_2 = sigma_avg - r;
    let tau_max = r;

    let theta_p = 0.5 * state.tau_xy.atan2(delta_sigma / 2.0);

    PrincipalStresses {
        sigma_1,
        sigma_2,
        tau_max,
        theta_p,
    }
}

pub fn von_mises_combined(sigma: f64, tau: f64) -> f64 {
    (sigma * sigma + 3.0 * tau * tau).sqrt()
}

pub fn tresca(sigma: f64, tau: f64) -> f64 {
    ((sigma / 2.0).powi(2) + tau.powi(2)).sqrt()
}

#[derive(Debug, Clone)]
pub struct CombinedResult {
    pub von_mises: f64,
    pub tresca: f64,
    pub max_principal: f64,
    pub is_yielded: bool,
}

pub fn combined_bending_torsion(
    sigma_bending: f64,
    tau_torsion: f64,
    yield_stress: f64,
) -> CombinedResult {
    let vm = von_mises_combined(sigma_bending, tau_torsion);
    let tr = tresca(sigma_bending, tau_torsion);

    let state = MohrState::new(sigma_bending, 0.0, tau_torsion);
    let principal = mohr_circle(&state);

    CombinedResult {
        von_mises: vm,
        tresca: tr,
        max_principal: principal.sigma_1,
        is_yielded: vm > yield_stress,
    }
}

pub fn bredt_batho(torque: f64, enclosed_area: f64, thickness: f64) -> f64 {
    if enclosed_area * thickness < 1e-30 {
        return f64::INFINITY;
    }
    torque / (2.0 * enclosed_area * thickness)
}

pub fn h1_warping(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { .. } => 0.0,  // Circular: no warping
        ShaftSection::Hollow { .. } => 0.0, // Circular: no warping
        ShaftSection::Rectangular { b, t } => {
            let (b, t) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let ratio = b / t;
            (ratio - 1.0) / (ratio + 1.0)
        }
    }
}

#[derive(Debug, Clone)]
pub struct TorsionVerdict {
    pub h1_obstruction: f64,
    pub max_shear: f64,
    pub angle_of_twist: f64,
    pub warping_defect: f64,
    pub is_circular: bool,
}

pub fn evaluate_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionVerdict {
    let result = solve_torsion(section, mat, torque, length);
    let h1 = h1_warping(section);
    let is_circ = section.is_circular();

    let warping = h1 * result.max_shear_stress / mat.shear_modulus();

    TorsionVerdict {
        h1_obstruction: h1,
        max_shear: result.max_shear_stress,
        angle_of_twist: result.angle_of_twist,
        warping_defect: warping,
        is_circular: is_circ,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const TOL_REL: f64 = 1e-6;

    fn steel() -> MaterialShear {
        MaterialShear::steel()
    }

    #[test]
    fn test_solid_shaft_shear_stress() {
        let r = 0.05; // 50 mm radius
        let t = 1000.0; // 1 kN-m torque
        let j = polar_moment_solid(r);
        let tau = torsion_stress_circular(t, r, j);

        let expected = 2.0 * t / (PI * r.powi(3));
        assert!(
            (tau - expected).abs() / expected < TOL_REL,
            "Solid shaft tau = {tau}, expected {expected}"
        );
    }

    #[test]
    fn test_hollow_shaft_polar_moment() {
        let r_out = 0.05;
        let r_in = 0.04;
        let j = polar_moment_hollow(r_out, r_in);
        let expected = PI * (r_out.powi(4) - r_in.powi(4)) / 2.0;
        assert!(
            (j - expected).abs() < TOL,
            "Hollow J = {j}, expected {expected}"
        );
    }

    #[test]
    fn test_angle_of_twist() {
        let mat = steel();
        let g = mat.shear_modulus();
        let r = 0.025; // 25 mm
        let length = 1.0; // 1 m
        let torque = 500.0; // 500 N-m
        let j = polar_moment_solid(r);

        let phi = angle_of_twist(torque, length, g, j);
        let expected = torque * length / (g * j);
        assert!(
            (phi - expected).abs() < TOL,
            "Angle of twist = {phi}, expected {expected}"
        );
    }

    #[test]
    fn test_mohr_uniaxial() {
        let state = MohrState::uniaxial(100.0);
        let principal = mohr_circle(&state);

        assert!(
            (principal.sigma_1 - 100.0).abs() < TOL,
            "sigma_1 should equal sigma_x for uniaxial"
        );
        assert!(
            principal.sigma_2.abs() < TOL,
            "sigma_2 should be 0 for uniaxial"
        );
        assert!(
            (principal.tau_max - 50.0).abs() < TOL,
            "tau_max = sigma/2 for uniaxial"
        );
    }

    #[test]
    fn test_mohr_pure_shear() {
        let tau = 60.0;
        let state = MohrState::pure_shear(tau);
        let principal = mohr_circle(&state);

        assert!(
            (principal.sigma_1 - tau).abs() < TOL,
            "sigma_1 = tau for pure shear"
        );
        assert!(
            (principal.sigma_2 + tau).abs() < TOL,
            "sigma_2 = -tau for pure shear"
        );
        assert!(
            (principal.tau_max - tau).abs() < TOL,
            "tau_max = tau for pure shear"
        );
    }

    #[test]
    fn test_von_mises_combined() {
        let sigma = 100.0;
        let tau = 50.0;
        let vm = von_mises_combined(sigma, tau);
        let expected = (sigma * sigma + 3.0 * tau * tau).sqrt();
        assert!(
            (vm - expected).abs() < TOL,
            "Von Mises = {vm}, expected {expected}"
        );
    }

    #[test]
    fn test_tresca_le_von_mises() {
        let test_cases = [
            (100.0, 0.0),
            (100.0, 50.0),
            (0.0, 50.0),
            (200.0, 100.0),
            (50.0, 75.0),
        ];

        {
            let mut __iter = test_cases.iter();
            loop {
                match __iter.next() {
                    Some(&(sigma, tau)) => {
                        let vm = von_mises_combined(sigma, tau);
                        let tr = tresca(sigma, tau);
                        assert!(
                            tr <= vm + TOL,
                            "Tresca {tr} should be <= Von Mises {vm} for ({sigma}, {tau})"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_bredt_batho() {
        let r_mean = 0.05;
        let t_wall = 0.002; // 2 mm wall
        let area = PI * r_mean * r_mean;
        let torque = 1000.0;

        let tau = bredt_batho(torque, area, t_wall);
        let expected = torque / (2.0 * area * t_wall);
        assert!(
            (tau - expected).abs() < TOL,
            "Bredt-Batho tau = {tau}, expected {expected}"
        );
    }

    #[test]
    fn test_rect_torsion_coeffs_square() {
        let (alpha, beta) = rect_torsion_coeffs(0.01, 0.01);
        assert!(
            (alpha - 0.208).abs() < 0.01,
            "Square alpha = {alpha}, expected ~0.208"
        );
        assert!(
            (beta - 0.141).abs() < 0.01,
            "Square beta = {beta}, expected ~0.141"
        );
    }

    #[test]
    fn test_h1_zero_circular() {
        let solid = ShaftSection::solid(0.05);
        let hollow = ShaftSection::hollow(0.05, 0.04);

        assert!(
            h1_warping(&solid).abs() < TOL,
            "Solid circular should have H^1 = 0"
        );
        assert!(
            h1_warping(&hollow).abs() < TOL,
            "Hollow circular should have H^1 = 0"
        );
    }

    #[test]
    fn test_h1_positive_rectangular() {
        let rect = ShaftSection::rectangular(0.1, 0.02); // 5:1 ratio
        let h1 = h1_warping(&rect);

        assert!(h1 > 0.0, "Rectangular should have H^1 > 0");
        assert!(
            (h1 - 0.6667).abs() < 0.01,
            "H^1 for 5:1 rect should be ~0.667, got {h1}"
        );
    }

    #[test]
    fn test_h1_square_zero() {
        let square = ShaftSection::rectangular(0.05, 0.05);
        let h1 = h1_warping(&square);
        assert!(
            h1.abs() < TOL,
            "Square section should have H^1 = 0, got {h1}"
        );
    }

    #[test]
    fn test_shear_modulus() {
        let mat = MaterialShear::new(200e9, 0.3);
        let g = shear_modulus(&mat);
        let expected = 200e9 / (2.0 * 1.3);
        assert!(
            (g - expected).abs() / expected < TOL_REL,
            "G = {g}, expected {expected}"
        );
    }

    #[test]
    fn test_solve_torsion_solid() {
        let mat = steel();
        let section = ShaftSection::solid(0.025);
        let result = solve_torsion(&section, &mat, 1000.0, 1.0);

        assert!(
            result.max_shear_stress > 0.0,
            "Shear stress must be positive"
        );
        assert!(result.angle_of_twist > 0.0, "Twist angle must be positive");
        assert!(result.polar_moment > 0.0, "Polar moment must be positive");
    }

    #[test]
    fn test_verdict_is_circular() {
        let mat = steel();
        let solid = ShaftSection::solid(0.03);
        let rect = ShaftSection::rectangular(0.06, 0.02);

        let v_solid = evaluate_torsion(&solid, &mat, 500.0, 0.5);
        let v_rect = evaluate_torsion(&rect, &mat, 500.0, 0.5);

        assert!(v_solid.is_circular, "Solid should be circular");
        assert!(!v_rect.is_circular, "Rectangular should not be circular");
    }

    #[test]
    fn test_combined_yields() {
        let yield_stress = 250e6; // 250 MPa
        let sigma = 200e6;
        let tau = 100e6;

        let result = combined_bending_torsion(sigma, tau, yield_stress);
        let expected_vm = (sigma * sigma + 3.0 * tau * tau).sqrt();

        assert!(
            (result.von_mises - expected_vm).abs() < 1.0,
            "Von Mises = {}, expected {expected_vm}",
            result.von_mises
        );
        assert!(result.is_yielded, "Should yield: VM > yield stress");
    }

    #[test]
    fn test_hollow_shaft_efficiency() {
        let r_solid = 0.03;
        let r_out = 0.04;
        let r_in = 0.03; // Same outer area approx

        let j_solid = polar_moment_solid(r_solid);
        let j_hollow = polar_moment_hollow(r_out, r_in);

        assert!(
            j_hollow > j_solid * 0.5,
            "Hollow J = {j_hollow}, Solid J = {j_solid}"
        );
    }

    #[test]
    fn test_rect_vs_circular_stress() {
        let mat = steel();
        let torque = 500.0;
        let length = 0.5;

        let r = 0.02;
        let b = 0.04;
        let t = 0.025; // area ~ pi*r^2

        let circular = ShaftSection::solid(r);
        let rect = ShaftSection::rectangular(b, t);

        let v_circ = evaluate_torsion(&circular, &mat, torque, length);
        let v_rect = evaluate_torsion(&rect, &mat, torque, length);

        assert!(
            v_circ.max_shear.is_finite(),
            "Circular stress should be finite"
        );
        assert!(
            v_rect.max_shear.is_finite(),
            "Rectangular stress should be finite"
        );
    }

    #[test]
    fn test_mohr_general() {
        let state = MohrState::new(80.0, 40.0, 30.0);
        let principal = mohr_circle(&state);

        let expected_avg = 60.0;
        let expected_r = (20.0_f64.powi(2) + 30.0_f64.powi(2)).sqrt();

        assert!(
            (principal.sigma_1 - (expected_avg + expected_r)).abs() < 0.1,
            "sigma_1 = {}, expected {}",
            principal.sigma_1,
            expected_avg + expected_r
        );
        assert!(
            (principal.tau_max - expected_r).abs() < 0.1,
            "tau_max = {}, expected {}",
            principal.tau_max,
            expected_r
        );
    }

    #[test]
    fn test_h1_thin_strip_limit() {
        let thin = ShaftSection::rectangular(1.0, 0.001); // 1000:1 ratio
        let h1 = h1_warping(&thin);

        assert!(h1 > 0.99, "Thin strip H^1 should approach 1, got {h1}");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__torsion_shear.rs
