// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__beam_theory.rs bytes=35181 sha256=34ef3e0cc6cecac7b6b37c9bf7993ef6868d3d5c85f5e0ce8a32ef7a66e7b1f5
//! # L055_4 -- Beam Theory: Euler-Bernoulli and Timoshenko Beam Analysis
//!
//! ```yaml
//! title: Beam/Buckling/Torsion
//! lambda: L055_4
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Structural Mechanics -- Beam Theory
//! substrate: Rust
//! ```
//!
//! ## Overview
//!
//! Beam theory as a sheaf ODE over the spatial domain. The beam equation is a
//! 4th-order boundary value problem mapping load distributions to deflection fields.
//!
//! ## Euler-Bernoulli Beam Equation
//!
//! The governing equation for a slender beam under transverse loading:
//!
//!   EI * d^4w/dx^4 = q(x)
//!
//! where:
//! - w(x) = transverse deflection at position x
//! - q(x) = distributed load (force per unit length)
//! - E = Young's modulus (material stiffness)
//! - I = second moment of area (cross-section geometry)
//! - EI = flexural rigidity
//!
//! ### Derived Quantities
//!
//! From the deflection w(x), we derive:
//! - Slope: theta = dw/dx
//! - Bending moment: M = -EI * d^2w/dx^2
//! - Shear force: V = -EI * d^3w/dx^3
//!
//! ## Boundary Conditions
//!
//! Standard support types determine boundary conditions:
//!
//! | Support       | Conditions                |
//! |---------------|---------------------------|
//! | Simply supported | w = 0, M = 0           |
//! | Fixed (clamped)  | w = 0, theta = 0       |
//! | Free             | M = 0, V = 0           |
//! | Cantilever       | Fixed at one end, Free at other |
//!
//! ## Standard Closed-Form Solutions
//!
//! ### Simply Supported, Uniform Load q
//! - w_max = 5*q*L^4 / (384*EI) at center
//! - M_max = q*L^2 / 8 at center
//! - theta_max = q*L^3 / (24*EI) at supports
//!
//! ### Cantilever, Point Load P at Tip
//! - w_max = P*L^3 / (3*EI) at tip
//! - M_max = P*L at fixed end
//! - theta_max = P*L^2 / (2*EI) at tip
//!
//! ### Cantilever, Uniform Load q
//! - w_max = q*L^4 / (8*EI) at tip
//! - M_max = q*L^2 / 2 at fixed end
//!
//! ### Simply Supported, Point Load P at Center
//! - w_max = P*L^3 / (48*EI) at center
//! - M_max = P*L / 4 at center
//!
//! ## Timoshenko Beam Theory
//!
//! For short/deep beams (L/h < 10), shear deformation becomes significant:
//!
//!   w_total = w_bending + w_shear
//!
//! Additional parameter:
//! - kappa*G*A = shear rigidity
//! - kappa = shear correction factor (depends on cross-section)
//!
//! The Timoshenko correction ratio measures deviation from Euler-Bernoulli:
//!
//!   correction = (EI / (kappa*G*A)) * (some_factor / L^2)
//!
//! ## Cross-Section Properties
//!
//! | Shape          | I                    | A         | kappa (approx) |
//! |----------------|----------------------|-----------|----------------|
//! | Rectangle b*h  | b*h^3/12             | b*h       | 5/6            |
//! | Circle r       | pi*r^4/4             | pi*r^2    | 9/10           |
//! | Hollow circle  | pi*(R^4 - r^4)/4     | pi*(R^2-r^2) | varies      |
//! | I-beam         | sum via parallel axis | web+flanges | varies      |
//!
//! ## H1 Obstruction
//!
//! The H1 obstruction measures when Euler-Bernoulli breaks down:
//!
//! - H1 = 0: Euler-Bernoulli valid (slender beam, L/h > 10)
//! - H1 > 0: Shear deformation significant (short/deep beams)
//!
//! The obstruction is approximately:
//!
//!   H1 ~ (h/L)^2 * EI / (kappa*G*A)
//!
//! This quantifies the Timoshenko correction magnitude.
//!
//! ## Tower Bridges
//!
//! - down -> L055 elasticity.rs (stress-strain, material properties)
//! - down -> L013 (Linear Algebra: structural matrices)
//! - peer -> buckling_stability.rs (compression in beams)
//! - peer -> torsion_shear.rs (combined loading)
//! - up -> FEM methods (future)

use std::f64::consts::PI;

// ============================================================================
// Cross-Section Properties
// ============================================================================

/// Beam cross-section with material and geometric properties.
///
/// Stores the flexural rigidity EI and optional shear rigidity kappa*G*A
/// for Timoshenko beam analysis.
#[derive(Debug, Clone)]
pub struct BeamSection {
    /// Young's modulus E (Pa).
    pub e: f64,
    /// Second moment of area I (m^4).
    pub i_moment: f64,
    /// Cross-sectional area A (m^2).
    pub area: f64,
    /// Shear rigidity kappa*G*A (N). None for pure Euler-Bernoulli.
    pub kappa_ga: Option<f64>,
    /// Distance from neutral axis to extreme fiber (for stress calculation).
    pub y_max: f64,
}

impl BeamSection {
    /// Flexural rigidity EI.
    pub fn flexural_rigidity(&self) -> f64 {
        self.e * self.i_moment
    }

    /// Check if shear deformation parameters are available.
    pub fn has_shear_data(&self) -> bool {
        self.kappa_ga.is_some()
    }
}

/// Create a rectangular cross-section.
///
/// For a rectangle of width b and height h:
/// - I = b*h^3 / 12
/// - A = b*h
/// - y_max = h/2
/// - kappa = 5/6 (shear correction for rectangle)
pub fn rect_section(b: f64, h: f64, e: f64) -> BeamSection {
    let i = b * h * h * h / 12.0;
    let a = b * h;
    // Shear modulus G = E / (2*(1+nu)), assume nu = 0.3
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 5.0 / 6.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: h / 2.0,
    }
}

/// Create a circular cross-section.
///
/// For a circle of radius r:
/// - I = pi*r^4 / 4
/// - A = pi*r^2
/// - y_max = r
/// - kappa = 9/10 (shear correction for circle)
pub fn circle_section(r: f64, e: f64) -> BeamSection {
    let i = PI * r * r * r * r / 4.0;
    let a = PI * r * r;
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 9.0 / 10.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r,
    }
}

/// Create a hollow circular (tube) cross-section.
///
/// For a tube with outer radius r_outer and inner radius r_inner:
/// - I = pi*(R^4 - r^4) / 4
/// - A = pi*(R^2 - r^2)
/// - y_max = r_outer
/// - kappa ~ 0.5 (approximate for thin-walled tubes)
pub fn hollow_circle_section(r_outer: f64, r_inner: f64, e: f64) -> BeamSection {
    assert!(r_outer > r_inner && r_inner >= 0.0);
    let ro4 = r_outer * r_outer * r_outer * r_outer;
    let ri4 = r_inner * r_inner * r_inner * r_inner;
    let i = PI * (ro4 - ri4) / 4.0;
    let a = PI * (r_outer * r_outer - r_inner * r_inner);
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    // Approximate kappa for hollow sections
    let kappa = 0.5;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r_outer,
    }
}

/// Create an I-beam cross-section.
///
/// An I-beam with:
/// - flange_w: flange width
/// - flange_t: flange thickness
/// - web_h: web height (between flanges)
/// - web_t: web thickness
///
/// Uses parallel axis theorem for moment of inertia.
pub fn i_beam_section(flange_w: f64, flange_t: f64, web_h: f64, web_t: f64, e: f64) -> BeamSection {
    // Total height
    let h_total = web_h + 2.0 * flange_t;

    // Area of each component
    let a_flange = flange_w * flange_t;
    let a_web = web_t * web_h;
    let a_total = 2.0 * a_flange + a_web;

    // I of flanges about their own centroid + parallel axis
    let d_flange = (web_h + flange_t) / 2.0; // distance from neutral axis to flange centroid
    let i_flange_self = flange_w * flange_t * flange_t * flange_t / 12.0;
    let i_flange = i_flange_self + a_flange * d_flange * d_flange;

    // I of web about its own centroid (at neutral axis)
    let i_web = web_t * web_h * web_h * web_h / 12.0;

    // Total I = 2*I_flange + I_web
    let i_total = 2.0 * i_flange + i_web;

    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    // Shear correction for I-beam (approximate, based on web area)
    let kappa = a_web / a_total;

    BeamSection {
        e,
        i_moment: i_total,
        area: a_total,
        kappa_ga: Some(kappa * g * a_web), // shear mainly in web
        y_max: h_total / 2.0,
    }
}

// ============================================================================
// Load Types
// ============================================================================

/// Types of beam loading.
#[derive(Debug, Clone)]
pub enum BeamLoad {
    /// Uniformly distributed load (N/m).
    Uniform(f64),
    /// Point load at center of span (N).
    PointCenter(f64),
    /// Point load at distance a from left support (N).
    PointAt { p: f64, a: f64 },
    /// Applied moment at a location (N*m).
    Moment(f64),
}

// ============================================================================
// Support Types
// ============================================================================

/// Standard beam support configurations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupportType {
    /// Simply supported at both ends (pin-roller).
    SimplySupported,
    /// Cantilever: fixed at left, free at right.
    Cantilever,
    /// Fixed at both ends.
    FixedFixed,
    /// Propped cantilever: fixed at left, simply supported at right.
    Propped,
}

// ============================================================================
// Beam Problem Definition
// ============================================================================

/// Complete beam problem specification.
#[derive(Debug, Clone)]
pub struct BeamProblem {
    /// Cross-section and material properties.
    pub section: BeamSection,
    /// Span length (m).
    pub length: f64,
    /// Applied loading.
    pub load: BeamLoad,
    /// Support configuration.
    pub support: SupportType,
}

// ============================================================================
// Results
// ============================================================================

/// Results from beam analysis (internal forces and deformations).
#[derive(Debug, Clone)]
pub struct BeamResult {
    /// Maximum deflection magnitude (m).
    pub max_deflection: f64,
    /// Maximum bending moment magnitude (N*m).
    pub max_moment: f64,
    /// Maximum shear force magnitude (N).
    pub max_shear: f64,
    /// Maximum slope magnitude (rad).
    pub max_slope: f64,
    /// Reactions at supports (R_left, R_right) in N.
    pub reactions: (f64, f64),
}

/// Final verdict including H1 obstruction and design checks.
#[derive(Debug, Clone)]
pub struct BeamVerdict {
    /// H1 obstruction: Timoshenko/Euler-Bernoulli deviation.
    pub h1_obstruction: f64,
    /// Maximum deflection (m).
    pub max_deflection: f64,
    /// Maximum bending stress (Pa).
    pub max_stress: f64,
    /// Deflection-to-span ratio (dimensionless).
    pub deflection_span_ratio: f64,
    /// True if Euler-Bernoulli assumptions are valid.
    pub is_euler_bernoulli_valid: bool,
    /// Timoshenko correction factor (shear deflection / bending deflection).
    pub timoshenko_correction: f64,
}

// ============================================================================
// Standard Cases: Simply Supported Beams
// ============================================================================

/// Simply supported beam with uniform load q.
///
/// Standard solution:
/// - w_max = 5*q*L^4 / (384*EI) at x = L/2
/// - M_max = q*L^2 / 8 at x = L/2
/// - V_max = q*L / 2 at supports
/// - theta_max = q*L^3 / (24*EI) at supports
/// - Reactions: R_left = R_right = q*L/2
pub fn simply_supported_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = 5.0 * q * l4 / (384.0 * ei);
    let m_max = q * l2 / 8.0;
    let v_max = q * l / 2.0;
    let theta_max = q * l3 / (24.0 * ei);
    let r = q * l / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

/// Simply supported beam with point load P at center.
///
/// Standard solution:
/// - w_max = P*L^3 / (48*EI) at x = L/2
/// - M_max = P*L / 4 at x = L/2
/// - V_max = P / 2 (constant in each half)
/// - theta_max = P*L^2 / (16*EI) at supports
/// - Reactions: R_left = R_right = P/2
pub fn simply_supported_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (48.0 * ei);
    let m_max = p * l / 4.0;
    let v_max = p / 2.0;
    let theta_max = p * l2 / (16.0 * ei);
    let r = p / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

// ============================================================================
// Standard Cases: Cantilever Beams
// ============================================================================

/// Cantilever beam with point load P at free end.
///
/// Standard solution:
/// - w_max = P*L^3 / (3*EI) at x = L (free end)
/// - M_max = P*L at x = 0 (fixed end)
/// - V_max = P (constant along span)
/// - theta_max = P*L^2 / (2*EI) at free end
/// - Reaction at fixed end: R = P
pub fn cantilever_point(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (3.0 * ei);
    let m_max = p * l;
    let v_max = p;
    let theta_max = p * l2 / (2.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p, 0.0), // reaction only at fixed end
    }
}

/// Cantilever beam with uniform load q.
///
/// Standard solution:
/// - w_max = q*L^4 / (8*EI) at x = L (free end)
/// - M_max = q*L^2 / 2 at x = 0 (fixed end)
/// - V_max = q*L at fixed end
/// - theta_max = q*L^3 / (6*EI) at free end
/// - Reaction: R = q*L
pub fn cantilever_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (8.0 * ei);
    let m_max = q * l2 / 2.0;
    let v_max = q * l;
    let theta_max = q * l3 / (6.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l, 0.0),
    }
}

// ============================================================================
// Stress Analysis
// ============================================================================

/// Maximum bending stress from beam theory.
///
/// The bending stress at distance y from the neutral axis is:
///   sigma = M * y / I
///
/// Maximum stress occurs at y = y_max (extreme fiber):
///   sigma_max = M * y_max / I
pub fn max_bending_stress(m: f64, section: &BeamSection, y_max: f64) -> f64 {
    m * y_max / section.i_moment
}

/// Section modulus S = I / y_max.
///
/// Allowable moment M = sigma_allow * S.
pub fn section_modulus(section: &BeamSection) -> f64 {
    section.i_moment / section.y_max
}

// ============================================================================
// Deflection Along Span
// ============================================================================

/// Deflection at position x for a simply supported beam with uniform load.
///
/// w(x) = (q*x / (24*EI)) * (L^3 - 2*L*x^2 + x^3)
pub fn deflection_simply_supported_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    (q * x / (24.0 * ei)) * (l3 - 2.0 * l * x2 + x3)
}

/// Deflection at position x for a cantilever with point load at tip.
///
/// w(x) = (P / (6*EI)) * (3*L*x^2 - x^3)
pub fn deflection_cantilever_point(section: &BeamSection, l: f64, p: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let x2 = x * x;
    let x3 = x2 * x;
    (p / (6.0 * ei)) * (3.0 * l * x2 - x3)
}

/// Deflection at position x for a cantilever with uniform load.
///
/// w(x) = (q / (24*EI)) * (6*L^2*x^2 - 4*L*x^3 + x^4)
pub fn deflection_cantilever_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    let x4 = x3 * x;
    (q / (24.0 * ei)) * (6.0 * l2 * x2 - 4.0 * l * x3 + x4)
}

/// General deflection dispatcher for BeamProblem.
pub fn deflection_at(beam: &BeamProblem, x: f64) -> f64 {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            deflection_simply_supported_uniform(&beam.section, beam.length, *q, x)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            // For cantilever, "PointCenter" is interpreted as point at tip
            deflection_cantilever_point(&beam.section, beam.length, *p, x)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            deflection_cantilever_uniform(&beam.section, beam.length, *q, x)
        }
        _ => {
            // Fallback: interpolate based on max deflection
            let result = evaluate_beam_result(beam);
            let center = beam.length / 2.0;
            let dist_from_max = (x - center).abs();
            let normalized = 1.0 - (dist_from_max / center).powi(2);
            result.max_deflection * normalized.max(0.0)
        }
    }
}

// ============================================================================
// Timoshenko Beam Corrections
// ============================================================================

/// Timoshenko correction factor: ratio of shear deflection to bending deflection.
///
/// For a simply supported beam with uniform load:
///   w_shear / w_bending = (12 * EI) / (kappa * G * A * L^2)
///
/// This correction becomes significant when L/h < 10.
pub fn timoshenko_correction(section: &BeamSection, l: f64) -> f64 {
    match section.kappa_ga {
        Some(kga) if kga > 0.0 => {
            let ei = section.flexural_rigidity();
            12.0 * ei / (kga * l * l)
        }
        _ => 0.0, // No shear data: assume pure Euler-Bernoulli
    }
}

/// H1 obstruction for beam theory.
///
/// H1 measures the breakdown of Euler-Bernoulli assumptions:
/// - H1 = 0: Euler-Bernoulli valid (slender beam)
/// - H1 > 0: Timoshenko corrections needed
///
/// The obstruction is based on the Timoshenko correction ratio.
pub fn h1_beam(section: &BeamSection, l: f64) -> f64 {
    timoshenko_correction(section, l)
}

/// Check if Euler-Bernoulli assumptions are valid.
///
/// Rule of thumb: L/h > 10 for E-B to be accurate within ~5%.
pub fn is_euler_bernoulli_valid(section: &BeamSection, l: f64) -> bool {
    // Estimate h from y_max (h ~ 2*y_max for symmetric sections)
    let h_approx = 2.0 * section.y_max;
    let slenderness = l / h_approx;
    slenderness > 10.0
}

// ============================================================================
// Full Evaluation
// ============================================================================

/// Compute beam results for a given problem.
fn evaluate_beam_result(beam: &BeamProblem) -> BeamResult {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            simply_supported_uniform(&beam.section, beam.length, *q)
        }
        (BeamLoad::PointCenter(p), SupportType::SimplySupported) => {
            simply_supported_point_center(&beam.section, beam.length, *p)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            cantilever_point(&beam.section, beam.length, *p)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            cantilever_uniform(&beam.section, beam.length, *q)
        }
        _ => {
            // Default: estimate based on uniform load approximation
            // This is a placeholder for unsupported combinations
            BeamResult {
                max_deflection: 0.0,
                max_moment: 0.0,
                max_shear: 0.0,
                max_slope: 0.0,
                reactions: (0.0, 0.0),
            }
        }
    }
}

/// Full beam evaluation producing a verdict.
///
/// Computes:
/// - Internal forces and deformations
/// - Maximum stress
/// - H1 obstruction (Timoshenko correction)
/// - Design ratios (deflection/span)
pub fn evaluate_beam(problem: &BeamProblem) -> BeamVerdict {
    let result = evaluate_beam_result(problem);
    let l = problem.length;

    // Maximum stress
    let sigma_max = max_bending_stress(result.max_moment, &problem.section, problem.section.y_max);

    // Timoshenko correction
    let tim_corr = timoshenko_correction(&problem.section, l);

    // H1 obstruction
    let h1 = h1_beam(&problem.section, l);

    // Deflection-span ratio
    let delta_l = result.max_deflection / l;

    // E-B validity
    let eb_valid = is_euler_bernoulli_valid(&problem.section, l);

    BeamVerdict {
        h1_obstruction: h1,
        max_deflection: result.max_deflection,
        max_stress: sigma_max,
        deflection_span_ratio: delta_l,
        is_euler_bernoulli_valid: eb_valid,
        timoshenko_correction: tim_corr,
    }
}

// ============================================================================
// Fixed-Fixed Beam Solutions
// ============================================================================

/// Fixed-fixed beam with uniform load.
///
/// Standard solution:
/// - w_max = q*L^4 / (384*EI) at center
/// - M_max = q*L^2 / 12 at supports (negative), q*L^2 / 24 at center (positive)
/// - V_max = q*L / 2 at supports
pub fn fixed_fixed_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (384.0 * ei);
    let m_max_support = q * l2 / 12.0; // magnitude at supports
    let m_max_center = q * l2 / 24.0; // magnitude at center
    let m_max = m_max_support.max(m_max_center);
    let v_max = q * l / 2.0;
    let theta_max = 0.0; // zero slope at fixed ends

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l / 2.0, q * l / 2.0),
    }
}

/// Fixed-fixed beam with point load at center.
///
/// Standard solution:
/// - w_max = P*L^3 / (192*EI) at center
/// - M_max = P*L / 8 at supports and center
/// - V_max = P / 2
pub fn fixed_fixed_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;

    let w_max = p * l3 / (192.0 * ei);
    let m_max = p * l / 8.0;
    let v_max = p / 2.0;
    let theta_max = 0.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p / 2.0, p / 2.0),
    }
}

// ============================================================================
// Material Properties (Common Structural Materials)
// ============================================================================

/// Structural steel Young's modulus (Pa).
pub const E_STEEL: f64 = 200e9;

/// Aluminum Young's modulus (Pa).
pub const E_ALUMINUM: f64 = 70e9;

/// Timber (softwood) Young's modulus (Pa).
pub const E_TIMBER: f64 = 12e9;

/// Concrete Young's modulus (Pa).
pub const E_CONCRETE: f64 = 30e9;

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const REL_TOL: f64 = 0.01; // 1% relative tolerance for physics comparisons

    fn steel_rect() -> BeamSection {
        rect_section(0.1, 0.2, E_STEEL) // 100mm x 200mm steel
    }

    // --- 1. Rectangular section properties ---
    #[test]
    fn test_rect_section_moment() {
        let b = 0.1;
        let h = 0.2;
        let section = rect_section(b, h, E_STEEL);
        let expected_i = b * h * h * h / 12.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    // --- 2. Circular section properties ---
    #[test]
    fn test_circle_section_moment() {
        let r = 0.05;
        let section = circle_section(r, E_STEEL);
        let expected_i = PI * r * r * r * r / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    // --- 3. Hollow circle section ---
    #[test]
    fn test_hollow_circle_section() {
        let ro = 0.1;
        let ri = 0.08;
        let section = hollow_circle_section(ro, ri, E_STEEL);
        let expected_i = PI * (ro.powi(4) - ri.powi(4)) / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() / expected_i < REL_TOL,
            "Hollow I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    // --- 4. I-beam section ---
    #[test]
    fn test_i_beam_section() {
        let section = i_beam_section(0.15, 0.01, 0.18, 0.01, E_STEEL);
        // Just verify it's positive and reasonable
        assert!(section.i_moment > 0.0, "I-beam I must be positive");
        assert!(section.area > 0.0, "I-beam area must be positive");
    }

    // --- 5. Simply supported uniform: max deflection ---
    #[test]
    fn test_ss_uniform_deflection() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0; // 10 kN/m
        let result = simply_supported_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = 5.0 * q * l.powi(4) / (384.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    // --- 6. Simply supported uniform: max moment ---
    #[test]
    fn test_ss_uniform_moment() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let result = simply_supported_uniform(&section, l, q);

        let expected = q * l * l / 8.0;
        assert!(
            (result.max_moment - expected).abs() / expected < REL_TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    // --- 7. Cantilever point load: max deflection ---
    #[test]
    fn test_cantilever_point_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected = p * l.powi(3) / (3.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    // --- 8. Cantilever point load: max moment ---
    #[test]
    fn test_cantilever_point_moment() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let expected = p * l;
        assert!(
            (result.max_moment - expected).abs() < TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    // --- 9. Cantilever uniform load ---
    #[test]
    fn test_cantilever_uniform_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let q = 5000.0;
        let result = cantilever_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = q * l.powi(4) / (8.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    // --- 10. Simply supported point center ---
    #[test]
    fn test_ss_point_center() {
        let section = steel_rect();
        let l = 4.0;
        let p = 10000.0;
        let result = simply_supported_point_center(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected_w = p * l.powi(3) / (48.0 * ei);
        let expected_m = p * l / 4.0;

        assert!((result.max_deflection - expected_w).abs() / expected_w < REL_TOL);
        assert!((result.max_moment - expected_m).abs() / expected_m < REL_TOL);
    }

    // --- 11. Reactions sum equals load ---
    #[test]
    fn test_reactions_equilibrium() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let total_load = q * l;
        let result = simply_supported_uniform(&section, l, q);

        let reaction_sum = result.reactions.0 + result.reactions.1;
        assert!(
            (reaction_sum - total_load).abs() / total_load < REL_TOL,
            "Sum of reactions = {}, total load = {}",
            reaction_sum,
            total_load
        );
    }

    // --- 12. Bending stress calculation ---
    #[test]
    fn test_bending_stress() {
        let section = steel_rect();
        let m = 50000.0; // 50 kN*m
        let sigma = max_bending_stress(m, &section, section.y_max);

        // sigma = M * y / I
        let expected = m * section.y_max / section.i_moment;
        assert!((sigma - expected).abs() < TOL);
    }

    // --- 13. Deflection along span ---
    #[test]
    fn test_deflection_along_span() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        // At x = 0, deflection should be 0 (simply supported)
        let w_0 = deflection_simply_supported_uniform(&section, l, q, 0.0);
        assert!(w_0.abs() < TOL, "w(0) should be 0");

        // At x = L, deflection should be 0 (simply supported)
        let w_l = deflection_simply_supported_uniform(&section, l, q, l);
        assert!(w_l.abs() < TOL, "w(L) should be 0");

        // At x = L/2, deflection should be max
        let w_mid = deflection_simply_supported_uniform(&section, l, q, l / 2.0);
        let result = simply_supported_uniform(&section, l, q);
        assert!((w_mid - result.max_deflection).abs() / result.max_deflection < REL_TOL);
    }

    // --- 14. Timoshenko correction for slender beam ---
    #[test]
    fn test_timoshenko_slender() {
        let section = rect_section(0.05, 0.1, E_STEEL); // h = 0.1m
        let l = 2.0; // L/h = 20 (slender)
        let corr = timoshenko_correction(&section, l);

        // For slender beams, Timoshenko correction should be small
        assert!(
            corr < 0.1,
            "Timoshenko correction = {} should be small for L/h=20",
            corr
        );
    }

    // --- 15. Timoshenko correction for deep beam ---
    #[test]
    fn test_timoshenko_deep() {
        let section = rect_section(0.1, 0.5, E_STEEL); // h = 0.5m
        let l = 1.0; // L/h = 2 (deep)
        let corr = timoshenko_correction(&section, l);

        // For deep beams, Timoshenko correction should be significant
        assert!(
            corr > 0.1,
            "Timoshenko correction = {} should be large for L/h=2",
            corr
        );
    }

    // --- 16. H1 obstruction matches Timoshenko ---
    #[test]
    fn test_h1_equals_timoshenko() {
        let section = steel_rect();
        let l = 3.0;
        let h1 = h1_beam(&section, l);
        let tim = timoshenko_correction(&section, l);

        assert!((h1 - tim).abs() < TOL, "H1 = {}, Timoshenko = {}", h1, tim);
    }

    // --- 17. Euler-Bernoulli validity check ---
    #[test]
    fn test_eb_validity() {
        // Slender beam (L/h > 10)
        let section_slender = rect_section(0.05, 0.1, E_STEEL);
        assert!(is_euler_bernoulli_valid(&section_slender, 2.0)); // L/h = 20

        // Deep beam (L/h < 10)
        let section_deep = rect_section(0.1, 0.5, E_STEEL);
        assert!(!is_euler_bernoulli_valid(&section_deep, 1.0)); // L/h = 2
    }

    // --- 18. Full beam evaluation ---
    #[test]
    fn test_evaluate_beam() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(10000.0),
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        assert!(verdict.max_deflection > 0.0);
        assert!(verdict.max_stress > 0.0);
        assert!(verdict.deflection_span_ratio < 1.0);
        assert!(verdict.h1_obstruction >= 0.0);
    }

    // --- 19. Fixed-fixed stiffer than simply supported ---
    #[test]
    fn test_fixed_stiffer() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        let ss = simply_supported_uniform(&section, l, q);
        let ff = fixed_fixed_uniform(&section, l, q);

        // Fixed-fixed should have smaller deflection
        assert!(
            ff.max_deflection < ss.max_deflection,
            "Fixed w = {}, SS w = {}",
            ff.max_deflection,
            ss.max_deflection
        );
    }

    // --- 20. Deflection-span ratio reasonable ---
    #[test]
    fn test_deflection_span_ratio() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(5000.0), // moderate load
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        // Typical serviceability limit: L/250 to L/360
        // delta/L < 1/250 = 0.004
        assert!(
            verdict.deflection_span_ratio < 0.01,
            "Deflection ratio = {} should be small",
            verdict.deflection_span_ratio
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__beam_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__beam_theory.rs bytes=20159 sha256=cc2fcafe7e7b6c9d73bc58731980b6da8170fc3469e50d13b27e7dd800f5e4c6

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct BeamSection {
    pub e: f64,
    pub i_moment: f64,
    pub area: f64,
    pub kappa_ga: Option<f64>,
    pub y_max: f64,
}

impl BeamSection {
    pub fn flexural_rigidity(&self) -> f64 {
        self.e * self.i_moment
    }

    pub fn has_shear_data(&self) -> bool {
        self.kappa_ga.is_some()
    }
}

pub fn rect_section(b: f64, h: f64, e: f64) -> BeamSection {
    let i = b * h * h * h / 12.0;
    let a = b * h;
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 5.0 / 6.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: h / 2.0,
    }
}

pub fn circle_section(r: f64, e: f64) -> BeamSection {
    let i = PI * r * r * r * r / 4.0;
    let a = PI * r * r;
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 9.0 / 10.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r,
    }
}

pub fn hollow_circle_section(r_outer: f64, r_inner: f64, e: f64) -> BeamSection {
    assert!(r_outer > r_inner && r_inner >= 0.0);
    let ro4 = r_outer * r_outer * r_outer * r_outer;
    let ri4 = r_inner * r_inner * r_inner * r_inner;
    let i = PI * (ro4 - ri4) / 4.0;
    let a = PI * (r_outer * r_outer - r_inner * r_inner);
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 0.5;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r_outer,
    }
}

pub fn i_beam_section(flange_w: f64, flange_t: f64, web_h: f64, web_t: f64, e: f64) -> BeamSection {
    let h_total = web_h + 2.0 * flange_t;

    let a_flange = flange_w * flange_t;
    let a_web = web_t * web_h;
    let a_total = 2.0 * a_flange + a_web;

    let d_flange = (web_h + flange_t) / 2.0; // distance from neutral axis to flange centroid
    let i_flange_self = flange_w * flange_t * flange_t * flange_t / 12.0;
    let i_flange = i_flange_self + a_flange * d_flange * d_flange;

    let i_web = web_t * web_h * web_h * web_h / 12.0;

    let i_total = 2.0 * i_flange + i_web;

    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = a_web / a_total;

    BeamSection {
        e,
        i_moment: i_total,
        area: a_total,
        kappa_ga: Some(kappa * g * a_web), // shear mainly in web
        y_max: h_total / 2.0,
    }
}

#[derive(Debug, Clone)]
pub enum BeamLoad {
    Uniform(f64),
    PointCenter(f64),
    PointAt { p: f64, a: f64 },
    Moment(f64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupportType {
    SimplySupported,
    Cantilever,
    FixedFixed,
    Propped,
}

#[derive(Debug, Clone)]
pub struct BeamProblem {
    pub section: BeamSection,
    pub length: f64,
    pub load: BeamLoad,
    pub support: SupportType,
}

#[derive(Debug, Clone)]
pub struct BeamResult {
    pub max_deflection: f64,
    pub max_moment: f64,
    pub max_shear: f64,
    pub max_slope: f64,
    pub reactions: (f64, f64),
}

#[derive(Debug, Clone)]
pub struct BeamVerdict {
    pub h1_obstruction: f64,
    pub max_deflection: f64,
    pub max_stress: f64,
    pub deflection_span_ratio: f64,
    pub is_euler_bernoulli_valid: bool,
    pub timoshenko_correction: f64,
}

pub fn simply_supported_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = 5.0 * q * l4 / (384.0 * ei);
    let m_max = q * l2 / 8.0;
    let v_max = q * l / 2.0;
    let theta_max = q * l3 / (24.0 * ei);
    let r = q * l / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

pub fn simply_supported_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (48.0 * ei);
    let m_max = p * l / 4.0;
    let v_max = p / 2.0;
    let theta_max = p * l2 / (16.0 * ei);
    let r = p / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

pub fn cantilever_point(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (3.0 * ei);
    let m_max = p * l;
    let v_max = p;
    let theta_max = p * l2 / (2.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p, 0.0), // reaction only at fixed end
    }
}

pub fn cantilever_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (8.0 * ei);
    let m_max = q * l2 / 2.0;
    let v_max = q * l;
    let theta_max = q * l3 / (6.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l, 0.0),
    }
}

pub fn max_bending_stress(m: f64, section: &BeamSection, y_max: f64) -> f64 {
    m * y_max / section.i_moment
}

pub fn section_modulus(section: &BeamSection) -> f64 {
    section.i_moment / section.y_max
}

pub fn deflection_simply_supported_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    (q * x / (24.0 * ei)) * (l3 - 2.0 * l * x2 + x3)
}

pub fn deflection_cantilever_point(section: &BeamSection, l: f64, p: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let x2 = x * x;
    let x3 = x2 * x;
    (p / (6.0 * ei)) * (3.0 * l * x2 - x3)
}

pub fn deflection_cantilever_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    let x4 = x3 * x;
    (q / (24.0 * ei)) * (6.0 * l2 * x2 - 4.0 * l * x3 + x4)
}

pub fn deflection_at(beam: &BeamProblem, x: f64) -> f64 {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            deflection_simply_supported_uniform(&beam.section, beam.length, *q, x)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            deflection_cantilever_point(&beam.section, beam.length, *p, x)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            deflection_cantilever_uniform(&beam.section, beam.length, *q, x)
        }
        _ => {
            let result = evaluate_beam_result(beam);
            let center = beam.length / 2.0;
            let dist_from_max = (x - center).abs();
            let normalized = 1.0 - (dist_from_max / center).powi(2);
            result.max_deflection * normalized.max(0.0)
        }
    }
}

pub fn timoshenko_correction(section: &BeamSection, l: f64) -> f64 {
    match section.kappa_ga {
        Some(kga) if kga > 0.0 => {
            let ei = section.flexural_rigidity();
            12.0 * ei / (kga * l * l)
        }
        _ => 0.0, // No shear data: assume pure Euler-Bernoulli
    }
}

pub fn h1_beam(section: &BeamSection, l: f64) -> f64 {
    timoshenko_correction(section, l)
}

pub fn is_euler_bernoulli_valid(section: &BeamSection, l: f64) -> bool {
    let h_approx = 2.0 * section.y_max;
    let slenderness = l / h_approx;
    slenderness > 10.0
}

fn evaluate_beam_result(beam: &BeamProblem) -> BeamResult {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            simply_supported_uniform(&beam.section, beam.length, *q)
        }
        (BeamLoad::PointCenter(p), SupportType::SimplySupported) => {
            simply_supported_point_center(&beam.section, beam.length, *p)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            cantilever_point(&beam.section, beam.length, *p)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            cantilever_uniform(&beam.section, beam.length, *q)
        }
        _ => {
            BeamResult {
                max_deflection: 0.0,
                max_moment: 0.0,
                max_shear: 0.0,
                max_slope: 0.0,
                reactions: (0.0, 0.0),
            }
        }
    }
}

pub fn evaluate_beam(problem: &BeamProblem) -> BeamVerdict {
    let result = evaluate_beam_result(problem);
    let l = problem.length;

    let sigma_max = max_bending_stress(result.max_moment, &problem.section, problem.section.y_max);

    let tim_corr = timoshenko_correction(&problem.section, l);

    let h1 = h1_beam(&problem.section, l);

    let delta_l = result.max_deflection / l;

    let eb_valid = is_euler_bernoulli_valid(&problem.section, l);

    BeamVerdict {
        h1_obstruction: h1,
        max_deflection: result.max_deflection,
        max_stress: sigma_max,
        deflection_span_ratio: delta_l,
        is_euler_bernoulli_valid: eb_valid,
        timoshenko_correction: tim_corr,
    }
}

pub fn fixed_fixed_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (384.0 * ei);
    let m_max_support = q * l2 / 12.0; // magnitude at supports
    let m_max_center = q * l2 / 24.0; // magnitude at center
    let m_max = m_max_support.max(m_max_center);
    let v_max = q * l / 2.0;
    let theta_max = 0.0; // zero slope at fixed ends

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l / 2.0, q * l / 2.0),
    }
}

pub fn fixed_fixed_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;

    let w_max = p * l3 / (192.0 * ei);
    let m_max = p * l / 8.0;
    let v_max = p / 2.0;
    let theta_max = 0.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p / 2.0, p / 2.0),
    }
}

pub const E_STEEL: f64 = 200e9;

pub const E_ALUMINUM: f64 = 70e9;

pub const E_TIMBER: f64 = 12e9;

pub const E_CONCRETE: f64 = 30e9;

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const REL_TOL: f64 = 0.01; // 1% relative tolerance for physics comparisons

    fn steel_rect() -> BeamSection {
        rect_section(0.1, 0.2, E_STEEL) // 100mm x 200mm steel
    }

    #[test]
    fn test_rect_section_moment() {
        let b = 0.1;
        let h = 0.2;
        let section = rect_section(b, h, E_STEEL);
        let expected_i = b * h * h * h / 12.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_circle_section_moment() {
        let r = 0.05;
        let section = circle_section(r, E_STEEL);
        let expected_i = PI * r * r * r * r / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_hollow_circle_section() {
        let ro = 0.1;
        let ri = 0.08;
        let section = hollow_circle_section(ro, ri, E_STEEL);
        let expected_i = PI * (ro.powi(4) - ri.powi(4)) / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() / expected_i < REL_TOL,
            "Hollow I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_i_beam_section() {
        let section = i_beam_section(0.15, 0.01, 0.18, 0.01, E_STEEL);
        assert!(section.i_moment > 0.0, "I-beam I must be positive");
        assert!(section.area > 0.0, "I-beam area must be positive");
    }

    #[test]
    fn test_ss_uniform_deflection() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0; // 10 kN/m
        let result = simply_supported_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = 5.0 * q * l.powi(4) / (384.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_ss_uniform_moment() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let result = simply_supported_uniform(&section, l, q);

        let expected = q * l * l / 8.0;
        assert!(
            (result.max_moment - expected).abs() / expected < REL_TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    #[test]
    fn test_cantilever_point_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected = p * l.powi(3) / (3.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_cantilever_point_moment() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let expected = p * l;
        assert!(
            (result.max_moment - expected).abs() < TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    #[test]
    fn test_cantilever_uniform_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let q = 5000.0;
        let result = cantilever_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = q * l.powi(4) / (8.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_ss_point_center() {
        let section = steel_rect();
        let l = 4.0;
        let p = 10000.0;
        let result = simply_supported_point_center(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected_w = p * l.powi(3) / (48.0 * ei);
        let expected_m = p * l / 4.0;

        assert!((result.max_deflection - expected_w).abs() / expected_w < REL_TOL);
        assert!((result.max_moment - expected_m).abs() / expected_m < REL_TOL);
    }

    #[test]
    fn test_reactions_equilibrium() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let total_load = q * l;
        let result = simply_supported_uniform(&section, l, q);

        let reaction_sum = result.reactions.0 + result.reactions.1;
        assert!(
            (reaction_sum - total_load).abs() / total_load < REL_TOL,
            "Sum of reactions = {}, total load = {}",
            reaction_sum,
            total_load
        );
    }

    #[test]
    fn test_bending_stress() {
        let section = steel_rect();
        let m = 50000.0; // 50 kN*m
        let sigma = max_bending_stress(m, &section, section.y_max);

        let expected = m * section.y_max / section.i_moment;
        assert!((sigma - expected).abs() < TOL);
    }

    #[test]
    fn test_deflection_along_span() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        let w_0 = deflection_simply_supported_uniform(&section, l, q, 0.0);
        assert!(w_0.abs() < TOL, "w(0) should be 0");

        let w_l = deflection_simply_supported_uniform(&section, l, q, l);
        assert!(w_l.abs() < TOL, "w(L) should be 0");

        let w_mid = deflection_simply_supported_uniform(&section, l, q, l / 2.0);
        let result = simply_supported_uniform(&section, l, q);
        assert!((w_mid - result.max_deflection).abs() / result.max_deflection < REL_TOL);
    }

    #[test]
    fn test_timoshenko_slender() {
        let section = rect_section(0.05, 0.1, E_STEEL); // h = 0.1m
        let l = 2.0; // L/h = 20 (slender)
        let corr = timoshenko_correction(&section, l);

        assert!(
            corr < 0.1,
            "Timoshenko correction = {} should be small for L/h=20",
            corr
        );
    }

    #[test]
    fn test_timoshenko_deep() {
        let section = rect_section(0.1, 0.5, E_STEEL); // h = 0.5m
        let l = 1.0; // L/h = 2 (deep)
        let corr = timoshenko_correction(&section, l);

        assert!(
            corr > 0.1,
            "Timoshenko correction = {} should be large for L/h=2",
            corr
        );
    }

    #[test]
    fn test_h1_equals_timoshenko() {
        let section = steel_rect();
        let l = 3.0;
        let h1 = h1_beam(&section, l);
        let tim = timoshenko_correction(&section, l);

        assert!((h1 - tim).abs() < TOL, "H1 = {}, Timoshenko = {}", h1, tim);
    }

    #[test]
    fn test_eb_validity() {
        let section_slender = rect_section(0.05, 0.1, E_STEEL);
        assert!(is_euler_bernoulli_valid(&section_slender, 2.0)); // L/h = 20

        let section_deep = rect_section(0.1, 0.5, E_STEEL);
        assert!(!is_euler_bernoulli_valid(&section_deep, 1.0)); // L/h = 2
    }

    #[test]
    fn test_evaluate_beam() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(10000.0),
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        assert!(verdict.max_deflection > 0.0);
        assert!(verdict.max_stress > 0.0);
        assert!(verdict.deflection_span_ratio < 1.0);
        assert!(verdict.h1_obstruction >= 0.0);
    }

    #[test]
    fn test_fixed_stiffer() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        let ss = simply_supported_uniform(&section, l, q);
        let ff = fixed_fixed_uniform(&section, l, q);

        assert!(
            ff.max_deflection < ss.max_deflection,
            "Fixed w = {}, SS w = {}",
            ff.max_deflection,
            ss.max_deflection
        );
    }

    #[test]
    fn test_deflection_span_ratio() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(5000.0), // moderate load
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        assert!(
            verdict.deflection_span_ratio < 0.01,
            "Deflection ratio = {} should be small",
            verdict.deflection_span_ratio
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__beam_theory.rs
