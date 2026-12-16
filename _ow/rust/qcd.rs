// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_2__qcd.rs bytes=15212 sha256=115dc19ad8f687c4c4ff7627f5f855205449dafaf4e0239020908d51931e6b1e
//! # QCD: SU(3) Color Algebra and Confinement
//! status: Coal
//! invariance_level: Tier 6
//!
//! Implements QCD as a non-abelian SU(3) gauge theory. The negative beta
//! function produces asymptotic freedom (coupling weakens at high energy),
//! and the Wilson loop area law diagnoses confinement at low energy.
//!
//! ## Mathematical Content
//!
//! **SU(3) Color Algebra:**
//!   Generators T^a (a=1..8), Gell-Mann matrices.
//!   Structure constants f^{abc}, Casimir operators C_F = 4/3, C_A = 3.
//!
//! **QCD Beta Function (1-loop):**
//!   beta(g) = -g^3/(16pi^2) * (11*C_A/3 - 4*T_F*n_f/3)
//!   For SU(3): beta_0 = 11 - 2*n_f/3
//!   Asymptotic freedom: beta < 0 when n_f < 33/2 = 16.5
//!
//! **Running Coupling:**
//!   alpha_s(mu) = alpha_s(mu_0) / (1 + (beta_0*alpha_s(mu_0))/(2*pi) * ln(mu/mu_0))
//!
//! **Wilson Loop:**
//!   W(C) = tr P exp(ig oint_C A_mu dx^mu)
//!   Area law: W ~ exp(-sigma*Area) => confinement
//!   Perimeter law: W ~ exp(-mu*Perimeter) => deconfinement
//!
//! ## Composition from Tower
//!
//! - L059: QFT basics (propagator, path integral)
//! - L064: Renormalization group (beta function framework)
//! - L059_1: QED comparison (abelian vs non-abelian beta sign)

use std::f64::consts::PI;

// ============================================================================
// SU(3) Color Algebra
// ============================================================================

/// SU(3) Casimir operator for the fundamental representation.
/// C_F = (N^2 - 1) / (2N) = 4/3 for N=3.
pub const CASIMIR_F: f64 = 4.0 / 3.0;

/// SU(3) Casimir operator for the adjoint representation.
/// C_A = N = 3 for SU(3).
pub const CASIMIR_A: f64 = 3.0;

/// Dynkin index for the fundamental representation.
/// T_F = 1/2 for SU(N).
pub const DYNKIN_INDEX_F: f64 = 0.5;

/// Number of colors N_c = 3.
pub const N_COLORS: u32 = 3;

/// Number of gluons = N_c^2 - 1 = 8.
pub const N_GLUONS: u32 = 8;

/// Color representation of a particle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ColorRep {
    /// Fundamental representation (quarks): dimension 3
    Fundamental,
    /// Anti-fundamental representation (antiquarks): dimension 3
    AntiFundamental,
    /// Adjoint representation (gluons): dimension 8
    Adjoint,
    /// Singlet (color-neutral hadrons): dimension 1
    Singlet,
}

impl ColorRep {
    /// Dimension of the representation.
    pub fn dimension(self) -> u32 {
        match self {
            ColorRep::Fundamental | ColorRep::AntiFundamental => N_COLORS,
            ColorRep::Adjoint => N_GLUONS,
            ColorRep::Singlet => 1,
        }
    }

    /// Casimir eigenvalue for this representation.
    pub fn casimir(self) -> f64 {
        match self {
            ColorRep::Fundamental | ColorRep::AntiFundamental => CASIMIR_F,
            ColorRep::Adjoint => CASIMIR_A,
            ColorRep::Singlet => 0.0,
        }
    }
}

/// Check if a combination of color representations can form a singlet.
///
/// Physical hadrons must be color singlets:
///   - Mesons: 3 x 3-bar contains 1 (quark-antiquark)
///   - Baryons: 3 x 3 x 3 contains 1 (three quarks, antisymmetric)
///   - Glueballs: 8 x 8 contains 1
pub fn can_form_singlet(reps: &[ColorRep]) -> bool {
    match reps {
        // quark + antiquark -> meson (singlet in 3 x 3-bar)
        [ColorRep::Fundamental, ColorRep::AntiFundamental]
        | [ColorRep::AntiFundamental, ColorRep::Fundamental] => true,
        // three quarks -> baryon (singlet in 3 x 3 x 3 via epsilon tensor)
        [ColorRep::Fundamental, ColorRep::Fundamental, ColorRep::Fundamental] => true,
        // three antiquarks -> antibaryon
        [ColorRep::AntiFundamental, ColorRep::AntiFundamental, ColorRep::AntiFundamental] => true,
        // two gluons -> glueball candidate
        [ColorRep::Adjoint, ColorRep::Adjoint] => true,
        // singlet alone
        [ColorRep::Singlet] => true,
        // empty = vacuum (trivially singlet)
        [] => true,
        _ => false,
    }
}

// ============================================================================
// QCD Beta Function and Asymptotic Freedom
// ============================================================================

/// One-loop QCD beta function coefficient beta_0.
///
/// beta_0 = (11*C_A - 4*T_F*n_f) / 3
///        = (11*3 - 4*(1/2)*n_f) / 3
///        = (33 - 2*n_f) / 3
///
/// Asymptotic freedom requires beta_0 > 0, i.e., n_f < 33/2 = 16.5.
pub fn beta_0(n_f: u32) -> f64 {
    (33.0 - 2.0 * n_f as f64) / 3.0
}

/// One-loop QCD beta function: beta(alpha_s) = -(beta_0 / (2*pi)) * alpha_s^2.
///
/// Negative beta => coupling decreases at high energy = asymptotic freedom.
pub fn qcd_beta_function(alpha_s: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    -(b0 / (2.0 * PI)) * alpha_s * alpha_s
}

/// Number of active flavors at which asymptotic freedom is lost.
///
/// beta_0 = 0 when n_f = 33/2 = 16.5.
/// So the critical integer is n_f = 17 (beta_0 becomes negative => no AF).
pub fn asymptotic_freedom_critical_nf() -> u32 {
    17
}

/// QCD running coupling at one-loop:
///
/// alpha_s(mu) = alpha_s(mu_0) / (1 + (beta_0 * alpha_s(mu_0))/(2*pi) * ln(mu/mu_0))
///
/// For beta_0 > 0: coupling decreases as mu increases (asymptotic freedom).
pub fn qcd_running_coupling(alpha_s_0: f64, log_mu_ratio: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    let denom = 1.0 + (b0 * alpha_s_0 / (2.0 * PI)) * log_mu_ratio;
    if denom <= 0.0 {
        // Landau pole / confinement regime
        f64::INFINITY
    } else {
        alpha_s_0 / denom
    }
}

/// Lambda_QCD scale: the energy at which alpha_s formally diverges.
///
/// ln(Lambda_QCD / mu_0) = -2*pi / (beta_0 * alpha_s(mu_0))
pub fn lambda_qcd_log_scale(alpha_s_0: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    -2.0 * PI / (b0 * alpha_s_0)
}

// ============================================================================
// Superficial Degree of Divergence (QCD)
// ============================================================================

/// Superficial degree of divergence for QCD in d=4:
///
/// D = 4 - (3/2)*N_q - N_g
///
/// where N_q = external quark legs, N_g = external gluon legs.
/// Same form as QED but with quarks replacing electrons and gluons replacing photons,
/// plus additional gluon self-interactions (3-gluon, 4-gluon vertices).
pub fn superficial_divergence_qcd(n_quark: u32, n_gluon: u32) -> i32 {
    let two_d = 8 - 3 * n_quark as i32 - 2 * n_gluon as i32;
    two_d / 2
}

// ============================================================================
// Wilson Loop and Confinement
// ============================================================================

/// Wilson loop potential model.
///
/// The static quark-antiquark potential extracted from Wilson loops:
///   V(r) = -alpha_s * C_F / r + sigma * r
///
/// First term: Coulomb (perturbative, short distance)
/// Second term: linear confinement (string tension sigma, long distance)
#[derive(Debug, Clone)]
pub struct WilsonPotential {
    /// Strong coupling constant.
    pub alpha_s: f64,
    /// String tension (GeV^2), typically ~0.18 GeV^2.
    pub sigma: f64,
}

impl WilsonPotential {
    /// Compute the static potential V(r).
    pub fn potential(&self, r: f64) -> f64 {
        if r <= 0.0 {
            return f64::INFINITY;
        }
        -self.alpha_s * CASIMIR_F / r + self.sigma * r
    }

    /// Wilson loop expectation value for a rectangular R x T loop.
    ///
    /// Area law: W ~ exp(-sigma * R * T) for large loops (confinement).
    /// Perimeter law: W ~ exp(-mu * 2(R+T)) for deconfinement.
    pub fn wilson_loop_area_law(&self, r: f64, t: f64) -> f64 {
        (-self.sigma * r * t).exp()
    }

    /// Wilson loop perimeter law (deconfined phase).
    pub fn wilson_loop_perimeter_law(&self, r: f64, t: f64, mu: f64) -> f64 {
        (-mu * 2.0 * (r + t)).exp()
    }

    /// Diagnose confinement from Wilson loop scaling.
    ///
    /// Returns true if area law dominates (confined), false if perimeter law dominates.
    /// Criterion: for large enough loops, area term > perimeter term.
    pub fn is_confined(&self) -> bool {
        self.sigma > 0.0
    }
}

// ============================================================================
// Gluon Self-Coupling
// ============================================================================

/// QCD has gluon self-interaction vertices absent in QED.
/// This is the origin of asymptotic freedom.
///
/// Vertex types:
///   - 3-gluon vertex: proportional to g * f^{abc}
///   - 4-gluon vertex: proportional to g^2
///   - quark-gluon vertex: proportional to g * T^a
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QCDVertex {
    /// Quark-quark-gluon: g * T^a
    QuarkGluon,
    /// Triple gluon: g * f^{abc}
    TripleGluon,
    /// Quartic gluon: g^2 * f^{abe} * f^{cde}
    QuarticGluon,
}

impl QCDVertex {
    /// Power of the coupling constant at this vertex.
    pub fn coupling_power(self) -> u32 {
        match self {
            QCDVertex::QuarkGluon | QCDVertex::TripleGluon => 1,
            QCDVertex::QuarticGluon => 2,
        }
    }

    /// Does this vertex involve gluon self-coupling?
    /// (absent in QED — this is the key difference)
    pub fn is_gluon_self_coupling(self) -> bool {
        matches!(self, QCDVertex::TripleGluon | QCDVertex::QuarticGluon)
    }
}

// ============================================================================
// H1 Diagnostic
// ============================================================================

/// Compute the H1 obstruction for QCD coupling at a given scale.
///
/// H1 = |alpha_s(mu) - alpha_s_target| measures how far the running
/// coupling is from its expected value at scale mu.
pub fn h1_qcd_coupling(alpha_s_0: f64, log_mu_ratio: f64, n_f: u32, alpha_s_target: f64) -> f64 {
    let alpha_s_running = qcd_running_coupling(alpha_s_0, log_mu_ratio, n_f);
    if alpha_s_running.is_infinite() {
        return f64::INFINITY;
    }
    (alpha_s_running - alpha_s_target).abs()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const ALPHA_S_MZ: f64 = 0.118; // alpha_s at M_Z ~ 91 GeV
    const NF_PHYSICAL: u32 = 6; // 6 quark flavors (u,d,s,c,b,t)

    #[test]
    fn test_casimir_fundamental() {
        let eps = 1e-10;
        assert!((CASIMIR_F - 4.0 / 3.0).abs() < eps);
    }

    #[test]
    fn test_casimir_adjoint() {
        assert!((CASIMIR_A - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_asymptotic_freedom_physical() {
        // With n_f = 6 (physical), beta function must be negative
        let beta = qcd_beta_function(ALPHA_S_MZ, NF_PHYSICAL);
        assert!(
            beta < 0.0,
            "QCD beta must be negative for n_f=6, got {}",
            beta
        );
    }

    #[test]
    fn test_asymptotic_freedom_lost_at_nf_17() {
        // beta_0 = (33 - 2*17)/3 = (33 - 34)/3 = -1/3 < 0
        // So beta function becomes positive (no asymptotic freedom)
        let b0 = beta_0(17);
        assert!(b0 < 0.0, "beta_0 should be negative for n_f=17, got {}", b0);

        // Confirm n_f=16 still has AF
        let b0_16 = beta_0(16);
        assert!(
            b0_16 > 0.0,
            "beta_0 should be positive for n_f=16, got {}",
            b0_16
        );
    }

    #[test]
    fn test_qcd_vs_qed_beta_sign() {
        // QCD: beta < 0 (asymptotic freedom)
        let beta_qcd = qcd_beta_function(ALPHA_S_MZ, NF_PHYSICAL);
        assert!(beta_qcd < 0.0);

        // QED: beta > 0 (from L059_1)
        // QED beta = 2*alpha^2 / (3*pi) > 0 for any alpha > 0
        let alpha_qed = 1.0 / 137.036;
        let beta_qed = 2.0 * alpha_qed * alpha_qed / (3.0 * PI);
        assert!(beta_qed > 0.0);

        // Key physics: opposite signs!
        assert!(beta_qcd.signum() != beta_qed.signum());
    }

    #[test]
    fn test_running_coupling_decreases_at_high_energy() {
        // Asymptotic freedom: alpha_s decreases as mu increases
        let alpha_low = qcd_running_coupling(ALPHA_S_MZ, 0.0, NF_PHYSICAL);
        let alpha_high = qcd_running_coupling(ALPHA_S_MZ, 5.0, NF_PHYSICAL);
        assert!(
            alpha_high < alpha_low,
            "alpha_s should decrease at higher energy: {} < {} failed",
            alpha_high,
            alpha_low
        );
    }

    #[test]
    fn test_wilson_area_law_confinement() {
        let wp = WilsonPotential {
            alpha_s: 0.3,
            sigma: 0.18,
        };

        // Area law: Wilson loop decays exponentially with area
        let w_small = wp.wilson_loop_area_law(1.0, 1.0);
        let w_large = wp.wilson_loop_area_law(2.0, 2.0);
        assert!(w_large < w_small, "Wilson loop should decrease with area");

        // Ratio should scale as exp(-sigma * delta_area)
        let ratio = (w_small.ln() - w_large.ln()) / (4.0 - 1.0);
        assert!(
            (ratio - wp.sigma).abs() < 1e-10,
            "Should extract string tension"
        );

        assert!(wp.is_confined());
    }

    #[test]
    fn test_color_singlet_mesons() {
        // Meson: quark + antiquark = singlet
        assert!(can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::AntiFundamental
        ]));
    }

    #[test]
    fn test_color_singlet_baryons() {
        // Baryon: 3 quarks with antisymmetric color = singlet
        assert!(can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::Fundamental,
            ColorRep::Fundamental,
        ]));
    }

    #[test]
    fn test_color_non_singlet() {
        // Single quark is NOT a singlet (confinement!)
        assert!(!can_form_singlet(&[ColorRep::Fundamental]));
        // Two quarks (not quark-antiquark) is not a singlet in simple model
        assert!(!can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::Fundamental
        ]));
    }

    #[test]
    fn test_superficial_divergence_qcd() {
        // Quark self-energy: N_q=2, N_g=0 -> D = 4 - 3 = 1
        assert_eq!(superficial_divergence_qcd(2, 0), 1);
        // Gluon self-energy: N_q=0, N_g=2 -> D = 4 - 2 = 2
        assert_eq!(superficial_divergence_qcd(0, 2), 2);
        // Vertex: N_q=2, N_g=1 -> D = 4 - 3 - 1 = 0
        assert_eq!(superficial_divergence_qcd(2, 1), 0);
    }

    #[test]
    fn test_gluon_self_coupling_absent_in_qed() {
        // Triple and quartic gluon vertices have no QED analog
        assert!(QCDVertex::TripleGluon.is_gluon_self_coupling());
        assert!(QCDVertex::QuarticGluon.is_gluon_self_coupling());
        assert!(!QCDVertex::QuarkGluon.is_gluon_self_coupling());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_2__qcd.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__qcd.rs bytes=7219 sha256=12ea281857f41685194d8cbced76497a085030eac070353f6aa8300a0f83deed

use std::f64::consts::PI;

pub const CASIMIR_F: f64 = 4.0 / 3.0;

pub const CASIMIR_A: f64 = 3.0;

pub const DYNKIN_INDEX_F: f64 = 0.5;

pub const N_COLORS: u32 = 3;

pub const N_GLUONS: u32 = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ColorRep {
    Fundamental,
    AntiFundamental,
    Adjoint,
    Singlet,
}

impl ColorRep {
    pub fn dimension(self) -> u32 {
        match self {
            ColorRep::Fundamental | ColorRep::AntiFundamental => N_COLORS,
            ColorRep::Adjoint => N_GLUONS,
            ColorRep::Singlet => 1,
        }
    }

    pub fn casimir(self) -> f64 {
        match self {
            ColorRep::Fundamental | ColorRep::AntiFundamental => CASIMIR_F,
            ColorRep::Adjoint => CASIMIR_A,
            ColorRep::Singlet => 0.0,
        }
    }
}

pub fn can_form_singlet(reps: &[ColorRep]) -> bool {
    match reps {
        [ColorRep::Fundamental, ColorRep::AntiFundamental]
        | [ColorRep::AntiFundamental, ColorRep::Fundamental] => true,
        [ColorRep::Fundamental, ColorRep::Fundamental, ColorRep::Fundamental] => true,
        [ColorRep::AntiFundamental, ColorRep::AntiFundamental, ColorRep::AntiFundamental] => true,
        [ColorRep::Adjoint, ColorRep::Adjoint] => true,
        [ColorRep::Singlet] => true,
        [] => true,
        _ => false,
    }
}

pub fn beta_0(n_f: u32) -> f64 {
    (33.0 - 2.0 * n_f as f64) / 3.0
}

pub fn qcd_beta_function(alpha_s: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    -(b0 / (2.0 * PI)) * alpha_s * alpha_s
}

pub fn asymptotic_freedom_critical_nf() -> u32 {
    17
}

pub fn qcd_running_coupling(alpha_s_0: f64, log_mu_ratio: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    let denom = 1.0 + (b0 * alpha_s_0 / (2.0 * PI)) * log_mu_ratio;
    if denom <= 0.0 {
        f64::INFINITY
    } else {
        alpha_s_0 / denom
    }
}

pub fn lambda_qcd_log_scale(alpha_s_0: f64, n_f: u32) -> f64 {
    let b0 = beta_0(n_f);
    -2.0 * PI / (b0 * alpha_s_0)
}

pub fn superficial_divergence_qcd(n_quark: u32, n_gluon: u32) -> i32 {
    let two_d = 8 - 3 * n_quark as i32 - 2 * n_gluon as i32;
    two_d / 2
}

#[derive(Debug, Clone)]
pub struct WilsonPotential {
    pub alpha_s: f64,
    pub sigma: f64,
}

impl WilsonPotential {
    pub fn potential(&self, r: f64) -> f64 {
        if r <= 0.0 {
            return f64::INFINITY;
        }
        -self.alpha_s * CASIMIR_F / r + self.sigma * r
    }

    pub fn wilson_loop_area_law(&self, r: f64, t: f64) -> f64 {
        (-self.sigma * r * t).exp()
    }

    pub fn wilson_loop_perimeter_law(&self, r: f64, t: f64, mu: f64) -> f64 {
        (-mu * 2.0 * (r + t)).exp()
    }

    pub fn is_confined(&self) -> bool {
        self.sigma > 0.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QCDVertex {
    QuarkGluon,
    TripleGluon,
    QuarticGluon,
}

impl QCDVertex {
    pub fn coupling_power(self) -> u32 {
        match self {
            QCDVertex::QuarkGluon | QCDVertex::TripleGluon => 1,
            QCDVertex::QuarticGluon => 2,
        }
    }

    pub fn is_gluon_self_coupling(self) -> bool {
        matches!(self, QCDVertex::TripleGluon | QCDVertex::QuarticGluon)
    }
}

pub fn h1_qcd_coupling(alpha_s_0: f64, log_mu_ratio: f64, n_f: u32, alpha_s_target: f64) -> f64 {
    let alpha_s_running = qcd_running_coupling(alpha_s_0, log_mu_ratio, n_f);
    if alpha_s_running.is_infinite() {
        return f64::INFINITY;
    }
    (alpha_s_running - alpha_s_target).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALPHA_S_MZ: f64 = 0.118; // alpha_s at M_Z ~ 91 GeV
    const NF_PHYSICAL: u32 = 6; // 6 quark flavors (u,d,s,c,b,t)

    #[test]
    fn test_casimir_fundamental() {
        let eps = 1e-10;
        assert!((CASIMIR_F - 4.0 / 3.0).abs() < eps);
    }

    #[test]
    fn test_casimir_adjoint() {
        assert!((CASIMIR_A - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_asymptotic_freedom_physical() {
        let beta = qcd_beta_function(ALPHA_S_MZ, NF_PHYSICAL);
        assert!(
            beta < 0.0,
            "QCD beta must be negative for n_f=6, got {}",
            beta
        );
    }

    #[test]
    fn test_asymptotic_freedom_lost_at_nf_17() {
        let b0 = beta_0(17);
        assert!(b0 < 0.0, "beta_0 should be negative for n_f=17, got {}", b0);

        let b0_16 = beta_0(16);
        assert!(
            b0_16 > 0.0,
            "beta_0 should be positive for n_f=16, got {}",
            b0_16
        );
    }

    #[test]
    fn test_qcd_vs_qed_beta_sign() {
        let beta_qcd = qcd_beta_function(ALPHA_S_MZ, NF_PHYSICAL);
        assert!(beta_qcd < 0.0);

        let alpha_qed = 1.0 / 137.036;
        let beta_qed = 2.0 * alpha_qed * alpha_qed / (3.0 * PI);
        assert!(beta_qed > 0.0);

        assert!(beta_qcd.signum() != beta_qed.signum());
    }

    #[test]
    fn test_running_coupling_decreases_at_high_energy() {
        let alpha_low = qcd_running_coupling(ALPHA_S_MZ, 0.0, NF_PHYSICAL);
        let alpha_high = qcd_running_coupling(ALPHA_S_MZ, 5.0, NF_PHYSICAL);
        assert!(
            alpha_high < alpha_low,
            "alpha_s should decrease at higher energy: {} < {} failed",
            alpha_high,
            alpha_low
        );
    }

    #[test]
    fn test_wilson_area_law_confinement() {
        let wp = WilsonPotential {
            alpha_s: 0.3,
            sigma: 0.18,
        };

        let w_small = wp.wilson_loop_area_law(1.0, 1.0);
        let w_large = wp.wilson_loop_area_law(2.0, 2.0);
        assert!(w_large < w_small, "Wilson loop should decrease with area");

        let ratio = (w_small.ln() - w_large.ln()) / (4.0 - 1.0);
        assert!(
            (ratio - wp.sigma).abs() < 1e-10,
            "Should extract string tension"
        );

        assert!(wp.is_confined());
    }

    #[test]
    fn test_color_singlet_mesons() {
        assert!(can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::AntiFundamental
        ]));
    }

    #[test]
    fn test_color_singlet_baryons() {
        assert!(can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::Fundamental,
            ColorRep::Fundamental,
        ]));
    }

    #[test]
    fn test_color_non_singlet() {
        assert!(!can_form_singlet(&[ColorRep::Fundamental]));
        assert!(!can_form_singlet(&[
            ColorRep::Fundamental,
            ColorRep::Fundamental
        ]));
    }

    #[test]
    fn test_superficial_divergence_qcd() {
        assert_eq!(superficial_divergence_qcd(2, 0), 1);
        assert_eq!(superficial_divergence_qcd(0, 2), 2);
        assert_eq!(superficial_divergence_qcd(2, 1), 0);
    }

    #[test]
    fn test_gluon_self_coupling_absent_in_qed() {
        assert!(QCDVertex::TripleGluon.is_gluon_self_coupling());
        assert!(QCDVertex::QuarticGluon.is_gluon_self_coupling());
        assert!(!QCDVertex::QuarkGluon.is_gluon_self_coupling());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__qcd.rs
