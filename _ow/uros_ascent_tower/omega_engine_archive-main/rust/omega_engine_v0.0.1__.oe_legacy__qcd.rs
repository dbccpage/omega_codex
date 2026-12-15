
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
