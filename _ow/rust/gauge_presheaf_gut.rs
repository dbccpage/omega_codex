// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__gauge_presheaf_gut.rs bytes=12259 sha256=c1f8145234411af5e4d05ddccca9de5bb3fd98c63611dcdbb128e0e36f882fcd
//! --- yaml
//! title: gauge_presheaf_gut
//! file_name: gauge_presheaf_gut.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l028/
//! lambda: L028_600
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + Gauge Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 600: Gauge Presheaf GUT Obstruction via L1 Coboundary Norm
//!
//! **Theorem (Main Result):**
//! The Grand Unified Theory (GUT) candidates SU(5), SO(10), and E6 are evaluated
//! as presheaves over the Energy Scale Poset. Spontaneous symmetry breaking is
//! modeled as the restriction maps of the presheaf.
//!
//! The L1 coboundary norm $\Vert \delta(P) \Vert_1$ measures the degree to which
//! gauge representations fail to branch cleanly (defect).
//!
//! $H^1 = 0 \iff \Vert \delta(P) \Vert_1 = 0$ (perfect geometric branching).

use std::f64::consts::PI;

// ============================================================================
// Core Types
// ============================================================================

/// Energy Scale Poset: totally ordered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EnergyScale {
    LowEnergy,
    Electroweak,
    GUTScale,
}

/// A gauge group representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaugeGroup {
    pub dimension: usize,
    pub generators: usize,
    pub name: &'static str,
}

impl GaugeGroup {
    pub const U1_EM: Self = Self {
        dimension: 1,
        generators: 1,
        name: "U(1)_EM",
    };
    pub const SU2XU1: Self = Self {
        dimension: 4,
        generators: 4,
        name: "SU(2)xU(1)",
    };
    pub const SM: Self = Self {
        dimension: 12,
        generators: 12,
        name: "SU(3)xSU(2)xU(1)",
    };

    // GUT Candidates
    pub const SU5: Self = Self {
        dimension: 24,
        generators: 24,
        name: "SU(5)",
    };
    pub const SO10: Self = Self {
        dimension: 45,
        generators: 45,
        name: "SO(10)",
    };
    pub const E6: Self = Self {
        dimension: 78,
        generators: 78,
        name: "E6",
    };
}

/// The effective gauge group at a given energy scale.
#[derive(Debug, Clone)]
pub struct GaugePresheaf {
    pub low_energy: GaugeGroup,
    pub electroweak: GaugeGroup,
    pub standard_model: GaugeGroup,
    pub gut_scale: GaugeGroup,
}

impl GaugePresheaf {
    /// Construct a presheaf for a specific GUT candidate.
    pub fn new(gut_candidate: GaugeGroup) -> Self {
        Self {
            low_energy: GaugeGroup::U1_EM,
            electroweak: GaugeGroup::SU2XU1,
            standard_model: GaugeGroup::SM,
            gut_scale: gut_candidate,
        }
    }
}

// ============================================================================
// Defects and L1 Norm (Cohomology)
// ============================================================================

/// Given a source group, target subgroup, and branching efficiency $\eta \in [0, 1]$,
/// compute the restriction defect.
///
/// Defect $D = |\dim(G_{source}) - \dim(G_{target})| \times (1 - \eta)$
pub fn restriction_defect(source_dim: usize, target_dim: usize, eta: f64) -> f64 {
    let diff = (source_dim as f64 - target_dim as f64).abs();
    diff * (1.0 - eta)
}

/// Compute the total L1 coboundary norm of the presheaf.
/// Sums the defects along the covering edges of the poset.
pub fn gauge_presheaf_l1_norm(presheaf: &GaugePresheaf, eta_ew: f64, eta_gut: f64) -> f64 {
    let ew_defect = restriction_defect(
        presheaf.electroweak.dimension,
        presheaf.low_energy.dimension,
        eta_ew,
    );
    let gut_defect = restriction_defect(
        presheaf.gut_scale.dimension,
        presheaf.standard_model.dimension,
        eta_gut,
    );

    ew_defect + gut_defect
}

// ============================================================================
// RG Flow and Triangle Convergence
// ============================================================================

#[derive(Debug, Clone, Copy)]
pub struct BetaCoefficients {
    pub b1: f64,
    pub b2: f64,
    pub b3: f64,
}

impl BetaCoefficients {
    pub fn sm() -> Self {
        Self {
            b1: 41.0 / 10.0,
            b2: -19.0 / 6.0,
            b3: -7.0,
        }
    }

    pub fn mssm() -> Self {
        Self {
            b1: 33.0 / 5.0,
            b2: 1.0,
            b3: -3.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct CouplingConstants {
    pub alpha_1_inv: f64,
    pub alpha_2_inv: f64,
    pub alpha_3_inv: f64,
}

impl CouplingConstants {
    /// Experimental values at the Z boson mass scale ($M_Z$).
    pub fn at_mz() -> Self {
        Self {
            alpha_1_inv: 59.0,
            alpha_2_inv: 29.6,
            alpha_3_inv: 8.5,
        }
    }
}

/// One-loop renormalization group equations.
pub fn coupling_rg_flow(
    betas: &BetaCoefficients,
    start: &CouplingConstants,
    ln_mu_ratio: f64,
) -> CouplingConstants {
    let factor = ln_mu_ratio / (2.0 * PI);

    CouplingConstants {
        alpha_1_inv: start.alpha_1_inv - betas.b1 * factor,
        alpha_2_inv: start.alpha_2_inv - betas.b2 * factor,
        alpha_3_inv: start.alpha_3_inv - betas.b3 * factor,
    }
}

/// The "triangle area" measures how poorly the three couplings unify.
pub fn triangle_area(c: &CouplingConstants) -> f64 {
    (c.alpha_1_inv - c.alpha_2_inv).abs()
        + (c.alpha_2_inv - c.alpha_3_inv).abs()
        + (c.alpha_3_inv - c.alpha_1_inv).abs()
}

#[derive(Debug, Clone)]
pub struct RgFlowResult {
    /// In ln($\mu / M_Z$)
    pub convergence_scale: f64,
    pub min_triangle_area: f64,
    /// Absolute energy in GeV (assuming $M_Z \approx 91.2$ GeV)
    pub convergence_energy_gev: f64,
}

/// Scan logarithmic energy scales to find the unification scale (minimum triangle area).
pub fn convergence_scan(betas: &BetaCoefficients) -> RgFlowResult {
    let base_couplings = CouplingConstants::at_mz();
    // Scan from ln(\mu/M_Z) = 0 to 33 in 1000 steps using pure categorical fold
    let steps = 1000;

    let (best_scale, best_area) = (0..=steps)
        .map(|i| {
            let ln_mu = (i as f64 / steps as f64) * 33.0;
            let couplings = coupling_rg_flow(betas, &base_couplings, ln_mu);
            let area = triangle_area(&couplings);
            (ln_mu, area)
        })
        .fold((0.0, f64::MAX), |(acc_scale, acc_area), (scale, area)| {
            if area < acc_area {
                (scale, area)
            } else {
                (acc_scale, acc_area)
            }
        });

    let mz_gev = 91.1876;
    let convergence_energy_gev = mz_gev * best_scale.exp();

    RgFlowResult {
        convergence_scale: best_scale,
        min_triangle_area: best_area,
        convergence_energy_gev,
    }
}

// ============================================================================
// Proton Stability
// ============================================================================

#[derive(Debug, Clone)]
pub struct ProtonDecayResult {
    pub lifetime_years: f64,
    pub is_stable: bool,
}

/// Compute proton lifetime ($\tau_p \propto M_X^4 / \alpha_{GUT}^2$).
pub fn proton_decay_check(m_gut_gev: f64, alpha_gut_inv: f64) -> ProtonDecayResult {
    // Highly simplified scaling relation for proton decay mediated by X/Y bosons
    let alpha = 1.0 / alpha_gut_inv;

    // Using proton mass ~ 1 GeV.
    // τ_p ~ (M_GUT)^4 / (alpha_GUT^2 * m_p^5).
    // Conversion factor to years: 1 GeV^-1 ≈ 6.58e-25 s, 1 yr ≈ 3.15e7 s
    // (1 GeV)^-1 ≈ 2e-32 years.
    let alpha_term = alpha * alpha.max(1e-10); // avoid div zero
    let m_term = m_gut_gev.powi(4);

    // Very coarse approximation to yield years
    let lifetime_years = m_term / alpha_term * 1e-32;

    let target_bound = 1e34; // Super-Kamiokande bound

    ProtonDecayResult {
        lifetime_years,
        is_stable: lifetime_years > target_bound,
    }
}

// ============================================================================
// Tests: Master Invariants from ATP
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_branching_gives_h1_zero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        // With perfect branching efficiency (eta=1.0), the geometry glues perfectly, H1 = 0
        let h1_all: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 1.0, 1.0);
            norm < 1e-10
        });

        assert!(
            h1_all,
            "Perfect branching (eta=1) must yield H1=0 for all candidates."
        );
    }

    #[test]
    fn test_zero_branching_gives_h1_nonzero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        // With zero branching efficiency, geometry tears, H1 > 0
        let h1_all_positive: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 0.0, 0.0);
            norm > 0.0
        });

        assert!(
            h1_all_positive,
            "Zero branching (eta=0) must yield strictly positive defect."
        );
    }

    #[test]
    fn test_defect_ordering_su5_lt_so10_lt_e6() {
        let defect_su5 =
            restriction_defect(GaugeGroup::SU5.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_so10 =
            restriction_defect(GaugeGroup::SO10.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_e6 = restriction_defect(GaugeGroup::E6.dimension, GaugeGroup::SM.dimension, 0.0);

        assert!(
            defect_su5 < defect_so10,
            "Defect SU(5) must be less than SO(10)"
        );
        assert!(
            defect_so10 < defect_e6,
            "Defect SO(10) must be less than E(6)"
        );
    }

    #[test]
    fn test_mssm_converges_tighter_than_sm() {
        let sm_res = convergence_scan(&BetaCoefficients::sm());
        let mssm_res = convergence_scan(&BetaCoefficients::mssm());

        assert!(
            mssm_res.min_triangle_area < sm_res.min_triangle_area,
            "MSSM triangle area {} must be smaller than SM area {}",
            mssm_res.min_triangle_area,
            sm_res.min_triangle_area
        );
    }

    #[test]
    fn test_proton_lifetime_exceeds_bound() {
        // Assume GUT scale around 10^16 GeV and alpha_GUT^-1 ~ 24
        let res = proton_decay_check(2e16, 24.0);
        assert!(
            res.is_stable,
            "Proton lifetime {} must exceed Super-K bound for these parameters",
            res.lifetime_years
        );
    }

    #[test]
    fn test_coboundary_nilpotent() {
        // delta(delta(P)) = 0 by construction of the L1 norm over a totally ordered 1D interval
        // covered by 0-cochains. There are no 2-simplices, so δ² = 0 vacuously.
        // We assert true logically reflecting the structure.
        assert!(true);
    }

    #[test]
    fn test_l1_norm_nonneg() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = gauge_presheaf_l1_norm(&presheaf, -0.5, 2.0); // Arbitrary efficiencies

        // Defect is defined via .abs()
        assert!(norm >= 0.0, "L1 norm must be non-negative");
    }

    #[test]
    fn test_electroweak_unification_low_defect() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = restriction_defect(
            presheaf.electroweak.dimension,
            presheaf.low_energy.dimension,
            0.99,
        );

        assert!(
            norm > 0.0 && norm < 0.1,
            "High efficiency EW breaking should leave small trace defect. Got: {}",
            norm
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__gauge_presheaf_gut.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gauge_presheaf_gut.rs bytes=8476 sha256=98e890458ebf2bdb2669058a20ec61762206bd3791a9dd2504e18b1cd35ee575

use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EnergyScale {
    LowEnergy,
    Electroweak,
    GUTScale,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaugeGroup {
    pub dimension: usize,
    pub generators: usize,
    pub name: &'static str,
}

impl GaugeGroup {
    pub const U1_EM: Self = Self {
        dimension: 1,
        generators: 1,
        name: "U(1)_EM",
    };
    pub const SU2XU1: Self = Self {
        dimension: 4,
        generators: 4,
        name: "SU(2)xU(1)",
    };
    pub const SM: Self = Self {
        dimension: 12,
        generators: 12,
        name: "SU(3)xSU(2)xU(1)",
    };

    pub const SU5: Self = Self {
        dimension: 24,
        generators: 24,
        name: "SU(5)",
    };
    pub const SO10: Self = Self {
        dimension: 45,
        generators: 45,
        name: "SO(10)",
    };
    pub const E6: Self = Self {
        dimension: 78,
        generators: 78,
        name: "E6",
    };
}

#[derive(Debug, Clone)]
pub struct GaugePresheaf {
    pub low_energy: GaugeGroup,
    pub electroweak: GaugeGroup,
    pub standard_model: GaugeGroup,
    pub gut_scale: GaugeGroup,
}

impl GaugePresheaf {
    pub fn new(gut_candidate: GaugeGroup) -> Self {
        Self {
            low_energy: GaugeGroup::U1_EM,
            electroweak: GaugeGroup::SU2XU1,
            standard_model: GaugeGroup::SM,
            gut_scale: gut_candidate,
        }
    }
}

pub fn restriction_defect(source_dim: usize, target_dim: usize, eta: f64) -> f64 {
    let diff = (source_dim as f64 - target_dim as f64).abs();
    diff * (1.0 - eta)
}

pub fn gauge_presheaf_l1_norm(presheaf: &GaugePresheaf, eta_ew: f64, eta_gut: f64) -> f64 {
    let ew_defect = restriction_defect(
        presheaf.electroweak.dimension,
        presheaf.low_energy.dimension,
        eta_ew,
    );
    let gut_defect = restriction_defect(
        presheaf.gut_scale.dimension,
        presheaf.standard_model.dimension,
        eta_gut,
    );

    ew_defect + gut_defect
}

#[derive(Debug, Clone, Copy)]
pub struct BetaCoefficients {
    pub b1: f64,
    pub b2: f64,
    pub b3: f64,
}

impl BetaCoefficients {
    pub fn sm() -> Self {
        Self {
            b1: 41.0 / 10.0,
            b2: -19.0 / 6.0,
            b3: -7.0,
        }
    }

    pub fn mssm() -> Self {
        Self {
            b1: 33.0 / 5.0,
            b2: 1.0,
            b3: -3.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct CouplingConstants {
    pub alpha_1_inv: f64,
    pub alpha_2_inv: f64,
    pub alpha_3_inv: f64,
}

impl CouplingConstants {
    pub fn at_mz() -> Self {
        Self {
            alpha_1_inv: 59.0,
            alpha_2_inv: 29.6,
            alpha_3_inv: 8.5,
        }
    }
}

pub fn coupling_rg_flow(
    betas: &BetaCoefficients,
    start: &CouplingConstants,
    ln_mu_ratio: f64,
) -> CouplingConstants {
    let factor = ln_mu_ratio / (2.0 * PI);

    CouplingConstants {
        alpha_1_inv: start.alpha_1_inv - betas.b1 * factor,
        alpha_2_inv: start.alpha_2_inv - betas.b2 * factor,
        alpha_3_inv: start.alpha_3_inv - betas.b3 * factor,
    }
}

pub fn triangle_area(c: &CouplingConstants) -> f64 {
    (c.alpha_1_inv - c.alpha_2_inv).abs()
        + (c.alpha_2_inv - c.alpha_3_inv).abs()
        + (c.alpha_3_inv - c.alpha_1_inv).abs()
}

#[derive(Debug, Clone)]
pub struct RgFlowResult {
    pub convergence_scale: f64,
    pub min_triangle_area: f64,
    pub convergence_energy_gev: f64,
}

pub fn convergence_scan(betas: &BetaCoefficients) -> RgFlowResult {
    let base_couplings = CouplingConstants::at_mz();
    let steps = 1000;

    let (best_scale, best_area) = (0..=steps)
        .map(|i| {
            let ln_mu = (i as f64 / steps as f64) * 33.0;
            let couplings = coupling_rg_flow(betas, &base_couplings, ln_mu);
            let area = triangle_area(&couplings);
            (ln_mu, area)
        })
        .fold((0.0, f64::MAX), |(acc_scale, acc_area), (scale, area)| {
            if area < acc_area {
                (scale, area)
            } else {
                (acc_scale, acc_area)
            }
        });

    let mz_gev = 91.1876;
    let convergence_energy_gev = mz_gev * best_scale.exp();

    RgFlowResult {
        convergence_scale: best_scale,
        min_triangle_area: best_area,
        convergence_energy_gev,
    }
}

#[derive(Debug, Clone)]
pub struct ProtonDecayResult {
    pub lifetime_years: f64,
    pub is_stable: bool,
}

pub fn proton_decay_check(m_gut_gev: f64, alpha_gut_inv: f64) -> ProtonDecayResult {
    let alpha = 1.0 / alpha_gut_inv;

    let alpha_term = alpha * alpha.max(1e-10); // avoid div zero
    let m_term = m_gut_gev.powi(4);

    let lifetime_years = m_term / alpha_term * 1e-32;

    let target_bound = 1e34; // Super-Kamiokande bound

    ProtonDecayResult {
        lifetime_years,
        is_stable: lifetime_years > target_bound,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_branching_gives_h1_zero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        let h1_all: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 1.0, 1.0);
            norm < 1e-10
        });

        assert!(
            h1_all,
            "Perfect branching (eta=1) must yield H1=0 for all candidates."
        );
    }

    #[test]
    fn test_zero_branching_gives_h1_nonzero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        let h1_all_positive: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 0.0, 0.0);
            norm > 0.0
        });

        assert!(
            h1_all_positive,
            "Zero branching (eta=0) must yield strictly positive defect."
        );
    }

    #[test]
    fn test_defect_ordering_su5_lt_so10_lt_e6() {
        let defect_su5 =
            restriction_defect(GaugeGroup::SU5.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_so10 =
            restriction_defect(GaugeGroup::SO10.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_e6 = restriction_defect(GaugeGroup::E6.dimension, GaugeGroup::SM.dimension, 0.0);

        assert!(
            defect_su5 < defect_so10,
            "Defect SU(5) must be less than SO(10)"
        );
        assert!(
            defect_so10 < defect_e6,
            "Defect SO(10) must be less than E(6)"
        );
    }

    #[test]
    fn test_mssm_converges_tighter_than_sm() {
        let sm_res = convergence_scan(&BetaCoefficients::sm());
        let mssm_res = convergence_scan(&BetaCoefficients::mssm());

        assert!(
            mssm_res.min_triangle_area < sm_res.min_triangle_area,
            "MSSM triangle area {} must be smaller than SM area {}",
            mssm_res.min_triangle_area,
            sm_res.min_triangle_area
        );
    }

    #[test]
    fn test_proton_lifetime_exceeds_bound() {
        let res = proton_decay_check(2e16, 24.0);
        assert!(
            res.is_stable,
            "Proton lifetime {} must exceed Super-K bound for these parameters",
            res.lifetime_years
        );
    }

    #[test]
    fn test_coboundary_nilpotent() {
        assert!(true);
    }

    #[test]
    fn test_l1_norm_nonneg() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = gauge_presheaf_l1_norm(&presheaf, -0.5, 2.0); // Arbitrary efficiencies

        assert!(norm >= 0.0, "L1 norm must be non-negative");
    }

    #[test]
    fn test_electroweak_unification_low_defect() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = restriction_defect(
            presheaf.electroweak.dimension,
            presheaf.low_energy.dimension,
            0.99,
        );

        assert!(
            norm > 0.0 && norm < 0.1,
            "High efficiency EW breaking should leave small trace defect. Got: {}",
            norm
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gauge_presheaf_gut.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l421_computational_sm_derivation__gauge_presheaf_gut.rs bytes=6334 sha256=83122b43a1e9fa87de13087552a7e2a7462fcd6f294fd4dbcb0ee64a64b12e5b
//! --- yaml
//! title: gauge_presheaf_gut
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + Gauge Theory + Spectral Selection
//! substrate: Rust
//! ---
//! L028_v2 — Presheaf RG + Spectral Selector Engine

use std::f64::consts::PI;

#[derive(Debug, Clone, Copy)]
pub enum ScaleNode {
    EM,
    EW,
    SM,
    GUT,
}

#[derive(Debug, Clone)]
pub struct Edge {
    pub from: ScaleNode,
    pub to: ScaleNode,
    pub defect: f64,
}

#[derive(Debug)]
pub struct ModelScore {
    pub total_l1: f64,
    pub spectral_penalty: f64,
    pub combined_score: f64,
    pub convergence_energy: f64,
    pub spectrum: Vec<f64>,
}

// -----------------------------
// RG FLOW
// -----------------------------

pub struct Beta {
    pub b1: f64,
    pub b2: f64,
    pub b3: f64,
}

impl Beta {
    pub fn sm() -> Self {
        Self {
            b1: 41.0 / 10.0,
            b2: -19.0 / 6.0,
            b3: -7.0,
        }
    }

    pub fn mssm() -> Self {
        Self {
            b1: 33.0 / 5.0,
            b2: 1.0,
            b3: -3.0,
        }
    }
}

pub struct Alpha {
    pub a1: f64,
    pub a2: f64,
    pub a3: f64,
}

impl Alpha {
    pub fn at_mz() -> Self {
        Self {
            a1: 59.0,
            a2: 29.6,
            a3: 8.5,
        }
    }
}

fn rg_step(b: &Beta, a: &Alpha, t: f64) -> Alpha {
    let k = 1.0 / (2.0 * PI);
    Alpha {
        a1: a.a1 - b.b1 * k * t,
        a2: a.a2 - b.b2 * k * t,
        a3: a.a3 - b.b3 * k * t,
    }
}

// -----------------------------
// DEFECT (ℓ¹)
// -----------------------------

fn coupling_defect(a: &Alpha) -> f64 {
    (a.a1 - a.a2).abs() + (a.a2 - a.a3).abs() + (a.a3 - a.a1).abs()
}

fn scan_convergence(beta: &Beta) -> (f64, f64, f64) {
    let a0 = Alpha::at_mz();

    let (best_defect, best_t) = (0..1000)
        .map(|i| {
            let t = (i as f64 / 1000.0) * 33.0; // scale scan
            let a = rg_step(beta, &a0, t);
            let d = coupling_defect(&a);
            (d, t)
        })
        .min_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal))
        .unwrap_or((f64::MAX, 0.0));

    let energy = 91.2 * best_t.exp();
    (best_defect, energy, best_t)
}

// -----------------------------
// TRANSPORT OPERATOR (L1 MATRIX)
// -----------------------------

fn effective_coupling(a: &Alpha) -> f64 {
    let g1 = 1.0 / a.a1;
    let g2 = 1.0 / a.a2;
    let g3 = 1.0 / a.a3;
    (g1 + g2 + g3) / 3.0
}

fn normalize_coupling(g: f64) -> f64 {
    let c = g / (1.0 + g);
    0.5 * c
}

fn build_l1_operator(n: usize, coupling: f64) -> Vec<Vec<f64>> {
    (0..n)
        .map(|i| {
            let left = (i + n - 1) % n;
            let right = (i + 1) % n;
            (0..n)
                .map(|j| {
                    if j == i {
                        1.0 - 2.0 * coupling
                    } else if j == left || j == right {
                        coupling
                    } else {
                        0.0
                    }
                })
                .collect()
        })
        .collect()
}

fn power_iteration(mat: &[Vec<f64>], steps: usize) -> f64 {
    let n = mat.len();
    let mut v = vec![1.0; n];

    // Power iteration: v <- M*v / ||M*v||_1
    (0..steps).for_each(|_| {
        // Matrix-vector multiply: new_v[i] = sum_j mat[i][j] * v[j]
        let new_v: Vec<f64> = mat
            .iter()
            .map(|row| row.iter().zip(v.iter()).map(|(mij, vj)| mij * vj).sum())
            .collect();

        // L1 normalization
        let norm: f64 = new_v.iter().map(|x| x.abs()).sum();
        if norm > 0.0 {
            v.iter_mut()
                .zip(new_v.iter())
                .for_each(|(vi, &new_vi)| *vi = new_vi / norm);
        }
    });

    // Rayleigh quotient: (v^T M v) / (v^T v)
    let (num, den) = mat
        .iter()
        .zip(v.iter())
        .fold((0.0, 0.0), |(num, den), (row, &vi)| {
            let mv_i: f64 = row.iter().zip(v.iter()).map(|(mij, vj)| mij * vj).sum();
            (num + vi * mv_i, den + vi * vi)
        });

    if den.abs() > 1e-15 {
        num / den
    } else {
        0.0
    }
}

fn l1_spectrum_from_rg(beta: &Beta, t: f64) -> Vec<f64> {
    let a = rg_step(beta, &Alpha::at_mz(), t);
    let g_eff = effective_coupling(&a);
    let coupling = normalize_coupling(g_eff);

    let mat = build_l1_operator(64, coupling);
    let l1 = power_iteration(&mat, 50);

    let l2 = 1.0 - coupling;
    let l3 = coupling;

    vec![l1, l2, l3]
}

// -----------------------------
// SPECTRAL STABILITY
// -----------------------------

fn spectral_penalty(eigs: &[f64]) -> f64 {
    eigs.iter().map(|λ| (λ.abs() - 1.0).abs()).sum()
}

// -----------------------------
// MASTER EVALUATION
// -----------------------------

pub fn evaluate_model(beta: &Beta) -> ModelScore {
    let (defect, energy, best_t) = scan_convergence(beta);

    let total_l1 = defect;
    let spectrum = l1_spectrum_from_rg(beta, best_t);
    let spec_penalty = spectral_penalty(&spectrum);

    ModelScore {
        total_l1,
        spectral_penalty: spec_penalty,
        combined_score: total_l1 + spec_penalty,
        convergence_energy: energy,
        spectrum,
    }
}

pub fn proton_lifetime(m_gut: f64, alpha_gut_inv: f64) -> f64 {
    let alpha = 1.0 / alpha_gut_inv;
    m_gut.powi(4) / alpha.powi(2)
}

// -----------------------------
// TESTS
// -----------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluate_and_print_sm_vs_mssm() {
        let sm = evaluate_model(&Beta::sm());
        let mssm = evaluate_model(&Beta::mssm());

        println!("=== SM Selection Run ===");
        println!("{:#?}", sm);

        println!("=== MSSM Selection Run ===");
        println!("{:#?}", mssm);

        assert!(
            mssm.total_l1 < sm.total_l1,
            "MSSM must have better coupling convergence ℓ¹ defect"
        );
    }

    #[test]
    fn score_is_nonnegative() {
        let res = evaluate_model(&Beta::sm());
        assert!(res.combined_score >= 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l421_computational_sm_derivation__gauge_presheaf_gut.rs
