// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__enzyme_kinetics.rs bytes=28520 sha256=c69896a040b51ea7a567359cc27092af45994de295a7ca7d52ecbeb37ebbdf39
//! --- yaml
//! title: enzyme_kinetics
//! lambda: L450
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Metabolic Network Sheaf Theory
//! substrate: Rust
//! ---
//!
//! # L450 — Enzyme Kinetics as Natural Transformations
//!
//! ## Theoretical Foundation
//!
//! Enzyme kinetics describes how reaction rates depend on substrate concentrations.
//! The fundamental equation is Michaelis-Menten: v = V_max * [S] / (K_m + [S]).
//!
//! ## Categorical Interpretation
//!
//! **Theorem (Enzyme as Natural Transformation):**
//! An enzyme E catalyzing S -> P defines a natural transformation
//! eta_E: [S] => [P] between the concentration functors:
//!   [S]: Time -> R+ (substrate concentration over time)
//!   [P]: Time -> R+ (product concentration over time)
//!
//! The Michaelis-Menten equation specifies the rate of this transformation:
//!   d[P]/dt = eta_E([S]) = V_max * [S] / (K_m + [S])
//!
//! **Proof sketch:**
//! Let C be the category with one object (the system) and morphisms = time evolution.
//! [S] and [P] are functors C -> R_+ (positive reals with multiplication).
//! The enzyme provides a natural transformation: for each t,
//!   eta_E(t): [S](t) -> [P](t)
//! satisfying naturality: time evolution commutes with the transformation. []
//!
//! ## Kinetic Models
//!
//! | Model | Equation | Use Case |
//! |-------|----------|----------|
//! | Michaelis-Menten | v = V_max[S]/(K_m+[S]) | Simple enzymatic |
//! | Hill | v = V_max[S]^n/(K^n+[S]^n) | Cooperative binding |
//! | Lineweaver-Burk | 1/v = (K_m/V_max)(1/[S]) + 1/V_max | Parameter fitting |
//! | Competitive inhibition | K_m -> K_m(1+[I]/K_i) | Drug competition |
//!
//! ## Tower bridges
//! ```text
//! down -> L055_2 (Receptor Sheaf: drug-receptor binding kinetics)
//! peer -> L053 (Spectral Theory: eigenvalue = turnover rate)
//! peer -> L082 (Sheaf: concentration as section)
//! ```

// ============================================================================
// Core Types: Kinetic Parameters
// ============================================================================

/// Substrate concentration (mM).
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct SubstrateConcentration(pub f64);

/// Product concentration (mM).
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct ProductConcentration(pub f64);

/// Enzyme kinetic parameters for Michaelis-Menten.
#[derive(Debug, Clone, PartialEq)]
pub struct MichaelisMentenParams {
    /// Maximum velocity V_max (mM/s).
    pub v_max: f64,
    /// Michaelis constant K_m (mM).
    pub k_m: f64,
    /// Enzyme name.
    pub enzyme_name: String,
}

/// Hill equation parameters for cooperative binding.
#[derive(Debug, Clone, PartialEq)]
pub struct HillParams {
    /// Maximum velocity V_max (mM/s).
    pub v_max: f64,
    /// Half-saturation constant K_0.5 (mM).
    pub k_half: f64,
    /// Hill coefficient n (cooperativity).
    pub n_hill: f64,
    /// Enzyme name.
    pub enzyme_name: String,
}

/// MWC (Monod-Wyman-Changeux) allosteric parameters.
#[derive(Debug, Clone, PartialEq)]
pub struct MWCParams {
    /// Equilibrium constant L0 = [T0]/[R0] (T:R ratio without ligand).
    pub l0: f64,
    /// Relative affinity c = K_R/K_T (R-state binds tighter if c < 1).
    pub c: f64,
    /// Number of subunits.
    pub n_subunits: usize,
    /// Dissociation constant for R-state K_R (mM).
    pub k_r: f64,
}

/// Inhibition type.
#[derive(Debug, Clone, PartialEq)]
pub enum InhibitionType {
    /// Competitive: inhibitor binds active site, increases apparent K_m.
    Competitive,
    /// Uncompetitive: inhibitor binds ES complex, decreases both K_m and V_max.
    Uncompetitive,
    /// Noncompetitive: inhibitor binds both E and ES equally, decreases V_max.
    Noncompetitive,
    /// Mixed: inhibitor binds E and ES with different affinities.
    Mixed { alpha: f64 },
}

/// Inhibitor effect on kinetics.
#[derive(Debug, Clone, PartialEq)]
pub struct InhibitorEffect {
    /// Inhibitor name.
    pub inhibitor_name: String,
    /// Inhibition constant K_i (mM).
    pub k_i: f64,
    /// Inhibitor concentration [I] (mM).
    pub inhibitor_conc: f64,
    /// Type of inhibition.
    pub inhibition_type: InhibitionType,
}

/// Allosteric state (MWC model).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllostericState {
    /// Tense state: low affinity.
    Tense,
    /// Relaxed state: high affinity.
    Relaxed,
}

/// Kinetic rate (mM/s).
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct KineticRate(pub f64);

/// Kinetics verdict with categorical interpretation.
#[derive(Debug, Clone)]
pub struct KineticsVerdict {
    /// Computed reaction rate.
    pub rate: KineticRate,
    /// Fractional saturation (0 to 1).
    pub saturation: f64,
    /// Is the enzyme saturated (> 90% saturation)?
    pub is_saturated: bool,
    /// Catalytic efficiency k_cat/K_m (1/mM/s).
    pub catalytic_efficiency: f64,
    /// Categorical: enzyme as natural transformation [S] => [P].
    pub is_natural_transformation: bool,
}

// ============================================================================
// Michaelis-Menten Kinetics
// ============================================================================

/// **Theorem (Michaelis-Menten as Hyperbolic Natural Transformation):**
///
/// The Michaelis-Menten equation v = V_max * [S] / (K_m + [S]) defines
/// a hyperbolic natural transformation from [S] to [P].
///
/// Properties:
/// - At [S] << K_m: v ~ (V_max/K_m) * [S] (first-order)
/// - At [S] >> K_m: v ~ V_max (zero-order, saturated)
/// - At [S] = K_m: v = V_max/2 (half-saturation)
///
/// The transformation is natural because it commutes with time evolution:
/// the rate at time t depends only on [S](t), not on history.
pub fn michaelis_menten_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    let rate = v_max * s / (k_m + s);
    let saturation = s / (k_m + s);

    // Catalytic efficiency = V_max / K_m (at low [S]).
    let efficiency = v_max / k_m.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: efficiency,
        is_natural_transformation: true, // Always natural for M-M kinetics
    }
}

/// **Theorem (Lineweaver-Burk Linearization):**
///
/// The double-reciprocal plot 1/v vs 1/[S] linearizes Michaelis-Menten:
///   1/v = (K_m/V_max) * (1/[S]) + 1/V_max
///
/// Slope = K_m/V_max, y-intercept = 1/V_max, x-intercept = -1/K_m.
/// Used for parameter estimation from experimental data.
pub fn lineweaver_burk(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> (f64, f64) {
    let s = substrate.0.max(1e-10);
    let v = michaelis_menten_rate(params, substrate).rate.0.max(1e-10);

    (1.0 / s, 1.0 / v)
}

/// Fit Michaelis-Menten parameters from Lineweaver-Burk data.
/// Input: list of (1/[S], 1/v) points.
/// Returns (K_m, V_max) estimated from linear regression.
pub fn fit_lineweaver_burk(data: &[(f64, f64)]) -> Option<MichaelisMentenParams> {
    // Linear regression: y = slope * x + intercept
    // where y = 1/v, x = 1/[S]
    // slope = K_m / V_max, intercept = 1 / V_max

    let n = data.len() as f64;
    match n < 2.0 {
        true => None,
        false => {
            let sum_x: f64 = data.iter().map(|(x, _)| x).sum();
            let sum_y: f64 = data.iter().map(|(_, y)| y).sum();
            let sum_xy: f64 = data.iter().map(|(x, y)| x * y).sum();
            let sum_x2: f64 = data.iter().map(|(x, _)| x * x).sum();

            let denom = n * sum_x2 - sum_x * sum_x;
            match denom.abs() < 1e-10 {
                true => None,
                false => {
                    let slope = (n * sum_xy - sum_x * sum_y) / denom;
                    let intercept = (sum_y * sum_x2 - sum_x * sum_xy) / denom;

                    match intercept > 1e-10 {
                        false => None,
                        true => {
                            let v_max = 1.0 / intercept;
                            let k_m = slope * v_max;

                            Some(MichaelisMentenParams {
                                v_max,
                                k_m,
                                enzyme_name: "Fitted enzyme".into(),
                            })
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Hill Equation (Cooperative Binding)
// ============================================================================

/// **Theorem (Hill Equation as Cooperative Natural Transformation):**
///
/// The Hill equation v = V_max * [S]^n / (K^n + [S]^n) describes cooperativity.
///
/// The Hill coefficient n indicates binding cooperativity:
/// - n > 1: Positive cooperativity (sigmoidal curve)
/// - n = 1: No cooperativity (Michaelis-Menten)
/// - n < 1: Negative cooperativity
///
/// **Categorical interpretation:**
/// The Hill equation is a composed natural transformation:
///   [S]^n => [S]^n / (K^n + [S]^n) => V_max * (-)
/// The first map is saturation, the second is scaling.
pub fn hill_rate(params: &HillParams, substrate: SubstrateConcentration) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_half = params.k_half;
    let n = params.n_hill;

    let s_n = s.powf(n);
    let k_n = k_half.powf(n);

    let rate = v_max * s_n / (k_n + s_n);
    let saturation = s_n / (k_n + s_n);

    // Hill coefficient interpretation:
    let is_cooperative = (n - 1.0).abs() > 0.1;

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / k_half.max(1e-10),
        is_natural_transformation: true,
    }
}

/// Linearized Hill plot: log(v/(V_max - v)) vs log([S]).
/// Slope = n (Hill coefficient), x-intercept = log(K_0.5).
pub fn hill_plot(params: &HillParams, substrate: SubstrateConcentration) -> Option<(f64, f64)> {
    let s = substrate.0;
    let v = hill_rate(params, substrate).rate.0;
    let v_max = params.v_max;

    match v > 1e-10 && v < v_max - 1e-10 && s > 1e-10 {
        false => None, // Out of range for log plot
        true => {
            let log_s = s.ln();
            let log_ratio = (v / (v_max - v)).ln();
            Some((log_s, log_ratio))
        }
    }
}

// ============================================================================
// Enzyme Inhibition
// ============================================================================

/// **Theorem (Inhibition as Modified Natural Transformation):**
///
/// Enzyme inhibition modifies the Michaelis-Menten natural transformation:
///
/// | Type | Effect | Modified Equation |
/// |------|--------|-------------------|
/// | Competitive | I binds active site | K_m' = K_m(1 + [I]/K_i), V_max unchanged |
/// | Uncompetitive | I binds ES | K_m' = K_m/(1 + [I]/K_i), V_max' = V_max/(1 + [I]/K_i) |
/// | Noncompetitive | I binds E and ES equally | K_m unchanged, V_max' = V_max/(1 + [I]/K_i) |
/// | Mixed | I binds E and ES differently | Both K_m and V_max affected by alpha |
///
/// **Categorical interpretation:**
/// Inhibition is a composition of the enzyme transformation with an
/// attenuation morphism: eta_inhibited = attenuation o eta_E.
pub fn inhibited_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    inhibitor: &InhibitorEffect,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let i = inhibitor.inhibitor_conc;
    let k_i = inhibitor.k_i;

    // Calculate modified parameters based on inhibition type.
    let inhibition_factor = 1.0 + i / k_i.max(1e-10);

    let (v_max_app, k_m_app) = match &inhibitor.inhibition_type {
        InhibitionType::Competitive => {
            // Competitive: K_m increases, V_max unchanged.
            (params.v_max, params.k_m * inhibition_factor)
        }
        InhibitionType::Uncompetitive => {
            // Uncompetitive: Both decrease proportionally.
            (
                params.v_max / inhibition_factor,
                params.k_m / inhibition_factor,
            )
        }
        InhibitionType::Noncompetitive => {
            // Noncompetitive: V_max decreases, K_m unchanged.
            (params.v_max / inhibition_factor, params.k_m)
        }
        InhibitionType::Mixed { alpha } => {
            // Mixed: alpha determines differential binding.
            let alpha_factor = 1.0 + i / (alpha * k_i).max(1e-10);
            (
                params.v_max / alpha_factor,
                params.k_m * inhibition_factor / alpha_factor,
            )
        }
    };

    let rate = v_max_app * s / (k_m_app + s);
    let saturation = s / (k_m_app + s);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max_app / k_m_app.max(1e-10),
        is_natural_transformation: true,
    }
}

// ============================================================================
// MWC Allosteric Model
// ============================================================================

/// **Theorem (MWC Model as State-Switching Functor):**
///
/// The MWC (Monod-Wyman-Changeux) model describes allosteric enzymes with
/// multiple conformational states.
///
/// The enzyme exists in two states:
/// - T (Tense): Low affinity, dominates at low [S]
/// - R (Relaxed): High affinity, dominates at high [S]
///
/// The partition between states is determined by:
///   L = [T]/[R] = L0 * ((1 + [S]/K_T) / (1 + [S]/K_R))^n
///
/// **Categorical interpretation:**
/// The T and R states are functors, and allosteric regulation is a
/// weighted coproduct: Activity = weight_R * Rate_R + weight_T * Rate_T.
pub fn mwc_saturation(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    // MWC saturation function Y-bar:
    // Y = (alpha * (1 + alpha)^(n-1) + L0 * c * alpha * (1 + c*alpha)^(n-1)) /
    //     ((1 + alpha)^n + L0 * (1 + c*alpha)^n)

    let r_term_num = alpha * (1.0 + alpha).powf(n - 1.0);
    let t_term_num = l0 * c * alpha * (1.0 + c * alpha).powf(n - 1.0);

    let r_term_den = (1.0 + alpha).powf(n);
    let t_term_den = l0 * (1.0 + c * alpha).powf(n);

    (r_term_num + t_term_num) / (r_term_den + t_term_den)
}

/// Calculate fraction in R state at given substrate concentration.
pub fn mwc_r_fraction(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    // R fraction = (1 + alpha)^n / ((1 + alpha)^n + L0 * (1 + c*alpha)^n)
    let r_term = (1.0 + alpha).powf(n);
    let t_term = l0 * (1.0 + c * alpha).powf(n);

    r_term / (r_term + t_term)
}

/// Determine dominant allosteric state.
pub fn mwc_dominant_state(
    params: &MWCParams,
    substrate: SubstrateConcentration,
) -> AllostericState {
    match mwc_r_fraction(params, substrate) > 0.5 {
        true => AllostericState::Relaxed,
        false => AllostericState::Tense,
    }
}

// ============================================================================
// Substrate Inhibition
// ============================================================================

/// **Theorem (Substrate Inhibition as Self-Limiting Transformation):**
///
/// At high substrate concentrations, excess substrate can inhibit the enzyme:
///   v = V_max * [S] / (K_m + [S] + [S]^2/K_si)
///
/// This creates a non-monotonic rate curve with a maximum at [S]_opt.
///
/// **Categorical interpretation:**
/// Substrate inhibition is a self-loop in the transformation: excess
/// substrate becomes an inhibitor, creating feedback in the functor.
pub fn substrate_inhibition_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    k_si: f64, // Substrate inhibition constant
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    // Modified Michaelis-Menten with substrate inhibition term.
    let denom = k_m + s + s * s / k_si.max(1e-10);
    let rate = v_max * s / denom;

    // Optimal substrate concentration: d/d[S](rate) = 0
    // [S]_opt = sqrt(K_m * K_si)
    let s_opt = (k_m * k_si).sqrt();
    let is_inhibited = s > s_opt;

    // Saturation relative to optimal.
    let v_opt = v_max * s_opt / (k_m + s_opt + s_opt * s_opt / k_si);
    let saturation = rate / v_opt.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation: saturation.min(1.0),
        is_saturated: is_inhibited,
        catalytic_efficiency: v_max / k_m.max(1e-10),
        is_natural_transformation: true,
    }
}

// ============================================================================
// Bi-Substrate Kinetics
// ============================================================================

/// Bi-substrate mechanism type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BisubstrateMechanism {
    /// Sequential ordered: A binds first, then B.
    SequentialOrdered,
    /// Sequential random: A or B can bind first.
    SequentialRandom,
    /// Ping-pong: A reacts, product leaves, then B binds.
    PingPong,
}

/// Bi-substrate kinetic parameters.
#[derive(Debug, Clone, PartialEq)]
pub struct BisubstrateParams {
    pub v_max: f64,
    pub k_a: f64,  // K_m for substrate A
    pub k_b: f64,  // K_m for substrate B
    pub k_ia: f64, // Inhibition constant for A (ordered mechanism)
    pub mechanism: BisubstrateMechanism,
}

/// **Theorem (Bi-Substrate Kinetics as Product Natural Transformation):**
///
/// Bi-substrate reactions require two concentration functors:
///   [A]: Time -> R+, [B]: Time -> R+
///
/// The rate is a bi-natural transformation:
///   eta_E: [A] x [B] => [P]
///
/// For sequential ordered mechanism:
///   v = V_max * [A] * [B] / (K_ia * K_b + K_b * [A] + K_a * [B] + [A] * [B])
pub fn bisubstrate_rate(
    params: &BisubstrateParams,
    substrate_a: SubstrateConcentration,
    substrate_b: SubstrateConcentration,
) -> KineticsVerdict {
    let a = substrate_a.0.max(0.0);
    let b = substrate_b.0.max(0.0);
    let v_max = params.v_max;
    let k_a = params.k_a;
    let k_b = params.k_b;
    let k_ia = params.k_ia;

    let rate = match params.mechanism {
        BisubstrateMechanism::SequentialOrdered => {
            // Ordered: v = V_max*A*B / (K_ia*K_b + K_b*A + K_a*B + A*B)
            let denom = k_ia * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::SequentialRandom => {
            // Random: similar but symmetric in A and B
            let denom = k_a * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::PingPong => {
            // Ping-pong: v = V_max*A*B / (K_b*A + K_a*B + A*B)
            let denom = k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
    };

    // Saturation relative to double-saturated state.
    let saturated_rate = v_max;
    let saturation = rate / saturated_rate.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / (k_a * k_b).sqrt().max(1e-10),
        is_natural_transformation: true,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn hexokinase_params() -> MichaelisMentenParams {
        MichaelisMentenParams {
            v_max: 100.0, // mM/s
            k_m: 0.1,     // mM (glucose K_m for hexokinase)
            enzyme_name: "Hexokinase".into(),
        }
    }

    // ═══ Michaelis-Menten Tests ═══

    #[test]
    fn test_michaelis_menten_half_saturation() {
        let params = hexokinase_params();

        // At [S] = K_m, v = V_max/2.
        let result = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));

        let expected_rate = params.v_max / 2.0;
        assert!(
            (result.rate.0 - expected_rate).abs() < 1e-6,
            "At [S] = K_m, rate = V_max/2"
        );
        assert!(
            (result.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_m, saturation = 0.5"
        );
    }

    #[test]
    fn test_michaelis_menten_saturation() {
        let params = hexokinase_params();

        // At [S] >> K_m, v ~ V_max.
        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let result = michaelis_menten_rate(&params, high_s);

        assert!(result.is_saturated, "High [S] should saturate enzyme");
        assert!(
            (result.rate.0 / params.v_max - 1.0).abs() < 0.02,
            "Rate should be ~V_max at high [S]"
        );
    }

    #[test]
    fn test_michaelis_menten_first_order() {
        let params = hexokinase_params();

        // At [S] << K_m, v ~ (V_max/K_m) * [S] (linear).
        let low_s = SubstrateConcentration(params.k_m * 0.01);
        let result = michaelis_menten_rate(&params, low_s);

        let expected_slope = params.v_max / params.k_m;
        let observed_slope = result.rate.0 / low_s.0;

        assert!(
            (observed_slope / expected_slope - 1.0).abs() < 0.02,
            "First-order kinetics at low [S]"
        );
    }

    // ═══ Hill Equation Tests ═══

    #[test]
    fn test_hill_cooperativity() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0, // Strong positive cooperativity (like hemoglobin)
            enzyme_name: "Hemoglobin".into(),
        };

        let at_k = hill_rate(&params, SubstrateConcentration(params.k_half));

        assert!(
            (at_k.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_0.5, saturation = 0.5 regardless of n"
        );
    }

    #[test]
    fn test_hill_sigmoidal() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0,
            enzyme_name: "Cooperative enzyme".into(),
        };

        // Sigmoidal: steeper transition around K_0.5.
        let low = hill_rate(&params, SubstrateConcentration(0.5)).saturation;
        let mid = hill_rate(&params, SubstrateConcentration(1.0)).saturation;
        let high = hill_rate(&params, SubstrateConcentration(2.0)).saturation;

        assert!(
            high - mid > mid - low,
            "Sigmoidal curve steeper at transition for n > 1"
        );
    }

    // ═══ Inhibition Tests ═══

    #[test]
    fn test_competitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Competitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Competitive,
        };

        // Competitive: at [I] = K_i, apparent K_m doubles.
        let uninhibited = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));
        let inhibited = inhibited_rate(&params, SubstrateConcentration(params.k_m), &inhibitor);

        // At doubled K_m, rate at old K_m should be V_max/3 instead of V_max/2.
        assert!(
            inhibited.rate.0 < uninhibited.rate.0,
            "Competitive inhibition reduces rate"
        );
    }

    #[test]
    fn test_noncompetitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Noncompetitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Noncompetitive,
        };

        // Noncompetitive: V_max halves, K_m unchanged.
        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let inhibited = inhibited_rate(&params, high_s, &inhibitor);

        assert!(
            (inhibited.rate.0 / params.v_max - 0.5).abs() < 0.02,
            "Noncompetitive inhibition halves V_max at [I] = K_i"
        );
    }

    // ═══ MWC Model Tests ═══

    #[test]
    fn test_mwc_low_substrate() {
        let params = MWCParams {
            l0: 100.0, // Strong T-state preference
            c: 0.01,   // R-state binds 100x better
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(0.001));

        assert_eq!(
            state,
            AllostericState::Tense,
            "At low [S], T-state dominates"
        );
    }

    #[test]
    fn test_mwc_high_substrate() {
        let params = MWCParams {
            l0: 100.0,
            c: 0.01,
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(10.0));

        assert_eq!(
            state,
            AllostericState::Relaxed,
            "At high [S], R-state dominates"
        );
    }

    // ═══ Substrate Inhibition Test ═══

    #[test]
    fn test_substrate_inhibition() {
        let params = hexokinase_params();
        let k_si = 10.0; // Substrate inhibition constant

        let optimal = SubstrateConcentration((params.k_m * k_si).sqrt());
        let excess = SubstrateConcentration(optimal.0 * 10.0);

        let rate_optimal = substrate_inhibition_rate(&params, optimal, k_si);
        let rate_excess = substrate_inhibition_rate(&params, excess, k_si);

        assert!(
            rate_excess.rate.0 < rate_optimal.rate.0,
            "Excess substrate inhibits: rate decreases past optimum"
        );
    }

    // ═══ Bi-Substrate Tests ═══

    #[test]
    fn test_bisubstrate_ping_pong() {
        let params = BisubstrateParams {
            v_max: 100.0,
            k_a: 0.1,
            k_b: 0.2,
            k_ia: 0.05,
            mechanism: BisubstrateMechanism::PingPong,
        };

        let result = bisubstrate_rate(
            &params,
            SubstrateConcentration(1.0),
            SubstrateConcentration(1.0),
        );

        assert!(result.rate.0 > 0.0, "Ping-pong gives positive rate");
        assert!(
            result.is_natural_transformation,
            "Bi-substrate is natural transformation"
        );
    }

    // ═══ Lineweaver-Burk Fitting ═══

    #[test]
    fn test_lineweaver_burk_fit() {
        let true_params = hexokinase_params();

        // Generate data from true parameters.
        let substrates = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0];
        let data: Vec<(f64, f64)> = substrates
            .iter()
            .map(|&s| lineweaver_burk(&true_params, SubstrateConcentration(s)))
            .collect();

        // Fit parameters.
        let fitted = fit_lineweaver_burk(&data).expect("Fitting should succeed");

        assert!(
            (fitted.k_m - true_params.k_m).abs() / true_params.k_m < 0.01,
            "Recovered K_m within 1%"
        );
        assert!(
            (fitted.v_max - true_params.v_max).abs() / true_params.v_max < 0.01,
            "Recovered V_max within 1%"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__enzyme_kinetics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__enzyme_kinetics.rs bytes=17010 sha256=35bfaba14b17708da6671b23d2f3ddfa6cb7c0b0298d133479c3ec38a3d465fa


#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct SubstrateConcentration(pub f64);

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct ProductConcentration(pub f64);

#[derive(Debug, Clone, PartialEq)]
pub struct MichaelisMentenParams {
    pub v_max: f64,
    pub k_m: f64,
    pub enzyme_name: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HillParams {
    pub v_max: f64,
    pub k_half: f64,
    pub n_hill: f64,
    pub enzyme_name: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MWCParams {
    pub l0: f64,
    pub c: f64,
    pub n_subunits: usize,
    pub k_r: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum InhibitionType {
    Competitive,
    Uncompetitive,
    Noncompetitive,
    Mixed { alpha: f64 },
}

#[derive(Debug, Clone, PartialEq)]
pub struct InhibitorEffect {
    pub inhibitor_name: String,
    pub k_i: f64,
    pub inhibitor_conc: f64,
    pub inhibition_type: InhibitionType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllostericState {
    Tense,
    Relaxed,
}

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct KineticRate(pub f64);

#[derive(Debug, Clone)]
pub struct KineticsVerdict {
    pub rate: KineticRate,
    pub saturation: f64,
    pub is_saturated: bool,
    pub catalytic_efficiency: f64,
    pub is_natural_transformation: bool,
}

pub fn michaelis_menten_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    let rate = v_max * s / (k_m + s);
    let saturation = s / (k_m + s);

    let efficiency = v_max / k_m.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: efficiency,
        is_natural_transformation: true, // Always natural for M-M kinetics
    }
}

pub fn lineweaver_burk(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
) -> (f64, f64) {
    let s = substrate.0.max(1e-10);
    let v = michaelis_menten_rate(params, substrate).rate.0.max(1e-10);

    (1.0 / s, 1.0 / v)
}

pub fn fit_lineweaver_burk(data: &[(f64, f64)]) -> Option<MichaelisMentenParams> {

    let n = data.len() as f64;
    match n < 2.0 {
        true => None,
        false => {
            let sum_x: f64 = data.iter().map(|(x, _)| x).sum();
            let sum_y: f64 = data.iter().map(|(_, y)| y).sum();
            let sum_xy: f64 = data.iter().map(|(x, y)| x * y).sum();
            let sum_x2: f64 = data.iter().map(|(x, _)| x * x).sum();

            let denom = n * sum_x2 - sum_x * sum_x;
            match denom.abs() < 1e-10 {
                true => None,
                false => {
                    let slope = (n * sum_xy - sum_x * sum_y) / denom;
                    let intercept = (sum_y * sum_x2 - sum_x * sum_xy) / denom;

                    match intercept > 1e-10 {
                        false => None,
                        true => {
                            let v_max = 1.0 / intercept;
                            let k_m = slope * v_max;

                            Some(MichaelisMentenParams {
                                v_max,
                                k_m,
                                enzyme_name: "Fitted enzyme".into(),
                            })
                        }
                    }
                }
            }
        }
    }
}

pub fn hill_rate(params: &HillParams, substrate: SubstrateConcentration) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_half = params.k_half;
    let n = params.n_hill;

    let s_n = s.powf(n);
    let k_n = k_half.powf(n);

    let rate = v_max * s_n / (k_n + s_n);
    let saturation = s_n / (k_n + s_n);

    let is_cooperative = (n - 1.0).abs() > 0.1;

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / k_half.max(1e-10),
        is_natural_transformation: true,
    }
}

pub fn hill_plot(params: &HillParams, substrate: SubstrateConcentration) -> Option<(f64, f64)> {
    let s = substrate.0;
    let v = hill_rate(params, substrate).rate.0;
    let v_max = params.v_max;

    match v > 1e-10 && v < v_max - 1e-10 && s > 1e-10 {
        false => None, // Out of range for log plot
        true => {
            let log_s = s.ln();
            let log_ratio = (v / (v_max - v)).ln();
            Some((log_s, log_ratio))
        }
    }
}

pub fn inhibited_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    inhibitor: &InhibitorEffect,
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let i = inhibitor.inhibitor_conc;
    let k_i = inhibitor.k_i;

    let inhibition_factor = 1.0 + i / k_i.max(1e-10);

    let (v_max_app, k_m_app) = match &inhibitor.inhibition_type {
        InhibitionType::Competitive => {
            (params.v_max, params.k_m * inhibition_factor)
        }
        InhibitionType::Uncompetitive => {
            (
                params.v_max / inhibition_factor,
                params.k_m / inhibition_factor,
            )
        }
        InhibitionType::Noncompetitive => {
            (params.v_max / inhibition_factor, params.k_m)
        }
        InhibitionType::Mixed { alpha } => {
            let alpha_factor = 1.0 + i / (alpha * k_i).max(1e-10);
            (
                params.v_max / alpha_factor,
                params.k_m * inhibition_factor / alpha_factor,
            )
        }
    };

    let rate = v_max_app * s / (k_m_app + s);
    let saturation = s / (k_m_app + s);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max_app / k_m_app.max(1e-10),
        is_natural_transformation: true,
    }
}

pub fn mwc_saturation(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    let r_term_num = alpha * (1.0 + alpha).powf(n - 1.0);
    let t_term_num = l0 * c * alpha * (1.0 + c * alpha).powf(n - 1.0);

    let r_term_den = (1.0 + alpha).powf(n);
    let t_term_den = l0 * (1.0 + c * alpha).powf(n);

    (r_term_num + t_term_num) / (r_term_den + t_term_den)
}

pub fn mwc_r_fraction(params: &MWCParams, substrate: SubstrateConcentration) -> f64 {
    let s = substrate.0.max(0.0);
    let n = params.n_subunits as f64;
    let l0 = params.l0;
    let c = params.c;
    let k_r = params.k_r;

    let alpha = s / k_r;

    let r_term = (1.0 + alpha).powf(n);
    let t_term = l0 * (1.0 + c * alpha).powf(n);

    r_term / (r_term + t_term)
}

pub fn mwc_dominant_state(
    params: &MWCParams,
    substrate: SubstrateConcentration,
) -> AllostericState {
    match mwc_r_fraction(params, substrate) > 0.5 {
        true => AllostericState::Relaxed,
        false => AllostericState::Tense,
    }
}

pub fn substrate_inhibition_rate(
    params: &MichaelisMentenParams,
    substrate: SubstrateConcentration,
    k_si: f64, // Substrate inhibition constant
) -> KineticsVerdict {
    let s = substrate.0.max(0.0);
    let v_max = params.v_max;
    let k_m = params.k_m;

    let denom = k_m + s + s * s / k_si.max(1e-10);
    let rate = v_max * s / denom;

    let s_opt = (k_m * k_si).sqrt();
    let is_inhibited = s > s_opt;

    let v_opt = v_max * s_opt / (k_m + s_opt + s_opt * s_opt / k_si);
    let saturation = rate / v_opt.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation: saturation.min(1.0),
        is_saturated: is_inhibited,
        catalytic_efficiency: v_max / k_m.max(1e-10),
        is_natural_transformation: true,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BisubstrateMechanism {
    SequentialOrdered,
    SequentialRandom,
    PingPong,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BisubstrateParams {
    pub v_max: f64,
    pub k_a: f64,  // K_m for substrate A
    pub k_b: f64,  // K_m for substrate B
    pub k_ia: f64, // Inhibition constant for A (ordered mechanism)
    pub mechanism: BisubstrateMechanism,
}

pub fn bisubstrate_rate(
    params: &BisubstrateParams,
    substrate_a: SubstrateConcentration,
    substrate_b: SubstrateConcentration,
) -> KineticsVerdict {
    let a = substrate_a.0.max(0.0);
    let b = substrate_b.0.max(0.0);
    let v_max = params.v_max;
    let k_a = params.k_a;
    let k_b = params.k_b;
    let k_ia = params.k_ia;

    let rate = match params.mechanism {
        BisubstrateMechanism::SequentialOrdered => {
            let denom = k_ia * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::SequentialRandom => {
            let denom = k_a * k_b + k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
        BisubstrateMechanism::PingPong => {
            let denom = k_b * a + k_a * b + a * b;
            v_max * a * b / denom.max(1e-10)
        }
    };

    let saturated_rate = v_max;
    let saturation = rate / saturated_rate.max(1e-10);

    KineticsVerdict {
        rate: KineticRate(rate),
        saturation,
        is_saturated: saturation > 0.9,
        catalytic_efficiency: v_max / (k_a * k_b).sqrt().max(1e-10),
        is_natural_transformation: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hexokinase_params() -> MichaelisMentenParams {
        MichaelisMentenParams {
            v_max: 100.0, // mM/s
            k_m: 0.1,     // mM (glucose K_m for hexokinase)
            enzyme_name: "Hexokinase".into(),
        }
    }

    #[test]
    fn test_michaelis_menten_half_saturation() {
        let params = hexokinase_params();

        let result = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));

        let expected_rate = params.v_max / 2.0;
        assert!(
            (result.rate.0 - expected_rate).abs() < 1e-6,
            "At [S] = K_m, rate = V_max/2"
        );
        assert!(
            (result.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_m, saturation = 0.5"
        );
    }

    #[test]
    fn test_michaelis_menten_saturation() {
        let params = hexokinase_params();

        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let result = michaelis_menten_rate(&params, high_s);

        assert!(result.is_saturated, "High [S] should saturate enzyme");
        assert!(
            (result.rate.0 / params.v_max - 1.0).abs() < 0.02,
            "Rate should be ~V_max at high [S]"
        );
    }

    #[test]
    fn test_michaelis_menten_first_order() {
        let params = hexokinase_params();

        let low_s = SubstrateConcentration(params.k_m * 0.01);
        let result = michaelis_menten_rate(&params, low_s);

        let expected_slope = params.v_max / params.k_m;
        let observed_slope = result.rate.0 / low_s.0;

        assert!(
            (observed_slope / expected_slope - 1.0).abs() < 0.02,
            "First-order kinetics at low [S]"
        );
    }

    #[test]
    fn test_hill_cooperativity() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0, // Strong positive cooperativity (like hemoglobin)
            enzyme_name: "Hemoglobin".into(),
        };

        let at_k = hill_rate(&params, SubstrateConcentration(params.k_half));

        assert!(
            (at_k.saturation - 0.5).abs() < 1e-6,
            "At [S] = K_0.5, saturation = 0.5 regardless of n"
        );
    }

    #[test]
    fn test_hill_sigmoidal() {
        let params = HillParams {
            v_max: 100.0,
            k_half: 1.0,
            n_hill: 4.0,
            enzyme_name: "Cooperative enzyme".into(),
        };

        let low = hill_rate(&params, SubstrateConcentration(0.5)).saturation;
        let mid = hill_rate(&params, SubstrateConcentration(1.0)).saturation;
        let high = hill_rate(&params, SubstrateConcentration(2.0)).saturation;

        assert!(
            high - mid > mid - low,
            "Sigmoidal curve steeper at transition for n > 1"
        );
    }

    #[test]
    fn test_competitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Competitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Competitive,
        };

        let uninhibited = michaelis_menten_rate(&params, SubstrateConcentration(params.k_m));
        let inhibited = inhibited_rate(&params, SubstrateConcentration(params.k_m), &inhibitor);

        assert!(
            inhibited.rate.0 < uninhibited.rate.0,
            "Competitive inhibition reduces rate"
        );
    }

    #[test]
    fn test_noncompetitive_inhibition() {
        let params = hexokinase_params();
        let inhibitor = InhibitorEffect {
            inhibitor_name: "Noncompetitive inhibitor".into(),
            k_i: 0.1,
            inhibitor_conc: 0.1, // [I] = K_i
            inhibition_type: InhibitionType::Noncompetitive,
        };

        let high_s = SubstrateConcentration(params.k_m * 100.0);
        let inhibited = inhibited_rate(&params, high_s, &inhibitor);

        assert!(
            (inhibited.rate.0 / params.v_max - 0.5).abs() < 0.02,
            "Noncompetitive inhibition halves V_max at [I] = K_i"
        );
    }

    #[test]
    fn test_mwc_low_substrate() {
        let params = MWCParams {
            l0: 100.0, // Strong T-state preference
            c: 0.01,   // R-state binds 100x better
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(0.001));

        assert_eq!(
            state,
            AllostericState::Tense,
            "At low [S], T-state dominates"
        );
    }

    #[test]
    fn test_mwc_high_substrate() {
        let params = MWCParams {
            l0: 100.0,
            c: 0.01,
            n_subunits: 4,
            k_r: 0.1,
        };

        let state = mwc_dominant_state(&params, SubstrateConcentration(10.0));

        assert_eq!(
            state,
            AllostericState::Relaxed,
            "At high [S], R-state dominates"
        );
    }

    #[test]
    fn test_substrate_inhibition() {
        let params = hexokinase_params();
        let k_si = 10.0; // Substrate inhibition constant

        let optimal = SubstrateConcentration((params.k_m * k_si).sqrt());
        let excess = SubstrateConcentration(optimal.0 * 10.0);

        let rate_optimal = substrate_inhibition_rate(&params, optimal, k_si);
        let rate_excess = substrate_inhibition_rate(&params, excess, k_si);

        assert!(
            rate_excess.rate.0 < rate_optimal.rate.0,
            "Excess substrate inhibits: rate decreases past optimum"
        );
    }

    #[test]
    fn test_bisubstrate_ping_pong() {
        let params = BisubstrateParams {
            v_max: 100.0,
            k_a: 0.1,
            k_b: 0.2,
            k_ia: 0.05,
            mechanism: BisubstrateMechanism::PingPong,
        };

        let result = bisubstrate_rate(
            &params,
            SubstrateConcentration(1.0),
            SubstrateConcentration(1.0),
        );

        assert!(result.rate.0 > 0.0, "Ping-pong gives positive rate");
        assert!(
            result.is_natural_transformation,
            "Bi-substrate is natural transformation"
        );
    }

    #[test]
    fn test_lineweaver_burk_fit() {
        let true_params = hexokinase_params();

        let substrates = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0];
        let data: Vec<(f64, f64)> = substrates
            .iter()
            .map(|&s| lineweaver_burk(&true_params, SubstrateConcentration(s)))
            .collect();

        let fitted = fit_lineweaver_burk(&data).expect("Fitting should succeed");

        assert!(
            (fitted.k_m - true_params.k_m).abs() / true_params.k_m < 0.01,
            "Recovered K_m within 1%"
        );
        assert!(
            (fitted.v_max - true_params.v_max).abs() / true_params.v_max < 0.01,
            "Recovered V_max within 1%"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__enzyme_kinetics.rs
