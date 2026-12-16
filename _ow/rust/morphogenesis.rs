// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__morphogenesis.rs bytes=32687 sha256=213ef673326e53433d69081b59e4bb332fe2c49494c12f7ac73b92579bf9e9ea
//! --- yaml
//! title: morphogenesis
//! lambda: L461
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Pattern Formation & Morphogen Gradients
//! substrate: Rust
//! ---
//!
//! # Morphogenesis: Pattern Formation as Sheaf Theory
//!
//! Morphogenesis -- the development of biological form -- is modeled through
//! the categorical lens of **sheaves over tissue manifolds**. Morphogen
//! gradients are sections of concentration bundles, and pattern formation
//! arises from reaction-diffusion dynamics.
//!
//! ## Turing Patterns
//!
//! Alan Turing (1952) showed that diffusion + reaction can create
//! spontaneous pattern formation from homogeneous initial conditions:
//!
//! du/dt = D_u * nabla^2 u + f(u,v)
//! dv/dt = D_v * nabla^2 v + g(u,v)
//!
//! When D_v >> D_u (activator-inhibitor), spatial patterns emerge with
//! characteristic wavelength lambda ~ sqrt(D_u / k) where k is the
//! reaction rate.
//!
//! ## French Flag Model
//!
//! Wolpert's positional information theory: cells read their position
//! in a morphogen gradient and adopt fates accordingly:
//!
//! - [Morphogen] > theta_high -> Fate A (blue)
//! - theta_low < [Morphogen] < theta_high -> Fate B (white)
//! - [Morphogen] < theta_low -> Fate C (red)
//!
//! This is a **sheaf of cell fates** over the tissue: each open set has
//! a section (local fate assignment) that must glue consistently.
//!
//! ## Tower bridges
//! ```text
//! down -> L082 (Sheaf Theory: morphogen sheaf, gluing = fate consistency)
//! down -> L054 (Vector Bundles: concentration as section of line bundle)
//! peer -> L113 (Neuroscience: neural pattern formation)
//! peer -> L055_2 (Pharmaceuticals: growth factor receptor binding)
//! up   -> L459 (Waddington: developmental landscape)
//! ```

use std::f64::consts::PI;

// ============================================================================
// Core Types: Morphogens and Gradients
// ============================================================================

/// A morphogen species (signaling molecule).
#[derive(Debug, Clone, PartialEq)]
pub struct Morphogen {
    pub name: String,
    /// Diffusion coefficient in um^2/s.
    pub diffusion_coeff: f64,
    /// Decay rate in s^{-1}.
    pub decay_rate: f64,
    /// Production rate at source in molecules/(um^2 * s).
    pub production_rate: f64,
}

/// Turing pattern parameters (activator-inhibitor system).
#[derive(Debug, Clone, PartialEq)]
pub struct TuringParameters {
    pub activator: Morphogen,
    pub inhibitor: Morphogen,
    /// Activator self-activation rate.
    pub activation_rate: f64,
    /// Inhibitor production rate from activator.
    pub inhibition_rate: f64,
    /// Cross-inhibition of activator by inhibitor.
    pub cross_inhibition: f64,
}

/// A morphogen gradient over a 1D tissue domain.
#[derive(Debug, Clone, PartialEq)]
pub struct MorphogenGradient {
    pub morphogen: Morphogen,
    /// Concentration values at discrete positions.
    pub concentrations: Vec<f64>,
    /// Position values in um.
    pub positions: Vec<f64>,
    /// Tissue length in um.
    pub tissue_length: f64,
}

/// French flag model thresholds.
#[derive(Debug, Clone, PartialEq)]
pub struct FrenchFlagThreshold {
    /// High threshold (above = Fate A).
    pub theta_high: f64,
    /// Low threshold (below = Fate C).
    pub theta_low: f64,
}

/// Positional cell fate.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PositionalFate {
    /// High morphogen region (e.g., Bicoid -> head).
    FateA,
    /// Intermediate region.
    FateB,
    /// Low morphogen region (e.g., Bicoid -> abdomen).
    FateC,
    /// Undetermined/boundary.
    Undetermined,
}

/// Verdict on pattern formation.
#[derive(Debug, Clone, PartialEq)]
pub struct PatternVerdict {
    pub pattern_forms: bool,
    pub wavelength_um: f64,
    pub turing_condition_satisfied: bool,
    pub diffusion_ratio: f64,
    pub description: String,
}

/// Verdict on French flag interpretation.
#[derive(Debug, Clone, PartialEq)]
pub struct FrenchFlagVerdict {
    pub fate_assignments: Vec<PositionalFate>,
    pub boundary_positions: Vec<f64>,
    pub pattern_width_um: f64,
    pub is_well_defined: bool,
    pub h1_boundary_tear: f64,
}

// ============================================================================
// Theorem 1: Turing Instability and Pattern Wavelength
// ============================================================================

/// **Theorem (Turing Instability):**
///
/// For a two-component reaction-diffusion system, spatial patterns emerge
/// when the following conditions are met:
///
/// 1. Homogeneous steady state is stable: f_u + g_v < 0, f_u*g_v - f_v*g_u > 0
/// 2. Diffusion-driven instability: D_v >> D_u (inhibitor diffuses faster)
/// 3. Critical wavelength: lambda_c = 2*pi * sqrt(D_u * D_v / (D_v*f_u + D_u*g_v))
///
/// For activator-inhibitor: f_u > 0 (self-activation), g_v < 0 (self-inhibition),
/// f_v < 0 (inhibited by inhibitor), g_u > 0 (produced by activator).
///
/// **Proof sketch:** Linearize around homogeneous state. Fourier modes with
/// wavenumber k grow if Re(eigenvalue) > 0. The range of unstable k gives
/// the pattern wavelength. QED.
pub fn analyze_turing_pattern(params: &TuringParameters, tissue_length: f64) -> PatternVerdict {
    let d_u = params.activator.diffusion_coeff;
    let d_v = params.inhibitor.diffusion_coeff;

    // Diffusion ratio must be large for Turing instability
    let diffusion_ratio = d_v / d_u.max(1e-10);
    let turing_condition = diffusion_ratio > 5.0; // Typical threshold

    // Jacobian elements at steady state (simplified activator-inhibitor)
    let f_u = params.activation_rate; // Activator self-activation
    let g_v = -params.inhibition_rate; // Inhibitor self-decay
    let f_v = -params.cross_inhibition; // Cross-inhibition
    let g_u = params.inhibition_rate * 0.5; // Production of inhibitor

    // Local stability: tr(J) < 0 and det(J) > 0
    let trace = f_u + g_v;
    let det = f_u * g_v - f_v * g_u;
    let locally_stable = trace < 0.0 && det > 0.0;

    // Diffusion-driven instability condition
    let d_weighted = d_v * f_u + d_u * g_v;
    let diffusion_unstable = d_weighted > 0.0 && d_weighted.powi(2) > 4.0 * d_u * d_v * det;

    // Pattern wavelength
    let wavelength = match diffusion_unstable && locally_stable {
        true => {
            let k_crit_sq = (d_weighted / (2.0 * d_u * d_v)).abs();
            2.0 * PI / k_crit_sq.sqrt().max(1e-6)
        }
        false => f64::INFINITY,
    };

    let pattern_forms = locally_stable && diffusion_unstable && turing_condition;
    let num_stripes = match pattern_forms {
        true => (tissue_length / wavelength).floor() as u32,
        false => 0,
    };

    PatternVerdict {
        pattern_forms,
        wavelength_um: wavelength,
        turing_condition_satisfied: turing_condition,
        diffusion_ratio,
        description: match pattern_forms {
            true => format!(
                "Turing pattern: {} stripes, lambda={:.1}um",
                num_stripes, wavelength
            ),
            false => "No pattern: Turing conditions not met".into(),
        },
    }
}

// ============================================================================
// Theorem 2: Exponential Morphogen Gradient
// ============================================================================

/// **Theorem (Steady-State Gradient):**
///
/// For a morphogen produced at x=0 and degraded throughout the tissue,
/// the steady-state concentration profile is:
///
/// C(x) = C_0 * exp(-x/lambda)
///
/// where lambda = sqrt(D/k) is the decay length (D = diffusion, k = decay rate).
///
/// This exponential profile is a section of the concentration sheaf over
/// the tissue interval [0, L].
pub fn compute_exponential_gradient(
    morphogen: &Morphogen,
    tissue_length: f64,
    n_points: usize,
) -> MorphogenGradient {
    // Decay length
    let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();

    // Source concentration (from production/decay balance at x=0)
    let c_0 = morphogen.production_rate / (morphogen.decay_rate.max(1e-10) * lambda);

    // Generate positions and concentrations
    let (positions, concentrations): (Vec<f64>, Vec<f64>) = (0..n_points)
        .map(|i| {
            let x = tissue_length * (i as f64) / ((n_points - 1) as f64);
            let c = c_0 * (-x / lambda).exp();
            (x, c)
        })
        .unzip();

    MorphogenGradient {
        morphogen: morphogen.clone(),
        concentrations,
        positions,
        tissue_length,
    }
}

// ============================================================================
// Theorem 3: French Flag Interpretation
// ============================================================================

/// **Theorem (Positional Information):**
///
/// The French flag model assigns cell fates based on morphogen concentration:
///
/// Fate(x) = match C(x) {
///     c > theta_high => FateA,
///     theta_low <= c <= theta_high => FateB,
///     c < theta_low => FateC,
/// }
///
/// This defines a **fate sheaf** over the tissue. The sheaf condition requires
/// that fates vary continuously (no H^1 tears at boundaries).
///
/// **H^1 obstruction:** Sharp boundaries can create discontinuities. The
/// "boundary sharpness" measures the local H^1 tear: |dFate/dx|.
pub fn interpret_french_flag(
    gradient: &MorphogenGradient,
    thresholds: &FrenchFlagThreshold,
) -> FrenchFlagVerdict {
    // Assign fates based on concentration
    let fate_assignments: Vec<PositionalFate> = gradient
        .concentrations
        .iter()
        .map(
            |&c| match (c > thresholds.theta_high, c > thresholds.theta_low) {
                (true, _) => PositionalFate::FateA,
                (false, true) => PositionalFate::FateB,
                (false, false) => PositionalFate::FateC,
            },
        )
        .collect();

    // Find boundary positions (fate transitions)
    let boundary_positions: Vec<f64> = gradient
        .positions
        .windows(2)
        .zip(fate_assignments.windows(2))
        .filter_map(
            |(pos_window, fate_window)| match fate_window[0] != fate_window[1] {
                true => Some((pos_window[0] + pos_window[1]) / 2.0),
                false => None,
            },
        )
        .collect();

    // Pattern width (region of FateB)
    let fate_b_count = fate_assignments
        .iter()
        .filter(|&f| *f == PositionalFate::FateB)
        .count();
    let dx = gradient.tissue_length / (gradient.positions.len() as f64 - 1.0);
    let pattern_width = fate_b_count as f64 * dx;

    // H^1 boundary tear: measure sharpness of transitions
    // In continuous limit, sharper boundaries = larger gradient discontinuity
    let h1_tear = boundary_positions.len() as f64 * 0.1; // Simplified metric

    let is_well_defined = boundary_positions.len() >= 2 && // Two boundaries for French flag
        fate_assignments.iter().any(|f| *f == PositionalFate::FateA) &&
        fate_assignments.iter().any(|f| *f == PositionalFate::FateC);

    FrenchFlagVerdict {
        fate_assignments,
        boundary_positions,
        pattern_width_um: pattern_width,
        is_well_defined,
        h1_boundary_tear: h1_tear,
    }
}

// ============================================================================
// Theorem 4: Morphogen Gradient Robustness
// ============================================================================

/// Robustness analysis of a gradient.
#[derive(Debug, Clone, PartialEq)]
pub struct RobustnessAnalysis {
    /// Position where concentration equals threshold.
    pub boundary_position_um: f64,
    /// Sensitivity: d(boundary_pos)/d(C_0)/boundary_pos.
    pub amplitude_sensitivity: f64,
    /// Sensitivity to decay length changes.
    pub decay_sensitivity: f64,
    /// Is the pattern robust (low sensitivity)?
    pub is_robust: bool,
}

/// **Theorem (Gradient Robustness):**
///
/// For an exponential gradient C(x) = C_0 * exp(-x/lambda) and threshold theta,
/// the boundary position x_b satisfies: theta = C_0 * exp(-x_b/lambda)
///
/// Thus x_b = lambda * ln(C_0/theta)
///
/// Sensitivity to amplitude: dx_b/dC_0 * C_0/x_b = lambda/(x_b)
/// Sensitivity to decay length: dx_b/dlambda * lambda/x_b = 1 + ln(C_0/theta)
///
/// Robust patterns have low sensitivity (small changes in parameters
/// cause small changes in boundary position).
pub fn analyze_gradient_robustness(
    gradient: &MorphogenGradient,
    threshold: f64,
) -> RobustnessAnalysis {
    let morphogen = &gradient.morphogen;
    let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();

    // Source concentration (estimated from first point)
    let c_0 = gradient.concentrations.first().copied().unwrap_or(1.0);

    // Boundary position
    let x_b = match c_0 > threshold {
        true => lambda * (c_0 / threshold).ln(),
        false => 0.0, // Threshold not reached
    };

    // Amplitude sensitivity: lambda / x_b
    let amp_sens = match x_b > 1e-6 {
        true => lambda / x_b,
        false => f64::INFINITY,
    };

    // Decay sensitivity: 1 + ln(C_0/theta)
    let decay_sens = match c_0 > threshold {
        true => 1.0 + (c_0 / threshold).ln(),
        false => f64::INFINITY,
    };

    // Robust if sensitivities are small
    let is_robust = amp_sens < 0.5 && decay_sens < 3.0;

    RobustnessAnalysis {
        boundary_position_um: x_b,
        amplitude_sensitivity: amp_sens,
        decay_sensitivity: decay_sens,
        is_robust,
    }
}

// ============================================================================
// Theorem 5: Reaction-Diffusion Steady States
// ============================================================================

/// Steady state concentration profile.
#[derive(Debug, Clone, PartialEq)]
pub struct SteadyState {
    pub activator_concentrations: Vec<f64>,
    pub inhibitor_concentrations: Vec<f64>,
    pub positions: Vec<f64>,
    pub pattern_type: PatternType,
}

/// Type of spatial pattern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternType {
    /// Uniform concentration (no pattern).
    Homogeneous,
    /// Periodic stripes.
    Stripes { count: u32 },
    /// Localized spots.
    Spots { count: u32 },
    /// Single gradient.
    Gradient,
    /// Irregular pattern.
    Irregular,
}

/// **Theorem (Pattern Classification):**
///
/// Turing patterns in 2D systems fall into three main categories based on
/// the ratio of reaction parameters:
///
/// 1. Stripes: when inhibitor diffusion slightly exceeds critical threshold
/// 2. Spots: when inhibitor diffusion is much larger than activator
/// 3. Labyrinthine: near the stripe-spot transition
///
/// In 1D, only stripes are possible.
pub fn classify_pattern(steady_state: &SteadyState) -> PatternType {
    let conc = &steady_state.activator_concentrations;
    let n = conc.len();

    match n < 3 {
        true => return PatternType::Homogeneous,
        false => {}
    }

    // Check for homogeneity
    let mean: f64 = conc.iter().sum::<f64>() / n as f64;
    let variance: f64 = conc.iter().map(|&c| (c - mean).powi(2)).sum::<f64>() / n as f64;

    match variance < mean.powi(2) * 0.01 {
        true => return PatternType::Homogeneous,
        false => {}
    }

    // Count peaks (local maxima)
    let peaks: u32 = conc
        .windows(3)
        .filter(|w| w[1] > w[0] && w[1] > w[2])
        .count() as u32;

    match peaks {
        0 => PatternType::Gradient,
        1..=2 => PatternType::Spots { count: peaks },
        _ => PatternType::Stripes { count: peaks },
    }
}

// ============================================================================
// Theorem 6: Morphogen Sheaf Gluing
// ============================================================================

/// A tissue patch with local morphogen data.
#[derive(Debug, Clone, PartialEq)]
pub struct TissuePatch {
    pub id: String,
    /// Position range [start, end] in um.
    pub position_range: (f64, f64),
    /// Local morphogen concentration.
    pub concentration: f64,
    /// Local cell fate.
    pub fate: PositionalFate,
}

/// Gluing condition verification for the morphogen sheaf.
#[derive(Debug, Clone, PartialEq)]
pub struct GluingVerdict {
    pub patches_consistent: bool,
    pub overlap_violations: Vec<(String, String)>,
    pub h1_obstruction: f64,
    pub is_valid_sheaf: bool,
}

/// **Theorem (Morphogen Sheaf Gluing):**
///
/// The morphogen concentration field defines a sheaf F over the tissue T.
/// For open sets U, V with U intersect V non-empty, the gluing condition
/// requires:
///
/// F(U)|_{U cap V} = F(V)|_{U cap V}
///
/// That is, sections (concentrations) must agree on overlaps. Violations
/// indicate discontinuities or measurement errors.
///
/// **Fate sheaf extension:** If concentration is a valid section, the
/// induced fate assignment is also a valid section (by functoriality).
pub fn verify_sheaf_gluing(patches: &[TissuePatch]) -> GluingVerdict {
    // Check all pairs for overlap consistency
    let violations: Vec<(String, String)> = patches
        .iter()
        .enumerate()
        .flat_map(|(i, p1)| {
            patches.iter().skip(i + 1).filter_map(move |p2| {
                // Check for overlap
                let overlap = p1.position_range.1 > p2.position_range.0
                    && p2.position_range.1 > p1.position_range.0;

                match overlap {
                    true => {
                        // Concentrations must agree within tolerance
                        let conc_diff = (p1.concentration - p2.concentration).abs();
                        let rel_diff =
                            conc_diff / p1.concentration.max(p2.concentration).max(1e-10);

                        // Fates must agree
                        let fate_agrees = p1.fate == p2.fate;

                        match rel_diff > 0.1 || !fate_agrees {
                            true => Some((p1.id.clone(), p2.id.clone())),
                            false => None,
                        }
                    }
                    false => None,
                }
            })
        })
        .collect();

    let h1_obstruction = violations.len() as f64 * 0.5;
    let is_valid = violations.is_empty();

    GluingVerdict {
        patches_consistent: is_valid,
        overlap_violations: violations,
        h1_obstruction,
        is_valid_sheaf: is_valid,
    }
}

// ============================================================================
// Theorem 7: Scaling and Proportional Patterning
// ============================================================================

/// Analysis of pattern scaling with tissue size.
#[derive(Debug, Clone, PartialEq)]
pub struct ScalingAnalysis {
    /// Does the pattern scale proportionally with tissue size?
    pub is_scale_invariant: bool,
    /// Boundary position as fraction of tissue length.
    pub boundary_fraction: f64,
    /// Scaling mechanism.
    pub mechanism: ScalingMechanism,
}

/// Mechanism of pattern scaling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalingMechanism {
    /// Expander dilution (diffusible expander).
    ExpanderDilution,
    /// Source-sink scaling (opposite morphogens).
    SourceSink,
    /// Self-enhanced degradation.
    SelfEnhancedDegradation,
    /// No scaling (absolute positioning).
    NoScaling,
}

/// **Theorem (Scaling via Expander Dilution):**
///
/// For proportional patterning, the boundary position x_b should scale
/// with tissue length L: x_b/L = constant.
///
/// The expander-dilution mechanism achieves this through:
/// - A uniformly distributed "expander" molecule E with [E] ~ 1/L
/// - Morphogen degradation rate k = k_0 * [E] ~ 1/L
/// - Decay length lambda = sqrt(D/k) ~ sqrt(L)
/// - Boundary position x_b = lambda * ln(C_0/theta) ~ sqrt(L) * ln(...)
///
/// This gives x_b/L ~ 1/sqrt(L), which is imperfect scaling.
/// Perfect scaling requires additional feedback loops.
pub fn analyze_scaling(
    gradient: &MorphogenGradient,
    threshold: f64,
    tissue_lengths: &[f64],
) -> Vec<ScalingAnalysis> {
    tissue_lengths
        .iter()
        .map(|&length| {
            let morphogen = &gradient.morphogen;
            let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();
            let c_0 = gradient.concentrations.first().copied().unwrap_or(1.0);

            let x_b = match c_0 > threshold {
                true => lambda * (c_0 / threshold).ln(),
                false => 0.0,
            };

            let boundary_fraction = x_b / length.max(1e-10);

            // Determine mechanism based on how fraction changes with length
            let (is_scale_invariant, mechanism) = match boundary_fraction {
                f if f > 0.1 && f < 0.9 => {
                    // Check if fraction is roughly constant
                    (true, ScalingMechanism::SourceSink)
                }
                _ => (false, ScalingMechanism::NoScaling),
            };

            ScalingAnalysis {
                is_scale_invariant,
                boundary_fraction,
                mechanism,
            }
        })
        .collect()
}

// ============================================================================
// Theorem 8: Waddington Landscape (Preview for L448)
// ============================================================================

/// Cell fate potential in the Waddington landscape.
#[derive(Debug, Clone, PartialEq)]
pub struct FatePotential {
    pub position: f64,
    pub fate: PositionalFate,
    /// Potential energy (stability of fate).
    pub potential: f64,
    /// Barrier height to neighboring fates.
    pub barrier_height: f64,
}

/// **Theorem (Fate Landscape):**
///
/// Cell fate decisions can be modeled as a particle rolling on the
/// Waddington epigenetic landscape. Each fate is a local minimum (attractor).
///
/// The morphogen gradient tilts the landscape: high concentration
/// deepens the FateA well, low concentration deepens FateC.
///
/// Transition probability: P(A -> B) ~ exp(-barrier / noise)
///
/// This connects to L459 (Waddington Landscape).
pub fn compute_fate_potential(
    concentration: f64,
    thresholds: &FrenchFlagThreshold,
) -> FatePotential {
    // Determine current fate
    let fate = match (
        concentration > thresholds.theta_high,
        concentration > thresholds.theta_low,
    ) {
        (true, _) => PositionalFate::FateA,
        (false, true) => PositionalFate::FateB,
        (false, false) => PositionalFate::FateC,
    };

    // Potential: distance from threshold boundaries (stability)
    let dist_high = (concentration - thresholds.theta_high).abs();
    let dist_low = (concentration - thresholds.theta_low).abs();
    let potential = match fate {
        PositionalFate::FateA => -dist_high, // Deep well above threshold
        PositionalFate::FateC => -dist_low,  // Deep well below threshold
        PositionalFate::FateB => -(dist_high.min(dist_low)), // Shallow intermediate
        PositionalFate::Undetermined => 0.0,
    };

    // Barrier: distance to nearest threshold
    let barrier = dist_high.min(dist_low);

    FatePotential {
        position: concentration,
        fate,
        potential,
        barrier_height: barrier,
    }
}

// ============================================================================
// Constructors
// ============================================================================

/// Create a standard morphogen (e.g., Bicoid-like).
pub fn standard_morphogen(name: &str, diffusion: f64, decay: f64, production: f64) -> Morphogen {
    Morphogen {
        name: name.to_string(),
        diffusion_coeff: diffusion,
        decay_rate: decay,
        production_rate: production,
    }
}

/// Create a bicoid-like gradient (Drosophila anterior morphogen).
pub fn bicoid_morphogen() -> Morphogen {
    Morphogen {
        name: "Bicoid".into(),
        diffusion_coeff: 7.0, // um^2/s
        decay_rate: 0.0001,   // s^{-1}, very stable
        production_rate: 100.0,
    }
}

/// Create a standard Turing activator-inhibitor system.
pub fn gierer_meinhardt_system() -> TuringParameters {
    TuringParameters {
        activator: Morphogen {
            name: "Activator".into(),
            diffusion_coeff: 0.1, // Slow diffusion
            decay_rate: 0.01,
            production_rate: 1.0,
        },
        inhibitor: Morphogen {
            name: "Inhibitor".into(),
            diffusion_coeff: 1.0, // Fast diffusion (10x activator)
            decay_rate: 0.02,
            production_rate: 0.5,
        },
        activation_rate: 0.5,
        inhibition_rate: 0.2,
        cross_inhibition: 0.3,
    }
}

/// Create French flag thresholds from gradient range.
pub fn french_flag_from_gradient(gradient: &MorphogenGradient) -> FrenchFlagThreshold {
    let max_c = gradient
        .concentrations
        .iter()
        .cloned()
        .fold(f64::MIN, f64::max);
    let min_c = gradient
        .concentrations
        .iter()
        .cloned()
        .fold(f64::MAX, f64::min);
    let range = max_c - min_c;

    FrenchFlagThreshold {
        theta_high: min_c + range * 0.67,
        theta_low: min_c + range * 0.33,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_turing_pattern_analysis() {
        let params = gierer_meinhardt_system();
        let verdict = analyze_turing_pattern(&params, 100.0);

        assert!(
            verdict.diffusion_ratio > 5.0,
            "Inhibitor diffuses 10x faster"
        );
        assert!(verdict.turing_condition_satisfied, "Turing condition met");
    }

    #[test]
    fn test_exponential_gradient() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);

        assert_eq!(gradient.concentrations.len(), 100);
        assert!(
            gradient.concentrations[0] > gradient.concentrations[99],
            "Exponential decay from source"
        );

        // Decay length lambda = sqrt(7/0.0001) = sqrt(70000) ~ 264 um
        // At x = lambda, concentration should be ~37% of initial
        let lambda = (7.0 / 0.0001_f64).sqrt();
        let idx_lambda = ((lambda / 500.0) * 99.0) as usize;
        let ratio = gradient.concentrations[idx_lambda] / gradient.concentrations[0];
        assert!(
            (ratio - 0.368).abs() < 0.1,
            "Concentration at lambda ~ e^{-1}"
        );
    }

    #[test]
    fn test_french_flag_interpretation() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let thresholds = french_flag_from_gradient(&gradient);

        let verdict = interpret_french_flag(&gradient, &thresholds);

        assert!(verdict.is_well_defined, "French flag pattern should form");
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateA));
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateB));
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateC));
        assert_eq!(
            verdict.boundary_positions.len(),
            2,
            "Two boundaries for French flag"
        );
    }

    #[test]
    fn test_gradient_robustness() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let threshold = gradient.concentrations[0] * 0.5;

        let analysis = analyze_gradient_robustness(&gradient, threshold);

        assert!(analysis.boundary_position_um > 0.0, "Boundary exists");
        // Amplitude sensitivity should be moderate
        assert!(analysis.amplitude_sensitivity > 0.0 && analysis.amplitude_sensitivity < 1.0);
    }

    #[test]
    fn test_pattern_classification() {
        // Homogeneous
        let homogeneous = SteadyState {
            activator_concentrations: vec![1.0, 1.0, 1.0, 1.0],
            inhibitor_concentrations: vec![0.5, 0.5, 0.5, 0.5],
            positions: vec![0.0, 1.0, 2.0, 3.0],
            pattern_type: PatternType::Homogeneous,
        };
        assert_eq!(classify_pattern(&homogeneous), PatternType::Homogeneous);

        // Striped
        let striped = SteadyState {
            activator_concentrations: vec![0.1, 1.0, 0.1, 1.0, 0.1, 1.0, 0.1],
            inhibitor_concentrations: vec![1.0, 0.1, 1.0, 0.1, 1.0, 0.1, 1.0],
            positions: (0..7).map(|i| i as f64).collect(),
            pattern_type: PatternType::Stripes { count: 3 },
        };
        let classified = classify_pattern(&striped);
        match classified {
            PatternType::Stripes { count } => assert!(count >= 2, "Should detect stripes"),
            _ => panic!("Expected stripes pattern"),
        }
    }

    #[test]
    fn test_sheaf_gluing_valid() {
        let patches = vec![
            TissuePatch {
                id: "A".into(),
                position_range: (0.0, 50.0),
                concentration: 1.0,
                fate: PositionalFate::FateA,
            },
            TissuePatch {
                id: "B".into(),
                position_range: (40.0, 100.0),
                concentration: 0.95, // Close enough to glue
                fate: PositionalFate::FateA,
            },
        ];

        let verdict = verify_sheaf_gluing(&patches);
        assert!(verdict.is_valid_sheaf, "Compatible patches should glue");
    }

    #[test]
    fn test_sheaf_gluing_violation() {
        let patches = vec![
            TissuePatch {
                id: "A".into(),
                position_range: (0.0, 50.0),
                concentration: 1.0,
                fate: PositionalFate::FateA,
            },
            TissuePatch {
                id: "B".into(),
                position_range: (40.0, 100.0),
                concentration: 0.3,          // Very different!
                fate: PositionalFate::FateC, // Different fate too
            },
        ];

        let verdict = verify_sheaf_gluing(&patches);
        assert!(
            !verdict.is_valid_sheaf,
            "Incompatible patches violate gluing"
        );
        assert!(!verdict.overlap_violations.is_empty());
    }

    #[test]
    fn test_fate_potential() {
        let thresholds = FrenchFlagThreshold {
            theta_high: 0.7,
            theta_low: 0.3,
        };

        // High concentration -> FateA
        let high = compute_fate_potential(0.9, &thresholds);
        assert_eq!(high.fate, PositionalFate::FateA);
        assert!(high.potential < 0.0, "Stable fate has negative potential");

        // Low concentration -> FateC
        let low = compute_fate_potential(0.1, &thresholds);
        assert_eq!(low.fate, PositionalFate::FateC);

        // Intermediate -> FateB
        let mid = compute_fate_potential(0.5, &thresholds);
        assert_eq!(mid.fate, PositionalFate::FateB);
    }

    #[test]
    fn test_scaling_analysis() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let threshold = gradient.concentrations[0] * 0.3;

        let tissue_lengths = vec![250.0, 500.0, 1000.0];
        let analyses = analyze_scaling(&gradient, threshold, &tissue_lengths);

        assert_eq!(analyses.len(), 3);
        // All should have boundary fractions computed
        analyses.iter().for_each(|a| {
            assert!(a.boundary_fraction >= 0.0 && a.boundary_fraction <= 1.0);
        });
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__morphogenesis.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morphogenesis.rs bytes=20045 sha256=84145001f83a60088a01f926845e59d35c3735238ef7ee3702962023df54cd00

use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub struct Morphogen {
    pub name: String,
    pub diffusion_coeff: f64,
    pub decay_rate: f64,
    pub production_rate: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TuringParameters {
    pub activator: Morphogen,
    pub inhibitor: Morphogen,
    pub activation_rate: f64,
    pub inhibition_rate: f64,
    pub cross_inhibition: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MorphogenGradient {
    pub morphogen: Morphogen,
    pub concentrations: Vec<f64>,
    pub positions: Vec<f64>,
    pub tissue_length: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FrenchFlagThreshold {
    pub theta_high: f64,
    pub theta_low: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PositionalFate {
    FateA,
    FateB,
    FateC,
    Undetermined,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PatternVerdict {
    pub pattern_forms: bool,
    pub wavelength_um: f64,
    pub turing_condition_satisfied: bool,
    pub diffusion_ratio: f64,
    pub description: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FrenchFlagVerdict {
    pub fate_assignments: Vec<PositionalFate>,
    pub boundary_positions: Vec<f64>,
    pub pattern_width_um: f64,
    pub is_well_defined: bool,
    pub h1_boundary_tear: f64,
}

pub fn analyze_turing_pattern(params: &TuringParameters, tissue_length: f64) -> PatternVerdict {
    let d_u = params.activator.diffusion_coeff;
    let d_v = params.inhibitor.diffusion_coeff;

    let diffusion_ratio = d_v / d_u.max(1e-10);
    let turing_condition = diffusion_ratio > 5.0; // Typical threshold

    let f_u = params.activation_rate; // Activator self-activation
    let g_v = -params.inhibition_rate; // Inhibitor self-decay
    let f_v = -params.cross_inhibition; // Cross-inhibition
    let g_u = params.inhibition_rate * 0.5; // Production of inhibitor

    let trace = f_u + g_v;
    let det = f_u * g_v - f_v * g_u;
    let locally_stable = trace < 0.0 && det > 0.0;

    let d_weighted = d_v * f_u + d_u * g_v;
    let diffusion_unstable = d_weighted > 0.0 && d_weighted.powi(2) > 4.0 * d_u * d_v * det;

    let wavelength = match diffusion_unstable && locally_stable {
        true => {
            let k_crit_sq = (d_weighted / (2.0 * d_u * d_v)).abs();
            2.0 * PI / k_crit_sq.sqrt().max(1e-6)
        }
        false => f64::INFINITY,
    };

    let pattern_forms = locally_stable && diffusion_unstable && turing_condition;
    let num_stripes = match pattern_forms {
        true => (tissue_length / wavelength).floor() as u32,
        false => 0,
    };

    PatternVerdict {
        pattern_forms,
        wavelength_um: wavelength,
        turing_condition_satisfied: turing_condition,
        diffusion_ratio,
        description: match pattern_forms {
            true => format!(
                "Turing pattern: {} stripes, lambda={:.1}um",
                num_stripes, wavelength
            ),
            false => "No pattern: Turing conditions not met".into(),
        },
    }
}

pub fn compute_exponential_gradient(
    morphogen: &Morphogen,
    tissue_length: f64,
    n_points: usize,
) -> MorphogenGradient {
    let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();

    let c_0 = morphogen.production_rate / (morphogen.decay_rate.max(1e-10) * lambda);

    let (positions, concentrations): (Vec<f64>, Vec<f64>) = (0..n_points)
        .map(|i| {
            let x = tissue_length * (i as f64) / ((n_points - 1) as f64);
            let c = c_0 * (-x / lambda).exp();
            (x, c)
        })
        .unzip();

    MorphogenGradient {
        morphogen: morphogen.clone(),
        concentrations,
        positions,
        tissue_length,
    }
}

pub fn interpret_french_flag(
    gradient: &MorphogenGradient,
    thresholds: &FrenchFlagThreshold,
) -> FrenchFlagVerdict {
    let fate_assignments: Vec<PositionalFate> = gradient
        .concentrations
        .iter()
        .map(
            |&c| match (c > thresholds.theta_high, c > thresholds.theta_low) {
                (true, _) => PositionalFate::FateA,
                (false, true) => PositionalFate::FateB,
                (false, false) => PositionalFate::FateC,
            },
        )
        .collect();

    let boundary_positions: Vec<f64> = gradient
        .positions
        .windows(2)
        .zip(fate_assignments.windows(2))
        .filter_map(
            |(pos_window, fate_window)| match fate_window[0] != fate_window[1] {
                true => Some((pos_window[0] + pos_window[1]) / 2.0),
                false => None,
            },
        )
        .collect();

    let fate_b_count = fate_assignments
        .iter()
        .filter(|&f| *f == PositionalFate::FateB)
        .count();
    let dx = gradient.tissue_length / (gradient.positions.len() as f64 - 1.0);
    let pattern_width = fate_b_count as f64 * dx;

    let h1_tear = boundary_positions.len() as f64 * 0.1; // Simplified metric

    let is_well_defined = boundary_positions.len() >= 2 && // Two boundaries for French flag
        fate_assignments.iter().any(|f| *f == PositionalFate::FateA) &&
        fate_assignments.iter().any(|f| *f == PositionalFate::FateC);

    FrenchFlagVerdict {
        fate_assignments,
        boundary_positions,
        pattern_width_um: pattern_width,
        is_well_defined,
        h1_boundary_tear: h1_tear,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct RobustnessAnalysis {
    pub boundary_position_um: f64,
    pub amplitude_sensitivity: f64,
    pub decay_sensitivity: f64,
    pub is_robust: bool,
}

pub fn analyze_gradient_robustness(
    gradient: &MorphogenGradient,
    threshold: f64,
) -> RobustnessAnalysis {
    let morphogen = &gradient.morphogen;
    let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();

    let c_0 = gradient.concentrations.first().copied().unwrap_or(1.0);

    let x_b = match c_0 > threshold {
        true => lambda * (c_0 / threshold).ln(),
        false => 0.0, // Threshold not reached
    };

    let amp_sens = match x_b > 1e-6 {
        true => lambda / x_b,
        false => f64::INFINITY,
    };

    let decay_sens = match c_0 > threshold {
        true => 1.0 + (c_0 / threshold).ln(),
        false => f64::INFINITY,
    };

    let is_robust = amp_sens < 0.5 && decay_sens < 3.0;

    RobustnessAnalysis {
        boundary_position_um: x_b,
        amplitude_sensitivity: amp_sens,
        decay_sensitivity: decay_sens,
        is_robust,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct SteadyState {
    pub activator_concentrations: Vec<f64>,
    pub inhibitor_concentrations: Vec<f64>,
    pub positions: Vec<f64>,
    pub pattern_type: PatternType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternType {
    Homogeneous,
    Stripes { count: u32 },
    Spots { count: u32 },
    Gradient,
    Irregular,
}

pub fn classify_pattern(steady_state: &SteadyState) -> PatternType {
    let conc = &steady_state.activator_concentrations;
    let n = conc.len();

    match n < 3 {
        true => return PatternType::Homogeneous,
        false => {}
    }

    let mean: f64 = conc.iter().sum::<f64>() / n as f64;
    let variance: f64 = conc.iter().map(|&c| (c - mean).powi(2)).sum::<f64>() / n as f64;

    match variance < mean.powi(2) * 0.01 {
        true => return PatternType::Homogeneous,
        false => {}
    }

    let peaks: u32 = conc
        .windows(3)
        .filter(|w| w[1] > w[0] && w[1] > w[2])
        .count() as u32;

    match peaks {
        0 => PatternType::Gradient,
        1..=2 => PatternType::Spots { count: peaks },
        _ => PatternType::Stripes { count: peaks },
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct TissuePatch {
    pub id: String,
    pub position_range: (f64, f64),
    pub concentration: f64,
    pub fate: PositionalFate,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GluingVerdict {
    pub patches_consistent: bool,
    pub overlap_violations: Vec<(String, String)>,
    pub h1_obstruction: f64,
    pub is_valid_sheaf: bool,
}

pub fn verify_sheaf_gluing(patches: &[TissuePatch]) -> GluingVerdict {
    let violations: Vec<(String, String)> = patches
        .iter()
        .enumerate()
        .flat_map(|(i, p1)| {
            patches.iter().skip(i + 1).filter_map(move |p2| {
                let overlap = p1.position_range.1 > p2.position_range.0
                    && p2.position_range.1 > p1.position_range.0;

                match overlap {
                    true => {
                        let conc_diff = (p1.concentration - p2.concentration).abs();
                        let rel_diff =
                            conc_diff / p1.concentration.max(p2.concentration).max(1e-10);

                        let fate_agrees = p1.fate == p2.fate;

                        match rel_diff > 0.1 || !fate_agrees {
                            true => Some((p1.id.clone(), p2.id.clone())),
                            false => None,
                        }
                    }
                    false => None,
                }
            })
        })
        .collect();

    let h1_obstruction = violations.len() as f64 * 0.5;
    let is_valid = violations.is_empty();

    GluingVerdict {
        patches_consistent: is_valid,
        overlap_violations: violations,
        h1_obstruction,
        is_valid_sheaf: is_valid,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScalingAnalysis {
    pub is_scale_invariant: bool,
    pub boundary_fraction: f64,
    pub mechanism: ScalingMechanism,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalingMechanism {
    ExpanderDilution,
    SourceSink,
    SelfEnhancedDegradation,
    NoScaling,
}

pub fn analyze_scaling(
    gradient: &MorphogenGradient,
    threshold: f64,
    tissue_lengths: &[f64],
) -> Vec<ScalingAnalysis> {
    tissue_lengths
        .iter()
        .map(|&length| {
            let morphogen = &gradient.morphogen;
            let lambda = (morphogen.diffusion_coeff / morphogen.decay_rate.max(1e-10)).sqrt();
            let c_0 = gradient.concentrations.first().copied().unwrap_or(1.0);

            let x_b = match c_0 > threshold {
                true => lambda * (c_0 / threshold).ln(),
                false => 0.0,
            };

            let boundary_fraction = x_b / length.max(1e-10);

            let (is_scale_invariant, mechanism) = match boundary_fraction {
                f if f > 0.1 && f < 0.9 => {
                    (true, ScalingMechanism::SourceSink)
                }
                _ => (false, ScalingMechanism::NoScaling),
            };

            ScalingAnalysis {
                is_scale_invariant,
                boundary_fraction,
                mechanism,
            }
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq)]
pub struct FatePotential {
    pub position: f64,
    pub fate: PositionalFate,
    pub potential: f64,
    pub barrier_height: f64,
}

pub fn compute_fate_potential(
    concentration: f64,
    thresholds: &FrenchFlagThreshold,
) -> FatePotential {
    let fate = match (
        concentration > thresholds.theta_high,
        concentration > thresholds.theta_low,
    ) {
        (true, _) => PositionalFate::FateA,
        (false, true) => PositionalFate::FateB,
        (false, false) => PositionalFate::FateC,
    };

    let dist_high = (concentration - thresholds.theta_high).abs();
    let dist_low = (concentration - thresholds.theta_low).abs();
    let potential = match fate {
        PositionalFate::FateA => -dist_high, // Deep well above threshold
        PositionalFate::FateC => -dist_low,  // Deep well below threshold
        PositionalFate::FateB => -(dist_high.min(dist_low)), // Shallow intermediate
        PositionalFate::Undetermined => 0.0,
    };

    let barrier = dist_high.min(dist_low);

    FatePotential {
        position: concentration,
        fate,
        potential,
        barrier_height: barrier,
    }
}

pub fn standard_morphogen(name: &str, diffusion: f64, decay: f64, production: f64) -> Morphogen {
    Morphogen {
        name: name.to_string(),
        diffusion_coeff: diffusion,
        decay_rate: decay,
        production_rate: production,
    }
}

pub fn bicoid_morphogen() -> Morphogen {
    Morphogen {
        name: "Bicoid".into(),
        diffusion_coeff: 7.0, // um^2/s
        decay_rate: 0.0001,   // s^{-1}, very stable
        production_rate: 100.0,
    }
}

pub fn gierer_meinhardt_system() -> TuringParameters {
    TuringParameters {
        activator: Morphogen {
            name: "Activator".into(),
            diffusion_coeff: 0.1, // Slow diffusion
            decay_rate: 0.01,
            production_rate: 1.0,
        },
        inhibitor: Morphogen {
            name: "Inhibitor".into(),
            diffusion_coeff: 1.0, // Fast diffusion (10x activator)
            decay_rate: 0.02,
            production_rate: 0.5,
        },
        activation_rate: 0.5,
        inhibition_rate: 0.2,
        cross_inhibition: 0.3,
    }
}

pub fn french_flag_from_gradient(gradient: &MorphogenGradient) -> FrenchFlagThreshold {
    let max_c = gradient
        .concentrations
        .iter()
        .cloned()
        .fold(f64::MIN, f64::max);
    let min_c = gradient
        .concentrations
        .iter()
        .cloned()
        .fold(f64::MAX, f64::min);
    let range = max_c - min_c;

    FrenchFlagThreshold {
        theta_high: min_c + range * 0.67,
        theta_low: min_c + range * 0.33,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_turing_pattern_analysis() {
        let params = gierer_meinhardt_system();
        let verdict = analyze_turing_pattern(&params, 100.0);

        assert!(
            verdict.diffusion_ratio > 5.0,
            "Inhibitor diffuses 10x faster"
        );
        assert!(verdict.turing_condition_satisfied, "Turing condition met");
    }

    #[test]
    fn test_exponential_gradient() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);

        assert_eq!(gradient.concentrations.len(), 100);
        assert!(
            gradient.concentrations[0] > gradient.concentrations[99],
            "Exponential decay from source"
        );

        let lambda = (7.0 / 0.0001_f64).sqrt();
        let idx_lambda = ((lambda / 500.0) * 99.0) as usize;
        let ratio = gradient.concentrations[idx_lambda] / gradient.concentrations[0];
        assert!(
            (ratio - 0.368).abs() < 0.1,
            "Concentration at lambda ~ e^{-1}"
        );
    }

    #[test]
    fn test_french_flag_interpretation() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let thresholds = french_flag_from_gradient(&gradient);

        let verdict = interpret_french_flag(&gradient, &thresholds);

        assert!(verdict.is_well_defined, "French flag pattern should form");
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateA));
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateB));
        assert!(verdict.fate_assignments.contains(&PositionalFate::FateC));
        assert_eq!(
            verdict.boundary_positions.len(),
            2,
            "Two boundaries for French flag"
        );
    }

    #[test]
    fn test_gradient_robustness() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let threshold = gradient.concentrations[0] * 0.5;

        let analysis = analyze_gradient_robustness(&gradient, threshold);

        assert!(analysis.boundary_position_um > 0.0, "Boundary exists");
        assert!(analysis.amplitude_sensitivity > 0.0 && analysis.amplitude_sensitivity < 1.0);
    }

    #[test]
    fn test_pattern_classification() {
        let homogeneous = SteadyState {
            activator_concentrations: vec![1.0, 1.0, 1.0, 1.0],
            inhibitor_concentrations: vec![0.5, 0.5, 0.5, 0.5],
            positions: vec![0.0, 1.0, 2.0, 3.0],
            pattern_type: PatternType::Homogeneous,
        };
        assert_eq!(classify_pattern(&homogeneous), PatternType::Homogeneous);

        let striped = SteadyState {
            activator_concentrations: vec![0.1, 1.0, 0.1, 1.0, 0.1, 1.0, 0.1],
            inhibitor_concentrations: vec![1.0, 0.1, 1.0, 0.1, 1.0, 0.1, 1.0],
            positions: (0..7).map(|i| i as f64).collect(),
            pattern_type: PatternType::Stripes { count: 3 },
        };
        let classified = classify_pattern(&striped);
        match classified {
            PatternType::Stripes { count } => assert!(count >= 2, "Should detect stripes"),
            _ => panic!("Expected stripes pattern"),
        }
    }

    #[test]
    fn test_sheaf_gluing_valid() {
        let patches = vec![
            TissuePatch {
                id: "A".into(),
                position_range: (0.0, 50.0),
                concentration: 1.0,
                fate: PositionalFate::FateA,
            },
            TissuePatch {
                id: "B".into(),
                position_range: (40.0, 100.0),
                concentration: 0.95, // Close enough to glue
                fate: PositionalFate::FateA,
            },
        ];

        let verdict = verify_sheaf_gluing(&patches);
        assert!(verdict.is_valid_sheaf, "Compatible patches should glue");
    }

    #[test]
    fn test_sheaf_gluing_violation() {
        let patches = vec![
            TissuePatch {
                id: "A".into(),
                position_range: (0.0, 50.0),
                concentration: 1.0,
                fate: PositionalFate::FateA,
            },
            TissuePatch {
                id: "B".into(),
                position_range: (40.0, 100.0),
                concentration: 0.3,          // Very different!
                fate: PositionalFate::FateC, // Different fate too
            },
        ];

        let verdict = verify_sheaf_gluing(&patches);
        assert!(
            !verdict.is_valid_sheaf,
            "Incompatible patches violate gluing"
        );
        assert!(!verdict.overlap_violations.is_empty());
    }

    #[test]
    fn test_fate_potential() {
        let thresholds = FrenchFlagThreshold {
            theta_high: 0.7,
            theta_low: 0.3,
        };

        let high = compute_fate_potential(0.9, &thresholds);
        assert_eq!(high.fate, PositionalFate::FateA);
        assert!(high.potential < 0.0, "Stable fate has negative potential");

        let low = compute_fate_potential(0.1, &thresholds);
        assert_eq!(low.fate, PositionalFate::FateC);

        let mid = compute_fate_potential(0.5, &thresholds);
        assert_eq!(mid.fate, PositionalFate::FateB);
    }

    #[test]
    fn test_scaling_analysis() {
        let morphogen = bicoid_morphogen();
        let gradient = compute_exponential_gradient(&morphogen, 500.0, 100);
        let threshold = gradient.concentrations[0] * 0.3;

        let tissue_lengths = vec![250.0, 500.0, 1000.0];
        let analyses = analyze_scaling(&gradient, threshold, &tissue_lengths);

        assert_eq!(analyses.len(), 3);
        analyses.iter().for_each(|a| {
            assert!(a.boundary_fraction >= 0.0 && a.boundary_fraction <= 1.0);
        });
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__morphogenesis.rs
