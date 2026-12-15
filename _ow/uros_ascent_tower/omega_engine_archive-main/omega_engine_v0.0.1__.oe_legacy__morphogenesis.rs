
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
