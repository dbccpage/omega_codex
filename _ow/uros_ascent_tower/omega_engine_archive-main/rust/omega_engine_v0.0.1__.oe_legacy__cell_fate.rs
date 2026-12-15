
use super::landscape_topology::{Attractor, GeneExpressionState, SaddlePoint};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BifurcationType {
    Pitchfork,

    SaddleNode,

    Transcritical,

    Hopf,

    PeriodDoubling,

    None,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BifurcationEvent {
    pub bifurcation_type: BifurcationType,
    pub parameter_value: f64,
    pub parameter_name: String,
    pub attractors_before: Vec<String>,
    pub attractors_after: Vec<String>,
    pub bifurcation_point: GeneExpressionState,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FateDecision {
    pub source_fate: String,
    pub target_fate: String,
    pub mechanism: FateMechanism,
    pub commitment: CommitmentLevel,
    pub barrier_height: Option<f64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FateMechanism {
    Bifurcation(BifurcationType),
    Stochastic,
    Reprogramming,
    Division,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CommitmentLevel {
    Reversible,
    Primed,
    Committed,
    Terminal,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StochasticSwitch {
    pub source: String,
    pub target: String,
    pub barrier_height: f64,
    pub noise_intensity: f64,
    pub escape_rate: f64,
    pub mean_switching_time: f64,
}

pub fn compute_kramers_rate(
    barrier_height: f64,
    noise_intensity: f64,
    attempt_frequency: f64,
) -> f64 {
    (noise_intensity > 0.0)
        .then(|| attempt_frequency * (-barrier_height / noise_intensity).exp())
        .unwrap_or(0.0)
}

pub fn analyze_stochastic_switch(
    source: &Attractor,
    target: &Attractor,
    saddle: &SaddlePoint,
    noise_intensity: f64,
) -> StochasticSwitch {
    let barrier_height = saddle.barrier_height;

    let attempt_frequency = source.stability.abs().max(0.1);

    let escape_rate = compute_kramers_rate(barrier_height, noise_intensity, attempt_frequency);

    let mean_switching_time = (escape_rate > 1e-300)
        .then(|| 1.0 / escape_rate)
        .unwrap_or(f64::INFINITY);

    StochasticSwitch {
        source: source.id.clone(),
        target: target.id.clone(),
        barrier_height,
        noise_intensity,
        escape_rate,
        mean_switching_time,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ReprogrammingEvent {
    pub initial_fate: String,
    pub target_fate: String,
    pub factors: Vec<ReprogrammingFactor>,
    pub original_barrier: f64,
    pub reduced_barrier: f64,
    pub efficiency: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ReprogrammingFactor {
    pub name: String,
    pub expression_level: f64,
    pub barrier_reduction_coefficient: f64,
}

pub fn compute_reprogramming_barrier(
    original_barrier: f64,
    factors: &[ReprogrammingFactor],
) -> f64 {
    let reduction: f64 = factors
        .iter()
        .map(|f| f.barrier_reduction_coefficient * f.expression_level)
        .sum();

    (original_barrier - reduction).max(0.0)
}

pub fn estimate_reprogramming_efficiency(
    original_barrier: f64,
    factors: &[ReprogrammingFactor],
    noise_intensity: f64,
    reprogramming_time: f64,
) -> ReprogrammingEvent {
    let initial_fate = "differentiated".to_string();
    let target_fate = "pluripotent".to_string();

    let reduced_barrier = compute_reprogramming_barrier(original_barrier, factors);

    let escape_rate = compute_kramers_rate(reduced_barrier, noise_intensity, 1.0);

    let efficiency = 1.0 - (-escape_rate * reprogramming_time).exp();

    ReprogrammingEvent {
        initial_fate,
        target_fate,
        factors: factors.to_vec(),
        original_barrier,
        reduced_barrier,
        efficiency,
    }
}

pub fn detect_bifurcation_type(
    eigenvalue_before: &[f64],
    eigenvalue_after: &[f64],
) -> BifurcationType {
    let before_neg: usize = eigenvalue_before.iter().filter(|&&e| e < 0.0).count();
    let after_neg: usize = eigenvalue_after.iter().filter(|&&e| e < 0.0).count();

    (before_neg == after_neg)
        .then(|| BifurcationType::None)
        .unwrap_or_else(|| {
            BifurcationType::SaddleNode
        })
}

pub fn analyze_fate_decision(
    source: &Attractor,
    target: &Attractor,
    saddle: Option<&SaddlePoint>,
    noise_intensity: f64,
) -> FateDecision {
    saddle
        .map(|s| {
            let barrier_height = s.barrier_height;

            let commitment = match barrier_height {
                b if b < 0.5 => CommitmentLevel::Reversible,
                b if b < 2.0 => CommitmentLevel::Primed,
                b if b < 5.0 => CommitmentLevel::Committed,
                _ => CommitmentLevel::Terminal,
            };

            FateDecision {
                source_fate: source.id.clone(),
                target_fate: target.id.clone(),
                mechanism: FateMechanism::Stochastic,
                commitment,
                barrier_height: Some(barrier_height),
            }
        })
        .unwrap_or_else(|| {
            FateDecision {
                source_fate: source.id.clone(),
                target_fate: target.id.clone(),
                mechanism: FateMechanism::Bifurcation(BifurcationType::SaddleNode),
                commitment: CommitmentLevel::Terminal,
                barrier_height: None,
            }
        })
}

#[derive(Debug, Clone, PartialEq)]
pub struct FateVerdict {
    pub is_favorable: bool,
    pub transition_rate: f64,
    pub waiting_time: f64,
    pub is_reversible: bool,
    pub directionality_ratio: f64,
    pub h1_obstruction: f64,
}

pub fn compute_fate_verdict(forward: &StochasticSwitch, reverse: &StochasticSwitch) -> FateVerdict {
    let is_favorable = forward.escape_rate > reverse.escape_rate;

    let transition_rate = forward.escape_rate;
    let waiting_time = forward.mean_switching_time;

    let is_reversible = reverse.escape_rate > 1e-10 * forward.escape_rate;

    let directionality_ratio = (reverse.escape_rate > 1e-300)
        .then(|| forward.escape_rate / reverse.escape_rate)
        .unwrap_or(f64::INFINITY);

    let h1_obstruction = forward.barrier_height;

    FateVerdict {
        is_favorable,
        transition_rate,
        waiting_time,
        is_reversible,
        directionality_ratio,
        h1_obstruction,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BifurcationDiagramPoint {
    pub parameter: f64,
    pub stable_states: Vec<GeneExpressionState>,
    pub unstable_states: Vec<GeneExpressionState>,
    pub num_attractors: usize,
}

pub fn generate_bifurcation_diagram(
    force_field: &dyn Fn(f64, &[f64]) -> Vec<f64>,
    parameter_range: (f64, f64),
    resolution: usize,
    initial_states: &[GeneExpressionState],
    max_steps: usize,
    step_size: f64,
    tolerance: f64,
) -> Vec<BifurcationDiagramPoint> {
    let dp = (parameter_range.1 - parameter_range.0) / resolution as f64;

    (0..=resolution)
        .map(|i| {
            let param = parameter_range.0 + (i as f64) * dp;

            let f_param = |x: &[f64]| force_field(param, x);

            let attractors: Vec<GeneExpressionState> = initial_states
                .iter()
                .filter_map(|init| {
                    find_fixed_point(&f_param, init, max_steps, step_size, tolerance)
                })
                .collect();

            let stable_states = deduplicate_states(&attractors, tolerance * 10.0);
            let num_attractors = stable_states.len();

            BifurcationDiagramPoint {
                parameter: param,
                stable_states,
                unstable_states: vec![], // Would need saddle detection
                num_attractors,
            }
        })
        .collect()
}

fn find_fixed_point(
    force: &dyn Fn(&[f64]) -> Vec<f64>,
    initial: &GeneExpressionState,
    max_steps: usize,
    step_size: f64,
    tolerance: f64,
) -> Option<GeneExpressionState> {
    let (final_state, converged) = (0..max_steps)
        .try_fold((initial.levels.clone(), false), |(state, _converged), _| {
            let f = force(&state);
            let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();

            (f_norm < tolerance)
                .then(|| Err((state.clone(), true)))
                .unwrap_or_else(|| {
                    let new_state: Vec<f64> = state
                        .iter()
                        .zip(f.iter())
                        .map(|(xi, fi)| xi + step_size * fi)
                        .collect();
                    Ok((new_state, false))
                })
        })
        .unwrap_or_else(|conv| conv);

    converged.then(|| GeneExpressionState::new(final_state))
}

fn deduplicate_states(states: &[GeneExpressionState], tolerance: f64) -> Vec<GeneExpressionState> {
    states.iter().fold(Vec::new(), |mut unique, state| {
        let is_duplicate = unique
            .iter()
            .any(|existing: &GeneExpressionState| existing.distance(state) < tolerance);

        (!is_duplicate).then(|| unique.push(state.clone()));

        unique
    })
}

pub fn detect_bifurcation_points(diagram: &[BifurcationDiagramPoint]) -> Vec<f64> {
    diagram
        .windows(2)
        .filter_map(|window| {
            let change = window[0].num_attractors != window[1].num_attractors;
            change.then(|| (window[0].parameter + window[1].parameter) / 2.0)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kramers_rate_basic() {
        let rate = compute_kramers_rate(1.0, 1.0, 1.0);
        assert!(
            (rate - (-1.0_f64).exp()).abs() < 1e-10,
            "Kramers rate mismatch: {}",
            rate
        );
    }

    #[test]
    fn test_kramers_rate_high_barrier() {
        let rate_low = compute_kramers_rate(1.0, 1.0, 1.0);
        let rate_high = compute_kramers_rate(5.0, 1.0, 1.0);
        assert!(
            rate_high < rate_low,
            "Higher barrier should give lower rate: {} vs {}",
            rate_high,
            rate_low
        );
    }

    #[test]
    fn test_kramers_rate_high_noise() {
        let rate_low_noise = compute_kramers_rate(2.0, 0.5, 1.0);
        let rate_high_noise = compute_kramers_rate(2.0, 2.0, 1.0);
        assert!(
            rate_high_noise > rate_low_noise,
            "Higher noise should give higher rate: {} vs {}",
            rate_high_noise,
            rate_low_noise
        );
    }

    #[test]
    fn test_kramers_rate_zero_noise() {
        let rate = compute_kramers_rate(1.0, 0.0, 1.0);
        assert_eq!(rate, 0.0, "Zero noise should give zero rate");
    }

    #[test]
    fn test_analyze_stochastic_switch() {
        let source = Attractor {
            id: "A".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let target = Attractor {
            id: "B".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let saddle = SaddlePoint {
            id: "S".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 1.0,
            barrier_height: 2.0,
            morse_index: 1,
            connects: ("A".to_string(), "B".to_string()),
        };

        let switch = analyze_stochastic_switch(&source, &target, &saddle, 1.0);

        assert_eq!(switch.source, "A");
        assert_eq!(switch.target, "B");
        assert_eq!(switch.barrier_height, 2.0);
        assert!(switch.escape_rate > 0.0, "Escape rate should be positive");
        assert!(
            switch.mean_switching_time > 0.0,
            "Switching time should be positive"
        );
    }

    #[test]
    fn test_barrier_reduction() {
        let original_barrier = 5.0;
        let factors = vec![
            ReprogrammingFactor {
                name: "Oct4".to_string(),
                expression_level: 1.0,
                barrier_reduction_coefficient: 1.0,
            },
            ReprogrammingFactor {
                name: "Sox2".to_string(),
                expression_level: 1.0,
                barrier_reduction_coefficient: 1.0,
            },
        ];

        let reduced = compute_reprogramming_barrier(original_barrier, &factors);
        assert_eq!(reduced, 3.0, "Barrier should be reduced by 2.0");
    }

    #[test]
    fn test_barrier_cannot_go_negative() {
        let original_barrier = 2.0;
        let factors = vec![ReprogrammingFactor {
            name: "Superactivator".to_string(),
            expression_level: 1.0,
            barrier_reduction_coefficient: 5.0,
        }];

        let reduced = compute_reprogramming_barrier(original_barrier, &factors);
        assert_eq!(reduced, 0.0, "Barrier should not go negative");
    }

    #[test]
    fn test_reprogramming_efficiency() {
        let event = estimate_reprogramming_efficiency(
            5.0, // original barrier
            &[ReprogrammingFactor {
                name: "OSKM".to_string(),
                expression_level: 1.0,
                barrier_reduction_coefficient: 4.0,
            }],
            1.0,  // noise intensity
            10.0, // reprogramming time
        );

        assert!(
            event.reduced_barrier < event.original_barrier,
            "Barrier should be reduced"
        );
        assert!(
            event.efficiency > 0.0 && event.efficiency <= 1.0,
            "Efficiency should be in (0,1]: {}",
            event.efficiency
        );
    }

    #[test]
    fn test_fate_decision_with_saddle() {
        let source = Attractor {
            id: "stem".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: Some("stem_cell".to_string()),
        };

        let target = Attractor {
            id: "neuron".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: Some("neuron".to_string()),
        };

        let saddle = SaddlePoint {
            id: "transition".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 1.0,
            barrier_height: 3.0,
            morse_index: 1,
            connects: ("stem".to_string(), "neuron".to_string()),
        };

        let decision = analyze_fate_decision(&source, &target, Some(&saddle), 1.0);

        assert_eq!(decision.source_fate, "stem");
        assert_eq!(decision.target_fate, "neuron");
        assert_eq!(decision.commitment, CommitmentLevel::Committed);
        assert_eq!(decision.barrier_height, Some(3.0));
    }

    #[test]
    fn test_commitment_levels() {
        let source = Attractor {
            id: "A".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let target = Attractor {
            id: "B".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let low_saddle = SaddlePoint {
            id: "s1".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 0.3,
            barrier_height: 0.3,
            morse_index: 1,
            connects: ("A".to_string(), "B".to_string()),
        };
        let low_decision = analyze_fate_decision(&source, &target, Some(&low_saddle), 1.0);
        assert_eq!(low_decision.commitment, CommitmentLevel::Reversible);

        let high_saddle = SaddlePoint {
            id: "s2".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 10.0,
            barrier_height: 10.0,
            morse_index: 1,
            connects: ("A".to_string(), "B".to_string()),
        };
        let high_decision = analyze_fate_decision(&source, &target, Some(&high_saddle), 1.0);
        assert_eq!(high_decision.commitment, CommitmentLevel::Terminal);
    }

    #[test]
    fn test_fate_verdict_favorable() {
        let forward = StochasticSwitch {
            source: "A".to_string(),
            target: "B".to_string(),
            barrier_height: 1.0,
            noise_intensity: 1.0,
            escape_rate: 0.1,
            mean_switching_time: 10.0,
        };

        let reverse = StochasticSwitch {
            source: "B".to_string(),
            target: "A".to_string(),
            barrier_height: 2.0,
            noise_intensity: 1.0,
            escape_rate: 0.01,
            mean_switching_time: 100.0,
        };

        let verdict = compute_fate_verdict(&forward, &reverse);

        assert!(verdict.is_favorable, "Forward should be favorable");
        assert!(verdict.is_reversible, "Should be reversible");
        assert!(
            verdict.directionality_ratio > 1.0,
            "Should be biased forward"
        );
    }

    #[test]
    fn test_detect_no_bifurcation() {
        let before = vec![-1.0, -2.0]; // Both stable
        let after = vec![-1.1, -2.1]; // Still both stable

        let bif_type = detect_bifurcation_type(&before, &after);
        assert_eq!(bif_type, BifurcationType::None);
    }

    #[test]
    fn test_detect_saddle_node() {
        let before = vec![-1.0, -2.0]; // Both stable
        let after = vec![0.5, -2.1]; // One became unstable

        let bif_type = detect_bifurcation_type(&before, &after);
        assert_eq!(bif_type, BifurcationType::SaddleNode);
    }

    #[test]
    fn test_bifurcation_diagram_pitchfork() {
        let force = |mu: f64, x: &[f64]| vec![mu * x[0] - x[0].powi(3)];

        let initial_states = vec![
            GeneExpressionState::new(vec![-1.0]),
            GeneExpressionState::new(vec![0.0]),
            GeneExpressionState::new(vec![1.0]),
        ];

        let diagram = generate_bifurcation_diagram(
            &force,
            (-1.0, 1.0), // mu range
            20,          // resolution
            &initial_states,
            100,
            0.01,
            1e-4,
        );

        let bifurcation_points = detect_bifurcation_points(&diagram);
        assert!(
            !bifurcation_points.is_empty(),
            "Should detect bifurcation point"
        );

        let first_bif = bifurcation_points[0];
        assert!(
            first_bif.abs() < 0.5,
            "Bifurcation should be near mu=0: {}",
            first_bif
        );
    }

    #[test]
    fn test_deduplicate_states() {
        let states = vec![
            GeneExpressionState::new(vec![0.0, 0.0]),
            GeneExpressionState::new(vec![0.001, 0.0]),
            GeneExpressionState::new(vec![1.0, 1.0]),
        ];

        let unique = deduplicate_states(&states, 0.1);
        assert_eq!(unique.len(), 2, "Should have 2 unique states");
    }
}
