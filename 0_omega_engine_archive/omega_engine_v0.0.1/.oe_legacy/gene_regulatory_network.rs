
use super::landscape_topology::GeneExpressionState;

#[derive(Debug, Clone, PartialEq)]
pub struct Gene {
    pub id: String,
    pub name: String,
    pub degradation_rate: f64,
    pub basal_rate: f64,
    pub max_rate: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InteractionType {
    Activation,
    Repression,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Interaction {
    pub regulator: String,
    pub target: String,
    pub interaction_type: InteractionType,
    pub hill: HillParameters,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HillParameters {
    pub k_half: f64,
    pub n_hill: f64,
    pub fold_change: f64,
}

impl HillParameters {
    pub fn strong_activation() -> Self {
        Self {
            k_half: 0.5,
            n_hill: 4.0,
            fold_change: 10.0,
        }
    }

    pub fn strong_repression() -> Self {
        Self {
            k_half: 0.5,
            n_hill: 4.0,
            fold_change: 10.0,
        }
    }
}

pub fn hill_activation(x: f64, k_half: f64, n_hill: f64, v_max: f64) -> f64 {
    let x_n = x.powf(n_hill);
    let k_n = k_half.powf(n_hill);
    v_max * x_n / (k_n + x_n)
}

pub fn hill_repression(x: f64, k_half: f64, n_hill: f64, v_max: f64) -> f64 {
    let k_n = k_half.powf(n_hill);
    let x_n = x.powf(n_hill);
    v_max * k_n / (k_n + x_n)
}

pub fn combined_regulation(
    state: &[f64],
    target_gene_idx: usize,
    activators: &[(usize, HillParameters)],
    repressors: &[(usize, HillParameters)],
    basal: f64,
    max_rate: f64,
) -> f64 {
    let activation_factor: f64 = activators
        .iter()
        .map(|(reg_idx, hill)| {
            let x = state[*reg_idx].max(0.0);
            hill_activation(x, hill.k_half, hill.n_hill, 1.0)
        })
        .fold(1.0, |acc, a| acc * a.max(0.001));

    let repression_factor: f64 = repressors
        .iter()
        .map(|(reg_idx, hill)| {
            let x = state[*reg_idx].max(0.0);
            hill_repression(x, hill.k_half, hill.n_hill, 1.0)
        })
        .fold(1.0, |acc, r| acc * r);

    basal + max_rate * activation_factor * repression_factor
}

#[derive(Debug, Clone, PartialEq)]
pub enum NetworkMotif {
    ToggleSwitch {
        gene_a: String,
        gene_b: String,
        hill_ab: HillParameters,
        hill_ba: HillParameters,
    },

    Repressilator {
        genes: [String; 3],
        hill: HillParameters,
    },

    FeedforwardLoop {
        input: String,
        intermediate: String,
        output: String,
        coherence: LoopCoherence,
    },

    Autoregulation {
        gene: String,
        regulation_type: InteractionType,
        hill: HillParameters,
    },

    Generic { genes: Vec<String> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopCoherence {
    Coherent,
    Incoherent,
}

pub fn toggle_switch_dynamics(
    state: &[f64],
    hill_ab: &HillParameters,
    hill_ba: &HillParameters,
    gamma: f64,
) -> Vec<f64> {
    let a = state[0].max(0.0);
    let b = state[1].max(0.0);

    let da = hill_repression(b, hill_ab.k_half, hill_ab.n_hill, hill_ab.fold_change) - gamma * a;

    let db = hill_repression(a, hill_ba.k_half, hill_ba.n_hill, hill_ba.fold_change) - gamma * b;

    vec![da, db]
}

pub fn toggle_switch_attractors(
    hill_ab: &HillParameters,
    hill_ba: &HillParameters,
    gamma: f64,
) -> Vec<GeneExpressionState> {

    let initial_conditions = vec![
        vec![0.1, 0.9], // Near A-low, B-high
        vec![0.9, 0.1], // Near A-high, B-low
        vec![0.5, 0.5], // Symmetric
    ];

    initial_conditions
        .iter()
        .filter_map(|init| {
            let (final_state, converged) = (0..1000)
                .try_fold((init.clone(), false), |(state, _), _| {
                    let f = toggle_switch_dynamics(&state, hill_ab, hill_ba, gamma);
                    let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();

                    (f_norm < 1e-6)
                        .then(|| Err((state.clone(), true)))
                        .unwrap_or_else(|| {
                            let new_state: Vec<f64> = state
                                .iter()
                                .zip(f.iter())
                                .map(|(xi, fi)| (xi + 0.01 * fi).max(0.0))
                                .collect();
                            Ok((new_state, false))
                        })
                })
                .unwrap_or_else(|conv| conv);

            converged.then(|| GeneExpressionState::new(final_state))
        })
        .collect()
}

pub fn repressilator_dynamics(state: &[f64], hill: &HillParameters, gamma: f64) -> Vec<f64> {
    let a = state[0].max(0.0);
    let b = state[1].max(0.0);
    let c = state[2].max(0.0);

    let da = hill_repression(c, hill.k_half, hill.n_hill, hill.fold_change) - gamma * a;

    let db = hill_repression(a, hill.k_half, hill.n_hill, hill.fold_change) - gamma * b;

    let dc = hill_repression(b, hill.k_half, hill.n_hill, hill.fold_change) - gamma * c;

    vec![da, db, dc]
}

pub fn repressilator_oscillation_criterion(hill: &HillParameters, gamma: f64) -> bool {
    hill.n_hill > 1.0 && hill.fold_change > gamma * hill.k_half
}

pub fn detect_repressilator_oscillation(
    hill: &HillParameters,
    gamma: f64,
    simulation_steps: usize,
) -> OscillationVerdict {
    let initial = vec![0.5, 0.1, 0.8]; // Asymmetric initial condition
    let dt = 0.1;

    let trajectory: Vec<Vec<f64>> =
        (0..simulation_steps).fold(vec![initial.clone()], |mut traj, _| {
            let state = traj.last().unwrap();
            let f = repressilator_dynamics(state, hill, gamma);
            let next: Vec<f64> = state
                .iter()
                .zip(f.iter())
                .map(|(xi, fi)| (xi + dt * fi).max(0.0))
                .collect();
            traj.push(next);
            traj
        });

    let a_values: Vec<f64> = trajectory.iter().map(|s| s[0]).collect();

    let peaks: Vec<usize> = a_values
        .windows(3)
        .enumerate()
        .filter_map(|(i, w)| (w[1] > w[0] && w[1] > w[2]).then(|| i + 1))
        .collect();

    let is_oscillating = peaks.len() >= 3;

    let period = (peaks.len() >= 2)
        .then(|| {
            let intervals: Vec<f64> = peaks
                .windows(2)
                .map(|w| (w[1] - w[0]) as f64 * dt)
                .collect();
            intervals.iter().sum::<f64>() / intervals.len() as f64
        })
        .unwrap_or(0.0);

    let amplitude = a_values
        .iter()
        .fold((f64::MAX, f64::MIN), |(min, max), &v| {
            (min.min(v), max.max(v))
        });
    let oscillation_amplitude = amplitude.1 - amplitude.0;

    OscillationVerdict {
        is_oscillating,
        period,
        amplitude: oscillation_amplitude,
        num_peaks_detected: peaks.len(),
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct OscillationVerdict {
    pub is_oscillating: bool,
    pub period: f64,
    pub amplitude: f64,
    pub num_peaks_detected: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct GRNTopology {
    pub genes: Vec<Gene>,
    pub interactions: Vec<Interaction>,
    pub motifs: Vec<NetworkMotif>,
}

impl GRNTopology {
    pub fn new() -> Self {
        Self {
            genes: Vec::new(),
            interactions: Vec::new(),
            motifs: Vec::new(),
        }
    }

    pub fn add_gene(&mut self, gene: Gene) {
        self.genes.push(gene);
    }

    pub fn add_interaction(&mut self, interaction: Interaction) {
        self.interactions.push(interaction);
    }

    pub fn num_genes(&self) -> usize {
        self.genes.len()
    }

    pub fn num_interactions(&self) -> usize {
        self.interactions.len()
    }

    pub fn gene_index(&self, id: &str) -> Option<usize> {
        self.genes.iter().position(|g| g.id == id)
    }

    pub fn force_field(&self, state: &[f64]) -> Vec<f64> {
        self.genes
            .iter()
            .enumerate()
            .map(|(i, gene)| {
                let (activators, repressors): (Vec<_>, Vec<_>) = self
                    .interactions
                    .iter()
                    .filter(|int| int.target == gene.id)
                    .partition(|int| int.interaction_type == InteractionType::Activation);

                let act_params: Vec<_> = activators
                    .iter()
                    .filter_map(|int| {
                        self.gene_index(&int.regulator)
                            .map(|idx| (idx, int.hill.clone()))
                    })
                    .collect();

                let rep_params: Vec<_> = repressors
                    .iter()
                    .filter_map(|int| {
                        self.gene_index(&int.regulator)
                            .map(|idx| (idx, int.hill.clone()))
                    })
                    .collect();

                let production = combined_regulation(
                    state,
                    i,
                    &act_params,
                    &rep_params,
                    gene.basal_rate,
                    gene.max_rate,
                );

                let degradation = gene.degradation_rate * state[i].max(0.0);

                production - degradation
            })
            .collect()
    }
}

impl Default for GRNTopology {
    fn default() -> Self {
        Self::new()
    }
}

pub fn detect_motifs(grn: &GRNTopology) -> Vec<NetworkMotif> {
    let mut motifs = Vec::new();

    motifs.extend(detect_toggle_switches(grn));

    motifs.extend(detect_autoregulation(grn));

    motifs
}

fn detect_toggle_switches(grn: &GRNTopology) -> Vec<NetworkMotif> {
    grn.interactions
        .iter()
        .filter(|int_ab| int_ab.interaction_type == InteractionType::Repression)
        .filter_map(|int_ab| {
            grn.interactions
                .iter()
                .find(|int_ba| {
                    int_ba.regulator == int_ab.target
                        && int_ba.target == int_ab.regulator
                        && int_ba.interaction_type == InteractionType::Repression
                })
                .map(|int_ba| NetworkMotif::ToggleSwitch {
                    gene_a: int_ab.regulator.clone(),
                    gene_b: int_ab.target.clone(),
                    hill_ab: int_ab.hill.clone(),
                    hill_ba: int_ba.hill.clone(),
                })
        })
        .collect()
}

fn detect_autoregulation(grn: &GRNTopology) -> Vec<NetworkMotif> {
    grn.interactions
        .iter()
        .filter(|int| int.regulator == int.target)
        .map(|int| NetworkMotif::Autoregulation {
            gene: int.regulator.clone(),
            regulation_type: int.interaction_type,
            hill: int.hill.clone(),
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq)]
pub struct MultistabilityAnalysis {
    pub num_attractors: usize,
    pub attractors: Vec<GeneExpressionState>,
    pub is_bistable: bool,
    pub is_tristable: bool,
    pub positive_feedback_loops: usize,
}

pub fn analyze_multistability(grn: &GRNTopology, num_samples: usize) -> MultistabilityAnalysis {
    let positive_feedback_loops = count_positive_loops(grn);

    let attractors = find_grn_attractors(grn, num_samples);

    let unique_attractors = deduplicate_attractors(&attractors, 0.1);

    let num_attractors = unique_attractors.len();
    let is_bistable = num_attractors == 2;
    let is_tristable = num_attractors == 3;

    MultistabilityAnalysis {
        num_attractors,
        attractors: unique_attractors,
        is_bistable,
        is_tristable,
        positive_feedback_loops,
    }
}

fn count_positive_loops(grn: &GRNTopology) -> usize {
    let self_activation = grn
        .interactions
        .iter()
        .filter(|int| {
            int.regulator == int.target && int.interaction_type == InteractionType::Activation
        })
        .count();

    let mutual_activation = grn
        .interactions
        .iter()
        .filter(|int_ab| int_ab.interaction_type == InteractionType::Activation)
        .filter(|int_ab| {
            grn.interactions.iter().any(|int_ba| {
                int_ba.regulator == int_ab.target
                    && int_ba.target == int_ab.regulator
                    && int_ba.interaction_type == InteractionType::Activation
            })
        })
        .count()
        / 2; // Divide by 2 to avoid double-counting

    let mutual_repression = grn
        .interactions
        .iter()
        .filter(|int_ab| int_ab.interaction_type == InteractionType::Repression)
        .filter(|int_ab| {
            grn.interactions.iter().any(|int_ba| {
                int_ba.regulator == int_ab.target
                    && int_ba.target == int_ab.regulator
                    && int_ba.interaction_type == InteractionType::Repression
            })
        })
        .count()
        / 2;

    self_activation + mutual_activation + mutual_repression
}

fn find_grn_attractors(grn: &GRNTopology, num_samples: usize) -> Vec<GeneExpressionState> {
    let n = grn.num_genes();
    (n == 0).then(Vec::new).unwrap_or_else(|| {
        (0..num_samples)
            .filter_map(|seed| {
                let initial: Vec<f64> = (0..n)
                    .map(|i| {
                        let x = ((seed * 7919 + i * 6971) % 1000) as f64 / 1000.0;
                        x
                    })
                    .collect();

                simulate_to_attractor(grn, &initial, 1000, 0.1, 1e-4)
            })
            .collect()
    })
}

fn simulate_to_attractor(
    grn: &GRNTopology,
    initial: &[f64],
    max_steps: usize,
    dt: f64,
    tolerance: f64,
) -> Option<GeneExpressionState> {
    let (final_state, converged) = (0..max_steps)
        .try_fold((initial.to_vec(), false), |(state, _), _| {
            let f = grn.force_field(&state);
            let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();

            (f_norm < tolerance)
                .then(|| Err((state.clone(), true)))
                .unwrap_or_else(|| {
                    let new_state: Vec<f64> = state
                        .iter()
                        .zip(f.iter())
                        .map(|(xi, fi)| (xi + dt * fi).max(0.0))
                        .collect();
                    Ok((new_state, false))
                })
        })
        .unwrap_or_else(|conv| conv);

    converged.then(|| GeneExpressionState::new(final_state))
}

fn deduplicate_attractors(
    attractors: &[GeneExpressionState],
    tolerance: f64,
) -> Vec<GeneExpressionState> {
    attractors.iter().fold(Vec::new(), |mut unique, attr| {
        let is_duplicate = unique
            .iter()
            .any(|existing: &GeneExpressionState| existing.distance(attr) < tolerance);

        (!is_duplicate).then(|| unique.push(attr.clone()));

        unique
    })
}

#[derive(Debug, Clone, PartialEq)]
pub struct MotifVerdict {
    pub num_toggle_switches: usize,
    pub num_autoregulation: usize,
    pub num_feedforward_loops: usize,
    pub total_positive_loops: usize,
    pub can_be_multistable: bool,
    pub can_oscillate: bool,
}

pub fn analyze_motifs(grn: &GRNTopology) -> MotifVerdict {
    let motifs = detect_motifs(grn);

    let num_toggle_switches = motifs
        .iter()
        .filter(|m| matches!(m, NetworkMotif::ToggleSwitch { .. }))
        .count();

    let num_autoregulation = motifs
        .iter()
        .filter(|m| matches!(m, NetworkMotif::Autoregulation { .. }))
        .count();

    let num_feedforward_loops = motifs
        .iter()
        .filter(|m| matches!(m, NetworkMotif::FeedforwardLoop { .. }))
        .count();

    let total_positive_loops = count_positive_loops(grn);

    let can_be_multistable = total_positive_loops > 0;

    let can_oscillate = grn.num_genes() >= 3 && has_negative_loop(grn);

    MotifVerdict {
        num_toggle_switches,
        num_autoregulation,
        num_feedforward_loops,
        total_positive_loops,
        can_be_multistable,
        can_oscillate,
    }
}

fn has_negative_loop(grn: &GRNTopology) -> bool {
    grn.interactions
        .iter()
        .filter(|int| int.interaction_type == InteractionType::Repression)
        .any(|int_ab| {
            grn.interactions
                .iter()
                .filter(|int| int.interaction_type == InteractionType::Repression)
                .filter(|int_bc| int_bc.regulator == int_ab.target)
                .any(|int_bc| {
                    grn.interactions.iter().any(|int_ca| {
                        int_ca.regulator == int_bc.target
                            && int_ca.target == int_ab.regulator
                            && int_ca.interaction_type == InteractionType::Repression
                    })
                })
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hill_activation_zero() {
        let rate = hill_activation(0.0, 0.5, 2.0, 1.0);
        assert!(
            (rate).abs() < 1e-10,
            "Activation at x=0 should be 0: {}",
            rate
        );
    }

    #[test]
    fn test_hill_activation_half() {
        let rate = hill_activation(0.5, 0.5, 2.0, 1.0);
        assert!(
            (rate - 0.5).abs() < 1e-10,
            "Activation at x=K should be v_max/2: {}",
            rate
        );
    }

    #[test]
    fn test_hill_activation_saturation() {
        let rate = hill_activation(100.0, 0.5, 2.0, 1.0);
        assert!(
            (rate - 1.0).abs() < 0.001,
            "Activation at x>>K should be ~v_max: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_zero() {
        let rate = hill_repression(0.0, 0.5, 2.0, 1.0);
        assert!(
            (rate - 1.0).abs() < 1e-10,
            "Repression at x=0 should be v_max: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_half() {
        let rate = hill_repression(0.5, 0.5, 2.0, 1.0);
        assert!(
            (rate - 0.5).abs() < 1e-10,
            "Repression at x=K should be v_max/2: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_saturation() {
        let rate = hill_repression(100.0, 0.5, 2.0, 1.0);
        assert!(rate < 0.001, "Repression at x>>K should be ~0: {}", rate);
    }

    #[test]
    fn test_toggle_switch_bistability() {
        let hill = HillParameters::strong_repression();
        let attractors = toggle_switch_attractors(&hill, &hill, 1.0);

        assert!(
            attractors.len() >= 2,
            "Toggle switch should have >= 2 attractors: {}",
            attractors.len()
        );
    }

    #[test]
    fn test_toggle_switch_symmetry() {
        let hill = HillParameters::strong_repression();
        let attractors = toggle_switch_attractors(&hill, &hill, 1.0);

        attractors.windows(2).for_each(|pair| {
            let diff1 = (pair[0].levels[0] - pair[1].levels[1]).abs();
            let diff2 = (pair[0].levels[1] - pair[1].levels[0]).abs();
            assert!(
                diff1 < 0.5 || diff2 < 0.5,
                "Attractors should show some symmetry"
            );
        });
    }

    #[test]
    fn test_repressilator_oscillation_criterion() {
        let weak_hill = HillParameters {
            k_half: 0.5,
            n_hill: 0.5, // Too low for oscillation
            fold_change: 1.0,
        };
        assert!(
            !repressilator_oscillation_criterion(&weak_hill, 1.0),
            "Weak Hill should not oscillate"
        );

        let strong_hill = HillParameters::strong_repression();
        assert!(
            repressilator_oscillation_criterion(&strong_hill, 1.0),
            "Strong Hill should oscillate"
        );
    }

    #[test]
    fn test_repressilator_oscillation_detection() {
        let hill = HillParameters {
            k_half: 0.5,
            n_hill: 3.0,
            fold_change: 5.0,
        };

        let verdict = detect_repressilator_oscillation(&hill, 1.0, 1000);

        assert!(
            verdict.is_oscillating,
            "Repressilator should oscillate with n=3"
        );
        assert!(verdict.period > 0.0, "Period should be positive");
        assert!(verdict.amplitude > 0.0, "Amplitude should be positive");
    }

    #[test]
    fn test_grn_construction() {
        let mut grn = GRNTopology::new();

        grn.add_gene(Gene {
            id: "A".to_string(),
            name: "Gene A".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.1,
            max_rate: 1.0,
        });

        grn.add_gene(Gene {
            id: "B".to_string(),
            name: "Gene B".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.1,
            max_rate: 1.0,
        });

        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "B".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        assert_eq!(grn.num_genes(), 2);
        assert_eq!(grn.num_interactions(), 1);
        assert_eq!(grn.gene_index("A"), Some(0));
        assert_eq!(grn.gene_index("B"), Some(1));
    }

    #[test]
    fn test_grn_force_field() {
        let mut grn = GRNTopology::new();

        grn.add_gene(Gene {
            id: "A".to_string(),
            name: "Gene A".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.5,
            max_rate: 1.0,
        });

        let state = vec![0.5];
        let force = grn.force_field(&state);

        assert!(
            force[0].abs() < 1e-6,
            "Force at fixed point should be ~0: {}",
            force[0]
        );
    }

    #[test]
    fn test_detect_toggle_switch_motif() {
        let mut grn = GRNTopology::new();

        grn.add_gene(Gene {
            id: "A".to_string(),
            name: "Gene A".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.1,
            max_rate: 1.0,
        });

        grn.add_gene(Gene {
            id: "B".to_string(),
            name: "Gene B".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.1,
            max_rate: 1.0,
        });

        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "B".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        grn.add_interaction(Interaction {
            regulator: "B".to_string(),
            target: "A".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        let motifs = detect_motifs(&grn);

        let num_toggles = motifs
            .iter()
            .filter(|m| matches!(m, NetworkMotif::ToggleSwitch { .. }))
            .count();

        assert!(num_toggles >= 1, "Should detect toggle switch motif");
    }

    #[test]
    fn test_detect_autoregulation() {
        let mut grn = GRNTopology::new();

        grn.add_gene(Gene {
            id: "A".to_string(),
            name: "Gene A".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.1,
            max_rate: 1.0,
        });

        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "A".to_string(),
            interaction_type: InteractionType::Activation,
            hill: HillParameters::strong_activation(),
        });

        let motifs = detect_motifs(&grn);

        let num_autoreg = motifs
            .iter()
            .filter(|m| matches!(m, NetworkMotif::Autoregulation { .. }))
            .count();

        assert!(num_autoreg >= 1, "Should detect autoregulation motif");
    }

    #[test]
    fn test_toggle_switch_bistability_analysis() {
        let mut grn = GRNTopology::new();

        grn.add_gene(Gene {
            id: "A".to_string(),
            name: "Gene A".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.0,
            max_rate: 2.0,
        });

        grn.add_gene(Gene {
            id: "B".to_string(),
            name: "Gene B".to_string(),
            degradation_rate: 1.0,
            basal_rate: 0.0,
            max_rate: 2.0,
        });

        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "B".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        grn.add_interaction(Interaction {
            regulator: "B".to_string(),
            target: "A".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        let analysis = analyze_multistability(&grn, 10);

        assert!(
            analysis.positive_feedback_loops > 0,
            "Toggle switch is a positive loop"
        );
    }

    #[test]
    fn test_motif_verdict_repressilator() {
        let mut grn = GRNTopology::new();

        ["A", "B", "C"].iter().for_each(|id| {
            grn.add_gene(Gene {
                id: id.to_string(),
                name: format!("Gene {}", id),
                degradation_rate: 1.0,
                basal_rate: 0.1,
                max_rate: 1.0,
            });
        });

        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "B".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });
        grn.add_interaction(Interaction {
            regulator: "B".to_string(),
            target: "C".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });
        grn.add_interaction(Interaction {
            regulator: "C".to_string(),
            target: "A".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        let verdict = analyze_motifs(&grn);

        assert!(
            verdict.can_oscillate,
            "Repressilator should be able to oscillate"
        );
    }
}
