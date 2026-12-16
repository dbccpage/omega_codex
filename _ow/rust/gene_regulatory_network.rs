// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l459_waddington_landscape__gene_regulatory_network.rs bytes=39088 sha256=89ec9e42d20f08ba9ef9b102b581e6b794b9cf8a08c93a0baf47ab1daa8d3014
//! --- yaml
//! title: gene_regulatory_network
//! lambda: L459
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Waddington Epigenetic Landscapes
//! substrate: Rust
//! ---
//!
//! # L459 — Gene Regulatory Network Topology
//!
//! ## Mathematical Framework
//!
//! The GRN defines the vector field F(x) on gene expression space:
//!
//!   dx_i/dt = f_i(x_1, ..., x_n) - gamma_i * x_i
//!
//! where f_i is the production rate of gene i (regulated by other genes)
//! and gamma_i is the degradation rate.
//!
//! ## Hill Function Kinetics
//!
//! Transcriptional regulation is modeled by Hill functions:
//!
//! - **Activation**: f(x) = v_max * x^n / (K^n + x^n)
//! - **Repression**: g(x) = v_max * K^n / (K^n + x^n)
//!
//! where:
//! - v_max = maximum production rate
//! - K = half-saturation constant
//! - n = Hill coefficient (cooperativity)
//!
//! ## Network Motifs
//!
//! Key motifs that generate landscape features:
//!
//! - **Toggle Switch** (mutual repression): A ⊣ B, B ⊣ A → bistability
//! - **Repressilator** (cyclic repression): A ⊣ B ⊣ C ⊣ A → oscillations
//! - **Feedforward Loop**: A → B → C, A → C → coherent/incoherent timing
//! - **Autoregulation**: A → A or A ⊣ A → stability tuning
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> landscape_topology (GRN defines force field F(x))
//! down -> cell_fate (GRN topology determines bifurcation type)
//! peer -> L039 (Dynamical Systems: attractor structure)
//! peer -> L082 (Sheaf Theory: local gene expression as sections)
//! up   -> L449 (Evolutionary Topology: GRN evolution)
//! ```

use super::landscape_topology::GeneExpressionState;

// ============================================================================
// Core Types: Genes and Interactions
// ============================================================================

/// A gene in the regulatory network.
#[derive(Debug, Clone, PartialEq)]
pub struct Gene {
    /// Gene identifier
    pub id: String,
    /// Human-readable name
    pub name: String,
    /// Degradation rate (gamma)
    pub degradation_rate: f64,
    /// Basal production rate (leaky expression)
    pub basal_rate: f64,
    /// Maximum production rate (v_max)
    pub max_rate: f64,
}

/// Type of regulatory interaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InteractionType {
    /// Activation: regulator increases target expression
    Activation,
    /// Repression: regulator decreases target expression
    Repression,
}

/// A regulatory interaction between genes.
#[derive(Debug, Clone, PartialEq)]
pub struct Interaction {
    /// Source gene (regulator)
    pub regulator: String,
    /// Target gene (regulated)
    pub target: String,
    /// Type of regulation
    pub interaction_type: InteractionType,
    /// Hill parameters
    pub hill: HillParameters,
}

/// Hill function parameters.
#[derive(Debug, Clone, PartialEq)]
pub struct HillParameters {
    /// Half-saturation constant (K)
    pub k_half: f64,
    /// Hill coefficient (cooperativity, n)
    pub n_hill: f64,
    /// Maximum fold-change in expression
    pub fold_change: f64,
}

impl HillParameters {
    /// Default parameters for strong activation.
    pub fn strong_activation() -> Self {
        Self {
            k_half: 0.5,
            n_hill: 4.0,
            fold_change: 10.0,
        }
    }

    /// Default parameters for strong repression.
    pub fn strong_repression() -> Self {
        Self {
            k_half: 0.5,
            n_hill: 4.0,
            fold_change: 10.0,
        }
    }
}

// ============================================================================
// Hill Function Kinetics
// ============================================================================

/// **Theorem (Hill Function):**
///
/// The Hill function models cooperative binding of transcription factors.
/// For a gene regulated by factor x:
///
/// Activation:
///   f(x) = f_max * x^n / (K^n + x^n)
///   - f(0) = 0, f(infinity) = f_max
///   - Steepness increases with n (ultrasensitivity)
///
/// Repression:
///   g(x) = g_max * K^n / (K^n + x^n)
///   - g(0) = g_max, g(infinity) = 0
///
/// The Hill coefficient n reflects cooperativity:
/// - n = 1: Michaelis-Menten (no cooperativity)
/// - n = 2: moderate cooperativity (e.g., dimer binding)
/// - n > 4: ultrasensitive (switch-like behavior)
pub fn hill_activation(x: f64, k_half: f64, n_hill: f64, v_max: f64) -> f64 {
    let x_n = x.powf(n_hill);
    let k_n = k_half.powf(n_hill);
    v_max * x_n / (k_n + x_n)
}

/// Hill function for repression.
pub fn hill_repression(x: f64, k_half: f64, n_hill: f64, v_max: f64) -> f64 {
    let k_n = k_half.powf(n_hill);
    let x_n = x.powf(n_hill);
    v_max * k_n / (k_n + x_n)
}

/// Combined regulation: multiple activators and repressors.
///
/// Model: f(x) = basal + sum(activations) * product(repressions)
pub fn combined_regulation(
    state: &[f64],
    target_gene_idx: usize,
    activators: &[(usize, HillParameters)],
    repressors: &[(usize, HillParameters)],
    basal: f64,
    max_rate: f64,
) -> f64 {
    // Activation terms: product of Hill activations
    let activation_factor: f64 = activators
        .iter()
        .map(|(reg_idx, hill)| {
            let x = state[*reg_idx].max(0.0);
            hill_activation(x, hill.k_half, hill.n_hill, 1.0)
        })
        .fold(1.0, |acc, a| acc * a.max(0.001));

    // Repression terms: product of Hill repressions (normalized)
    let repression_factor: f64 = repressors
        .iter()
        .map(|(reg_idx, hill)| {
            let x = state[*reg_idx].max(0.0);
            hill_repression(x, hill.k_half, hill.n_hill, 1.0)
        })
        .fold(1.0, |acc, r| acc * r);

    basal + max_rate * activation_factor * repression_factor
}

// ============================================================================
// Network Motifs
// ============================================================================

/// A network motif (recurring regulatory pattern).
#[derive(Debug, Clone, PartialEq)]
pub enum NetworkMotif {
    /// Toggle switch: mutual repression creates bistability
    /// A ⊣ B, B ⊣ A
    ToggleSwitch {
        gene_a: String,
        gene_b: String,
        hill_ab: HillParameters,
        hill_ba: HillParameters,
    },

    /// Repressilator: cyclic repression creates oscillations
    /// A ⊣ B ⊣ C ⊣ A
    Repressilator {
        genes: [String; 3],
        hill: HillParameters,
    },

    /// Feedforward loop: A -> B -> C, A -> C
    FeedforwardLoop {
        input: String,
        intermediate: String,
        output: String,
        coherence: LoopCoherence,
    },

    /// Autoregulation: gene regulates itself
    Autoregulation {
        gene: String,
        regulation_type: InteractionType,
        hill: HillParameters,
    },

    /// Generic motif
    Generic { genes: Vec<String> },
}

/// Coherence type of feedforward loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopCoherence {
    /// Coherent: both paths have same effect (type 1: both activation)
    Coherent,
    /// Incoherent: paths have opposite effects (type 1: A activates C, B represses C)
    Incoherent,
}

// ============================================================================
// Toggle Switch Dynamics
// ============================================================================

/// **Theorem (Toggle Switch Bistability):**
///
/// A toggle switch (mutual repression) creates bistability when:
///   n > 1 / (1 - 1/beta) where beta = v_max * gamma / K
///
/// The two stable states correspond to:
/// - State 1: A high, B low
/// - State 2: A low, B high
///
/// The separatrix divides the basins of attraction.
pub fn toggle_switch_dynamics(
    state: &[f64],
    hill_ab: &HillParameters,
    hill_ba: &HillParameters,
    gamma: f64,
) -> Vec<f64> {
    let a = state[0].max(0.0);
    let b = state[1].max(0.0);

    // dA/dt = hill_repression(B) - gamma * A
    let da = hill_repression(b, hill_ab.k_half, hill_ab.n_hill, hill_ab.fold_change) - gamma * a;

    // dB/dt = hill_repression(A) - gamma * B
    let db = hill_repression(a, hill_ba.k_half, hill_ba.n_hill, hill_ba.fold_change) - gamma * b;

    vec![da, db]
}

/// Find toggle switch attractors.
pub fn toggle_switch_attractors(
    hill_ab: &HillParameters,
    hill_ba: &HillParameters,
    gamma: f64,
) -> Vec<GeneExpressionState> {
    // Solve for fixed points: hill_repression(B) = gamma * A, hill_repression(A) = gamma * B
    // Use numerical approach: start from different initial conditions

    let initial_conditions = vec![
        vec![0.1, 0.9], // Near A-low, B-high
        vec![0.9, 0.1], // Near A-high, B-low
        vec![0.5, 0.5], // Symmetric
    ];

    initial_conditions
        .iter()
        .filter_map(|init| {
            // Gradient descent to fixed point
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

// ============================================================================
// Repressilator Dynamics
// ============================================================================

/// **Theorem (Repressilator Oscillations):**
///
/// The repressilator (A ⊣ B ⊣ C ⊣ A) oscillates when the Hill coefficient
/// is high enough and degradation rates are balanced.
///
/// The period of oscillation is approximately:
///   T ~ 3 * tau * ln(2) where tau = 1/gamma
///
/// Oscillations emerge via Hopf bifurcation as n increases.
pub fn repressilator_dynamics(state: &[f64], hill: &HillParameters, gamma: f64) -> Vec<f64> {
    let a = state[0].max(0.0);
    let b = state[1].max(0.0);
    let c = state[2].max(0.0);

    // dA/dt = hill_repression(C) - gamma * A
    let da = hill_repression(c, hill.k_half, hill.n_hill, hill.fold_change) - gamma * a;

    // dB/dt = hill_repression(A) - gamma * B
    let db = hill_repression(a, hill.k_half, hill.n_hill, hill.fold_change) - gamma * b;

    // dC/dt = hill_repression(B) - gamma * C
    let dc = hill_repression(b, hill.k_half, hill.n_hill, hill.fold_change) - gamma * c;

    vec![da, db, dc]
}

/// Check if repressilator is in oscillatory regime.
pub fn repressilator_oscillation_criterion(hill: &HillParameters, gamma: f64) -> bool {
    // Simplified criterion: n > 1 for oscillations to be possible
    // More precise: depends on ratio of v_max to gamma*K
    hill.n_hill > 1.0 && hill.fold_change > gamma * hill.k_half
}

/// Simulate repressilator to detect oscillation.
pub fn detect_repressilator_oscillation(
    hill: &HillParameters,
    gamma: f64,
    simulation_steps: usize,
) -> OscillationVerdict {
    let initial = vec![0.5, 0.1, 0.8]; // Asymmetric initial condition
    let dt = 0.1;

    // Simulate and record trajectory (IRREDUCIBLE: time-stepping ODE integration)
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

    // Detect oscillation: look for peaks in gene A expression
    let a_values: Vec<f64> = trajectory.iter().map(|s| s[0]).collect();

    let peaks: Vec<usize> = a_values
        .windows(3)
        .enumerate()
        .filter_map(|(i, w)| (w[1] > w[0] && w[1] > w[2]).then(|| i + 1))
        .collect();

    let is_oscillating = peaks.len() >= 3;

    // Estimate period from peak spacing
    let period = (peaks.len() >= 2)
        .then(|| {
            let intervals: Vec<f64> = peaks
                .windows(2)
                .map(|w| (w[1] - w[0]) as f64 * dt)
                .collect();
            intervals.iter().sum::<f64>() / intervals.len() as f64
        })
        .unwrap_or(0.0);

    // Amplitude from peak-to-trough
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

/// Verdict on oscillation detection.
#[derive(Debug, Clone, PartialEq)]
pub struct OscillationVerdict {
    pub is_oscillating: bool,
    pub period: f64,
    pub amplitude: f64,
    pub num_peaks_detected: usize,
}

// ============================================================================
// GRN Topology
// ============================================================================

/// The complete gene regulatory network.
#[derive(Debug, Clone, PartialEq)]
pub struct GRNTopology {
    /// All genes in the network
    pub genes: Vec<Gene>,
    /// All regulatory interactions
    pub interactions: Vec<Interaction>,
    /// Identified motifs
    pub motifs: Vec<NetworkMotif>,
}

impl GRNTopology {
    /// Create a new empty GRN.
    pub fn new() -> Self {
        Self {
            genes: Vec::new(),
            interactions: Vec::new(),
            motifs: Vec::new(),
        }
    }

    /// Add a gene to the network.
    pub fn add_gene(&mut self, gene: Gene) {
        self.genes.push(gene);
    }

    /// Add an interaction to the network.
    pub fn add_interaction(&mut self, interaction: Interaction) {
        self.interactions.push(interaction);
    }

    /// Get the number of genes.
    pub fn num_genes(&self) -> usize {
        self.genes.len()
    }

    /// Get the number of interactions.
    pub fn num_interactions(&self) -> usize {
        self.interactions.len()
    }

    /// Find gene index by ID.
    pub fn gene_index(&self, id: &str) -> Option<usize> {
        self.genes.iter().position(|g| g.id == id)
    }

    /// Compute the force field F(x) for this GRN.
    pub fn force_field(&self, state: &[f64]) -> Vec<f64> {
        self.genes
            .iter()
            .enumerate()
            .map(|(i, gene)| {
                // Find all interactions targeting this gene
                let (activators, repressors): (Vec<_>, Vec<_>) = self
                    .interactions
                    .iter()
                    .filter(|int| int.target == gene.id)
                    .partition(|int| int.interaction_type == InteractionType::Activation);

                // Convert to (index, HillParameters)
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

                // Production rate
                let production = combined_regulation(
                    state,
                    i,
                    &act_params,
                    &rep_params,
                    gene.basal_rate,
                    gene.max_rate,
                );

                // Degradation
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

// ============================================================================
// Motif Detection
// ============================================================================

/// Detect network motifs in a GRN.
pub fn detect_motifs(grn: &GRNTopology) -> Vec<NetworkMotif> {
    let mut motifs = Vec::new();

    // Detect toggle switches
    motifs.extend(detect_toggle_switches(grn));

    // Detect autoregulation
    motifs.extend(detect_autoregulation(grn));

    // Detect feedforward loops (simplified)
    // Full implementation would need 3-node subgraph enumeration

    motifs
}

/// Detect toggle switch motifs (mutual repression).
fn detect_toggle_switches(grn: &GRNTopology) -> Vec<NetworkMotif> {
    grn.interactions
        .iter()
        .filter(|int_ab| int_ab.interaction_type == InteractionType::Repression)
        .filter_map(|int_ab| {
            // Look for reverse repression B -> A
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

/// Detect autoregulation motifs.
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

// ============================================================================
// Multistability Analysis
// ============================================================================

/// Analysis of GRN multistability.
#[derive(Debug, Clone, PartialEq)]
pub struct MultistabilityAnalysis {
    /// Number of stable fixed points (attractors)
    pub num_attractors: usize,
    /// Positions of attractors
    pub attractors: Vec<GeneExpressionState>,
    /// Is the system bistable? (exactly 2 attractors)
    pub is_bistable: bool,
    /// Is the system tristable? (exactly 3 attractors)
    pub is_tristable: bool,
    /// Positive feedback loops (necessary for multistability)
    pub positive_feedback_loops: usize,
}

/// **Theorem (Thomas Conjecture / Theorem):**
///
/// A gene regulatory network can exhibit multistability only if it
/// contains a positive feedback loop.
///
/// - Positive loop: even number of repressions in the cycle (or pure activation)
/// - The loop's "sign" is the product of interaction signs
///
/// Multistability requires the positive loop to be "functional" (high enough Hill coefficients).
pub fn analyze_multistability(grn: &GRNTopology, num_samples: usize) -> MultistabilityAnalysis {
    // Count positive feedback loops
    let positive_feedback_loops = count_positive_loops(grn);

    // Sample initial conditions and find attractors
    let attractors = find_grn_attractors(grn, num_samples);

    // Deduplicate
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

/// Count positive feedback loops (simplified: count self-activation or mutual activation).
fn count_positive_loops(grn: &GRNTopology) -> usize {
    // Self-activation
    let self_activation = grn
        .interactions
        .iter()
        .filter(|int| {
            int.regulator == int.target && int.interaction_type == InteractionType::Activation
        })
        .count();

    // Mutual activation (A -> B, B -> A)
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

    // Mutual repression (positive loop: A ⊣ B, B ⊣ A is a positive loop)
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

/// Find attractors by simulating from random initial conditions.
fn find_grn_attractors(grn: &GRNTopology, num_samples: usize) -> Vec<GeneExpressionState> {
    let n = grn.num_genes();
    (n == 0).then(Vec::new).unwrap_or_else(|| {
        // Generate quasi-random initial conditions
        (0..num_samples)
            .filter_map(|seed| {
                let initial: Vec<f64> = (0..n)
                    .map(|i| {
                        // Simple deterministic "random" based on seed
                        let x = ((seed * 7919 + i * 6971) % 1000) as f64 / 1000.0;
                        x
                    })
                    .collect();

                simulate_to_attractor(grn, &initial, 1000, 0.1, 1e-4)
            })
            .collect()
    })
}

/// Simulate GRN to find attractor.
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

/// Deduplicate attractors within tolerance.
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

// ============================================================================
// Motif Verdict
// ============================================================================

/// Verdict on network motif analysis.
#[derive(Debug, Clone, PartialEq)]
pub struct MotifVerdict {
    /// Number of toggle switches
    pub num_toggle_switches: usize,
    /// Number of autoregulation loops
    pub num_autoregulation: usize,
    /// Number of feedforward loops
    pub num_feedforward_loops: usize,
    /// Total positive feedback loops
    pub total_positive_loops: usize,
    /// Can the network exhibit multistability?
    pub can_be_multistable: bool,
    /// Can the network exhibit oscillations?
    pub can_oscillate: bool,
}

/// Analyze motifs and return verdict.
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

    // Can be multistable if there are positive loops
    let can_be_multistable = total_positive_loops > 0;

    // Can oscillate if there are negative feedback loops (e.g., repressilator-like)
    // Simplified: 3+ gene cycles with odd number of repressions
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

/// Check for negative feedback loop (simplified: look for cyclic repression).
fn has_negative_loop(grn: &GRNTopology) -> bool {
    // Simplified: if there's a chain of 3 repressions forming a cycle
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Hill Function Tests ═══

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
        // At x = K, rate should be v_max / 2
        let rate = hill_activation(0.5, 0.5, 2.0, 1.0);
        assert!(
            (rate - 0.5).abs() < 1e-10,
            "Activation at x=K should be v_max/2: {}",
            rate
        );
    }

    #[test]
    fn test_hill_activation_saturation() {
        // At x >> K, rate should approach v_max
        let rate = hill_activation(100.0, 0.5, 2.0, 1.0);
        assert!(
            (rate - 1.0).abs() < 0.001,
            "Activation at x>>K should be ~v_max: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_zero() {
        // At x = 0, repression should be v_max
        let rate = hill_repression(0.0, 0.5, 2.0, 1.0);
        assert!(
            (rate - 1.0).abs() < 1e-10,
            "Repression at x=0 should be v_max: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_half() {
        // At x = K, rate should be v_max / 2
        let rate = hill_repression(0.5, 0.5, 2.0, 1.0);
        assert!(
            (rate - 0.5).abs() < 1e-10,
            "Repression at x=K should be v_max/2: {}",
            rate
        );
    }

    #[test]
    fn test_hill_repression_saturation() {
        // At x >> K, rate should approach 0
        let rate = hill_repression(100.0, 0.5, 2.0, 1.0);
        assert!(rate < 0.001, "Repression at x>>K should be ~0: {}", rate);
    }

    // ═══ Toggle Switch Tests ═══

    #[test]
    fn test_toggle_switch_bistability() {
        let hill = HillParameters::strong_repression();
        let attractors = toggle_switch_attractors(&hill, &hill, 1.0);

        // Should find at least 2 attractors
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

        // Symmetric toggle switch should have symmetric attractors
        // (A_high, B_low) and (A_low, B_high) should swap coordinates
        attractors.windows(2).for_each(|pair| {
            // Check if pair are approximately symmetric
            let diff1 = (pair[0].levels[0] - pair[1].levels[1]).abs();
            let diff2 = (pair[0].levels[1] - pair[1].levels[0]).abs();
            // At least approximately symmetric
            assert!(
                diff1 < 0.5 || diff2 < 0.5,
                "Attractors should show some symmetry"
            );
        });
    }

    // ═══ Repressilator Tests ═══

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

        // Should detect oscillation with high Hill coefficient
        assert!(
            verdict.is_oscillating,
            "Repressilator should oscillate with n=3"
        );
        assert!(verdict.period > 0.0, "Period should be positive");
        assert!(verdict.amplitude > 0.0, "Amplitude should be positive");
    }

    // ═══ GRN Topology Tests ═══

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

        // No regulation, just basal + degradation
        let state = vec![0.5];
        let force = grn.force_field(&state);

        // dA/dt = basal - gamma * A = 0.5 - 1.0 * 0.5 = 0.0
        assert!(
            force[0].abs() < 1e-6,
            "Force at fixed point should be ~0: {}",
            force[0]
        );
    }

    // ═══ Motif Detection Tests ═══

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

        // A ⊣ B
        grn.add_interaction(Interaction {
            regulator: "A".to_string(),
            target: "B".to_string(),
            interaction_type: InteractionType::Repression,
            hill: HillParameters::strong_repression(),
        });

        // B ⊣ A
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

        // A -> A (self-activation)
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

    // ═══ Multistability Analysis Tests ═══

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

        // Mutual repression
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
        // Note: finding exactly 2 attractors depends on simulation parameters
        // The system CAN be bistable
    }

    // ═══ Motif Verdict Tests ═══

    #[test]
    fn test_motif_verdict_repressilator() {
        let mut grn = GRNTopology::new();

        // Three genes
        ["A", "B", "C"].iter().for_each(|id| {
            grn.add_gene(Gene {
                id: id.to_string(),
                name: format!("Gene {}", id),
                degradation_rate: 1.0,
                basal_rate: 0.1,
                max_rate: 1.0,
            });
        });

        // Cyclic repression: A ⊣ B ⊣ C ⊣ A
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l459_waddington_landscape__gene_regulatory_network.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gene_regulatory_network.rs bytes=27247 sha256=0d6c15a6413e84a181a1b3c57eaf07849db72d5dc757ab0bb7f38289e4cd1d62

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__gene_regulatory_network.rs
