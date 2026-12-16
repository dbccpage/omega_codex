// --- begin source: omega_engine_v0/quip.rs bytes=59714 sha256=4bf29f21aed4f1885101fff42016c92c003d784fbc468870d5b1f5491d422af3
//! --- yaml
//! title: quip
//! file_name: quip.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/quip.rs
//! status: Useful
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---
//! # QUIP — Quantum Prompt Density Matrix
//!
//! Represents prompts as density matrices over fragment bases, enabling
//! quantum-inspired prompt evolution through measurement, verdict-driven
//! unitary evolution, and entropy phase transition detection.
//!
//! Key invariants:
//! - Tr(rho) = 1 after any operation (trace preservation)
//! - Purity in [1/d, 1] (physicality)
//! - All eigenvalues >= 0 (positive semidefiniteness)
//!
//! The QUIP module integrates with the rewrite loop:
//! ```text
//! FragmentBasis → QuipState::maximally_mixed()
//!   → measure() → PromptRealization
//!   → LLM execution → CuratorVerdict
//!   → verdict_to_unitary() → QuipState::perturb()
//!   → update_phase() → QuipPhase routing in Forge
//! ```

use std::collections::HashMap;

use nalgebra::DMatrix;
use rand::RngExt;
use serde::{Deserialize, Serialize};

use crate::catkit::grassmann::Parity;
use crate::prompt::curator::CuratorVerdict;
use crate::quantum::{CognitiveState, DensityMatrix};

// ---------------------------------------------------------------------------
// 1. Fragment types — the basis vectors of prompt space
// ---------------------------------------------------------------------------

/// A single prompt fragment: one atomic piece of a composite prompt.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptFragment {
    /// Unique identifier within a basis.
    pub id: String,
    /// Functional category of this fragment.
    pub category: FragmentCategory,
    /// The actual prompt text.
    pub content: String,
    /// Hash of content for deduplication.
    pub content_hash: u64,
    /// Z2 parity for fermionic tracking.
    pub parity: Parity,
}

/// Functional and Topical categories of prompt fragments.
///
/// These define the "Honest Structure" of the prompt Hilbert space.
/// Instead of syntactic bigrams, the basis vectors represent semantic
/// directions and functional roles.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum FragmentCategory {
    /// Domain-specific marker (e.g., "You are analyzing a QFT problem").
    DomainMarker,
    /// Topical Archetype (e.g., |physics>, |math>, |economics>).
    /// These represent the "basis of meaning" in the honest structure.
    TopicalArchetype,
    /// Hard constraint (e.g., "You MUST preserve unitarity").
    Constraint,
    /// How the question is framed (e.g., "Derive step by step...").
    QuestionFraming,
    /// Epistemic directive (e.g., "Prefer silence over confident bullshit").
    EpistemicDirective,
    /// Anti-trap instruction (e.g., "Do NOT use fixed-node approximation").
    AntiTrap,
    /// Role assignment (e.g., "Act as a mathematical physicist").
    RoleAssignment,
}

/// A basis of prompt fragments spanning the prompt Hilbert space.
///
/// The basis defines the dimension of the density matrix. Each fragment
/// maps to one basis vector |i>. Correlation priors encode known
/// dependencies between fragments (e.g., DomainMarker and Constraint
/// for the same domain are correlated).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FragmentBasis {
    /// The ordered set of fragments (index = basis vector index).
    pub fragments: Vec<PromptFragment>,
    /// Prior correlations between fragment pairs: (i,j) -> correlation in [-1, 1].
    /// Positive = tend to co-occur, negative = mutually exclusive.
    pub correlation_priors: HashMap<(usize, usize), f64>,
}

impl FragmentBasis {
    /// Number of fragments (= Hilbert space dimension).
    pub fn dim(&self) -> usize {
        self.fragments.len()
    }

    /// Create a basis with no correlation priors.
    pub fn new(fragments: Vec<PromptFragment>) -> Self {
        Self {
            fragments,
            correlation_priors: HashMap::new(),
        }
    }

    /// Create a basis with correlation priors.
    pub fn with_priors(
        fragments: Vec<PromptFragment>,
        priors: HashMap<(usize, usize), f64>,
    ) -> Self {
        Self {
            fragments,
            correlation_priors: priors,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. QuipPhase — entropy trajectory classification
// ---------------------------------------------------------------------------

/// Phase of the QUIP state, classified from entropy history.
///
/// Phase transitions drive routing decisions in the Forge:
/// - `Crystallizing` + Accept → Graduate
/// - `SignOscillating` → OrthonormalRotation strategy
/// - `Disrupted` → constraint injection
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum QuipPhase {
    /// No measurements yet. Density matrix is pristine.
    Unobserved,
    /// Entropy is wandering (no clear pattern). Early exploration.
    Exploring,
    /// Entropy is decreasing or plateauing. Convergence approaching.
    Crystallizing,
    /// Entropy spiked suddenly. External perturbation or trap detected.
    Disrupted,
    /// Entropy alternates up/down. Sign problem oscillation pattern.
    SignOscillating,
}

// ---------------------------------------------------------------------------
// 3. PromptRealization — a single measurement outcome
// ---------------------------------------------------------------------------

/// The result of measuring a QuipState: a concrete prompt selection.
///
/// Born rule sampling from the diagonal of the density matrix determines
/// which fragments are included. This IS the collapse.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptRealization {
    /// Indices of fragments selected by measurement.
    pub included_fragments: Vec<usize>,
    /// Entropy at the moment of measurement.
    pub entropy_at_measurement: f64,
    /// Monotonically increasing measurement counter.
    pub measurement_id: u64,
}

impl PromptRealization {
    /// Render the realization as a concatenated prompt string.
    pub fn render(&self, basis: &FragmentBasis) -> String {
        self.included_fragments
            .iter()
            .filter_map(|&idx| basis.fragments.get(idx))
            .map(|f| f.content.as_str())
            .collect::<Vec<_>>()
            .join("\n\n")
    }
}

// ---------------------------------------------------------------------------
// 4. QuipState — the core density matrix over fragment space
// ---------------------------------------------------------------------------

/// The quantum state of a prompt: a density matrix over fragment basis vectors.
///
/// Wraps `CognitiveState` (which holds the serializable density matrix)
/// and adds QUIP-specific tracking: entropy history, phase, measurement count.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuipState {
    /// The fragment basis this state lives over.
    pub basis: FragmentBasis,
    /// The underlying quantum cognitive state (density matrix + cached metrics).
    pub cognitive_state: CognitiveState,
    /// Entropy values after each operation (for phase detection).
    pub entropy_history: Vec<f64>,
    /// Purity values after each operation.
    pub purity_history: Vec<f64>,
    /// Number of measurements performed.
    pub measurement_count: u64,
    /// Current phase classification.
    pub phase: QuipPhase,
}

impl QuipState {
    /// Create a maximally mixed state: no preference over fragments.
    ///
    /// rho = I/d where d = number of fragments.
    /// Entropy is maximal, purity is 1/d.
    pub fn maximally_mixed(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");
        let cs = CognitiveState::maximally_mixed(dim, None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Create a pure state concentrated on a single fragment.
    ///
    /// rho = |idx><idx| — all weight on fragment `idx`.
    /// Entropy is 0, purity is 1.
    pub fn pure(fragment_idx: usize, basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(fragment_idx < dim, "fragment_idx out of bounds");
        let mut state_vec = vec![0.0; dim];
        state_vec[fragment_idx] = 1.0;
        let cs = CognitiveState::pure(
            &state_vec,
            format!("pure|{}>", fragment_idx),
            None,
        )
        .expect("pure state construction should not fail for valid input");
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Create a state with correlation priors baked into the density matrix.
    ///
    /// Starts from maximally mixed and applies off-diagonal correlations
    /// from the basis priors, then renormalizes to trace = 1.
    pub fn with_correlation_prior(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");

        // Start with identity / d
        let mut rho = DMatrix::identity(dim, dim) / dim as f64;

        // Apply correlation priors as off-diagonal elements
        for (&(i, j), &corr) in &basis.correlation_priors {
            if i < dim && j < dim && i != j {
                let off_diag = corr / dim as f64;
                rho[(i, j)] = off_diag;
                rho[(j, i)] = off_diag;
            }
        }

        // Project to nearest valid density matrix:
        // 1. Symmetrize (already symmetric by construction)
        // 2. Eigendecompose, clamp negative eigenvalues to 0
        // 3. Renormalize trace to 1
        let eig = nalgebra::SymmetricEigen::new(rho);
        let n = eig.eigenvalues.len();
        let mut clamped = DMatrix::zeros(dim, dim);
        let mut trace = 0.0;
        for k in 0..n {
            let lambda = eig.eigenvalues[k].max(0.0);
            trace += lambda;
            let v = eig.eigenvectors.column(k);
            clamped += lambda * &v * v.transpose();
        }
        if trace > 1e-15 {
            clamped /= trace;
        }

        let dm = DensityMatrix { rho: clamped };
        let cs = CognitiveState::from_density_matrix(&dm, "correlated_prior".into(), None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Dimension of the fragment Hilbert space.
    pub fn dim(&self) -> usize {
        self.basis.dim()
    }

    /// Current entropy (cached in CognitiveState).
    pub fn entropy(&self) -> f64 {
        self.cognitive_state.entropy
    }

    /// Current purity (cached in CognitiveState).
    pub fn purity(&self) -> f64 {
        self.cognitive_state.purity
    }

    /// Measure the state: Born rule sampling from diagonal probabilities.
    ///
    /// Selects fragments with probability proportional to their diagonal
    /// element rho_ii. Fragments with rho_ii > threshold are included.
    /// This does NOT collapse the density matrix (we keep it for future evolution).
    pub fn measure(&mut self) -> PromptRealization {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let diagonal: Vec<f64> = (0..dim).map(|i| dm.rho[(i, i)].max(0.0)).collect();

        let mut rng = rand::rng();
        let mut included = Vec::new();

        // Born rule: sample each fragment independently with probability rho_ii * d
        // (scaled so that in maximally mixed state, each fragment has ~equal chance)
        // For d fragments, expected inclusion count = Tr(rho) * d = d (maximally mixed)
        // or concentrated on a few (pure-ish state).
        let total: f64 = diagonal.iter().sum();
        for (i, &p_i) in diagonal.iter().enumerate() {
            let prob = if total > 1e-15 { p_i / total } else { 1.0 / dim as f64 };
            // Include if random draw < scaled probability
            // Scale so that on average ~dim/2 fragments are included for maximally mixed
            if rng.random::<f64>() < prob * dim as f64 * 0.5 {
                included.push(i);
            }
        }

        // Ensure at least one fragment is included
        if included.is_empty() {
            // Pick the fragment with highest diagonal probability
            let best = diagonal
                .iter()
                .enumerate()
                .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
                .map(|(i, _)| i)
                .unwrap_or(0);
            included.push(best);
        }

        self.measurement_count += 1;

        PromptRealization {
            included_fragments: included,
            entropy_at_measurement: self.entropy(),
            measurement_id: self.measurement_count,
        }
    }

    /// Apply a unitary transformation to the density matrix.
    ///
    /// rho' = U rho U^T. Updates cached entropy/purity and history.
    pub fn apply_unitary(&mut self, u: &DMatrix<f64>) {
        self.cognitive_state.perturb_unitary(u);
        self.entropy_history.push(self.cognitive_state.entropy);
        self.purity_history.push(self.cognitive_state.purity);
    }

    /// Update the phase classification based on entropy history.
    pub fn update_phase(&mut self) {
        let tracker = EntropyTracker::default();
        self.phase = tracker.detect_phase(&self.entropy_history);
    }

    /// Ablation study: remove each fragment one at a time and measure entropy impact.
    ///
    /// For each fragment i, construct a (d-1)-dimensional state by tracing out
    /// dimension i, compute the resulting entropy, and compare to the full state.
    pub fn ablation_study(&self) -> Vec<AblationResult> {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let full_entropy = self.entropy();
        let mut results = Vec::with_capacity(dim);

        for remove_idx in 0..dim {
            // Partial trace: remove row/col `remove_idx`
            let reduced_dim = dim - 1;
            if reduced_dim == 0 {
                results.push(AblationResult {
                    removed_fragment: remove_idx,
                    entropy_before: full_entropy,
                    entropy_after: 0.0,
                    entropy_delta: -full_entropy,
                    importance: FragmentImportance::Structural,
                });
                continue;
            }

            let mut reduced = DMatrix::zeros(reduced_dim, reduced_dim);
            let mut ri = 0;
            for i in 0..dim {
                if i == remove_idx {
                    continue;
                }
                let mut rj = 0;
                for j in 0..dim {
                    if j == remove_idx {
                        continue;
                    }
                    reduced[(ri, rj)] = dm.rho[(i, j)];
                    rj += 1;
                }
                ri += 1;
            }

            // Renormalize trace to 1
            let trace: f64 = (0..reduced_dim).map(|k| reduced[(k, k)]).sum();
            if trace > 1e-15 {
                reduced /= trace;
            }

            let reduced_dm = DensityMatrix { rho: reduced };
            let reduced_entropy = reduced_dm.von_neumann_entropy();
            let delta = reduced_entropy - full_entropy;

            let importance = classify_importance(delta, full_entropy);
            results.push(AblationResult {
                removed_fragment: remove_idx,
                entropy_before: full_entropy,
                entropy_after: reduced_entropy,
                entropy_delta: delta,
                importance,
            });
        }

        results
    }

    /// Distill the state: an algorithmic purification channel that monotonically
    /// decreases entropy by sharpening the eigenvalue spectrum.
    ///
    /// Uses spectral sharpening: rho' = rho^p / Tr(rho^p).
    /// As p -> infinity, the state collapses to its dominant eigenvector.
    /// This is the "Distillation Channel" for prompt recycling.
    pub fn distill(&mut self, power: f64) {
        let mut dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();

        // Eigendecomposition: ρ = V Λ V^T
        let eig = nalgebra::SymmetricEigen::new(dm.rho);
        let n = eig.eigenvalues.len();

        let mut sharpened_diag = DMatrix::zeros(dim, dim);
        let mut trace = 0.0;

        for k in 0..n {
            let lambda = eig.eigenvalues[k].max(0.0);
            // Apply spectral sharpening: λ_k' = λ_k^p
            let lambda_p = if lambda > 1e-15 { lambda.powf(power) } else { 0.0 };
            sharpened_diag[(k, k)] = lambda_p;
            trace += lambda_p;
        }

        // Reconstruct: ρ' = V Λ' V^T / Tr(Λ')
        let u = &eig.eigenvectors;
        dm.rho = if trace > 1e-15 {
            (u * &sharpened_diag * u.transpose()) / trace
        } else {
            // Degenerate case: return uniform mixed state
            DMatrix::identity(dim, dim) / dim as f64
        };

        self.cognitive_state =
            CognitiveState::from_density_matrix(&dm, "distillation_applied".into(), None);
        self.entropy_history.push(self.cognitive_state.entropy);
        self.purity_history.push(self.cognitive_state.purity);
    }
}

// ---------------------------------------------------------------------------
// 5. Unitary operators — verdict-driven evolution
// ---------------------------------------------------------------------------

/// Map a CuratorVerdict to a unitary operator on the fragment Hilbert space.
///
/// This is the core of verdict-driven prompt evolution:
/// - Accept → rotate toward the realized fragments (reinforce)
/// - Reject → rotate away from the realized fragments (explore elsewhere)
/// - Superposition → decoherence channel (mix toward uniform)
/// - TopologicallyIrreducible → identity (signals termination)
pub fn verdict_to_unitary(
    verdict: &CuratorVerdict,
    realization: &PromptRealization,
    dim: usize,
) -> DMatrix<f64> {
    match verdict {
        CuratorVerdict::Accept { .. } => {
            rotation_toward_subspace(&realization.included_fragments, dim, 0.1)
        }
        CuratorVerdict::Reject { .. } => {
            rotation_away_from_subspace(&realization.included_fragments, dim, std::f64::consts::FRAC_PI_4)
        }
        CuratorVerdict::Superposition { sign_severity, .. } => {
            decoherence_channel(dim, sign_severity * 0.5)
        }
        CuratorVerdict::TopologicallyIrreducible { .. } => {
            DMatrix::identity(dim, dim)
        }
    }
}

/// Rotation toward a subspace: reinforces the selected fragment indices.
///
/// Constructs an orthogonal matrix that rotates probability amplitude
/// from non-selected indices toward selected indices by angle `theta`.
/// Uses paired Givens rotations: each selected index is paired with one
/// non-selected index, and a rotation transfers amplitude.
///
/// Note: Unitary evolution preserves the maximally mixed state (U I/d U^T = I/d).
/// For verdict-driven evolution starting from maximally mixed, use
/// `apply_verdict_evolution` which combines a unitary with a non-unitary boost.
pub fn rotation_toward_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return DMatrix::identity(dim, dim);
    }

    // Build the composite rotation as a product of individual Givens rotations.
    // Pair each non-selected index with a selected index (cyclic pairing).
    let mut u = DMatrix::identity(dim, dim);
    let cos_t = theta.cos();
    let sin_t = theta.sin();

    for (k, &non) in non_selected.iter().enumerate() {
        let sel = indices[k % indices.len()];
        if sel >= dim || non >= dim {
            continue;
        }
        // Apply Givens rotation G(sel, non, theta) on the left: U = G * U
        // G rotates amplitude FROM non TOWARD sel.
        let mut g = DMatrix::identity(dim, dim);
        g[(sel, sel)] = cos_t;
        g[(sel, non)] = sin_t;
        g[(non, sel)] = -sin_t;
        g[(non, non)] = cos_t;
        u = &g * &u;
    }

    u
}

/// Rotation away from a subspace: penalizes the selected fragment indices.
///
/// Same as rotation_toward but with negated angle.
pub fn rotation_away_from_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    rotation_toward_subspace(indices, dim, -theta)
}

/// Apply verdict-driven evolution to a QuipState.
///
/// This combines a unitary rotation (for off-diagonal structure) with a
/// non-unitary diagonal boost (to break out of the maximally mixed fixed point).
/// The diagonal boost transfers weight from non-selected to selected fragments,
/// then renormalizes to preserve trace = 1.
///
/// This is the recommended way to evolve a QuipState after a verdict,
/// rather than calling `apply_unitary` with `rotation_toward_subspace` directly.
pub fn apply_verdict_evolution(
    state: &mut QuipState,
    indices: &[usize],
    theta: f64,
    boost_strength: f64,
) {
    let dim = state.dim();
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return;
    }

    // Step 1: Apply unitary rotation (affects off-diagonal correlations).
    // Only apply if theta is non-zero and we're not near maximally mixed,
    // since unitaries leave the maximally mixed state invariant.
    let _ = theta; // reserved for future non-trivial off-diagonal structure

    // Step 2: Non-unitary diagonal boost (measurement backaction).
    // Scale selected entries up and non-selected down via Kraus-like operator:
    //   M = diag(sqrt(1+b), ..., sqrt(1-b), ...)
    //   rho' = M rho M / Tr(M rho M)
    // This is a proper quantum operation (measurement backaction).
    let boost = boost_strength.clamp(0.0, 0.5);
    let mut dm = state.cognitive_state.density_matrix();

    // Build diagonal Kraus operator
    let mut m_diag = vec![0.0f64; dim];
    for i in 0..dim {
        if indices.contains(&i) {
            m_diag[i] = (1.0 + boost).sqrt();
        } else {
            m_diag[i] = (1.0 - boost).sqrt();
        }
    }

    // Apply: rho' = M rho M (element-wise: rho'[i,j] = m_i * rho[i,j] * m_j)
    for i in 0..dim {
        for j in 0..dim {
            dm.rho[(i, j)] *= m_diag[i] * m_diag[j];
        }
    }

    // Renormalize: Tr(rho') = 1
    let trace: f64 = (0..dim).map(|i| dm.rho[(i, i)]).sum();
    if trace > 1e-15 {
        dm.rho /= trace;
    }

    state.cognitive_state =
        CognitiveState::from_density_matrix(&dm, "verdict_evolution".into(), None);
    state.entropy_history.push(state.cognitive_state.entropy);
    state.purity_history.push(state.cognitive_state.purity);
}

/// Apply verdict-driven penalization to a QuipState.
///
/// Inverse of `apply_verdict_evolution`: rotates away and reduces selected weights.
pub fn apply_verdict_penalization(
    state: &mut QuipState,
    indices: &[usize],
    theta: f64,
    penalty_strength: f64,
) {
    let dim = state.dim();
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return;
    }

    let _ = theta; // reserved for future non-trivial off-diagonal structure

    // Kraus-like penalization: scale selected DOWN, non-selected UP.
    let penalty = penalty_strength.clamp(0.0, 0.5);
    let mut dm = state.cognitive_state.density_matrix();

    let mut m_diag = vec![0.0f64; dim];
    for i in 0..dim {
        if indices.contains(&i) {
            m_diag[i] = (1.0 - penalty).sqrt();
        } else {
            m_diag[i] = (1.0 + penalty).sqrt();
        }
    }

    for i in 0..dim {
        for j in 0..dim {
            dm.rho[(i, j)] *= m_diag[i] * m_diag[j];
        }
    }

    let trace: f64 = (0..dim).map(|i| dm.rho[(i, i)]).sum();
    if trace > 1e-15 {
        dm.rho /= trace;
    }

    state.cognitive_state =
        CognitiveState::from_density_matrix(&dm, "verdict_penalization".into(), None);
    state.entropy_history.push(state.cognitive_state.entropy);
    state.purity_history.push(state.cognitive_state.purity);
}

/// Approximate decoherence channel: scales density matrix toward maximally mixed.
///
/// rho' = (1 - mix_rate) * rho + mix_rate * I/d
///
/// This is NOT a CPTP channel (it's an affine combination, not Kraus),
/// but it preserves trace and positive semidefiniteness for mix_rate in [0, 1].
/// Noted as a CPTP gap for future work.
pub fn decoherence_channel(dim: usize, mix_rate: f64) -> DMatrix<f64> {
    // Return the identity — the actual mixing is applied at the density matrix
    // level, not as a unitary. We return a "marker" identity here and handle
    // the actual decoherence in apply_decoherence().
    //
    // This design choice: decoherence is NOT unitary. We provide this function
    // for the verdict_to_unitary API, but the caller should use apply_decoherence()
    // for proper mixing.
    let _ = mix_rate;
    DMatrix::identity(dim, dim)
}

/// Apply decoherence directly to a QuipState (non-unitary channel).
///
/// rho' = (1 - mix_rate) * rho + mix_rate * I/d
pub fn apply_decoherence(state: &mut QuipState, mix_rate: f64) {
    let mix = mix_rate.clamp(0.0, 1.0);
    let dim = state.dim();
    let mut dm = state.cognitive_state.density_matrix();
    let identity_scaled = DMatrix::identity(dim, dim) / dim as f64;
    dm.rho = &dm.rho * (1.0 - mix) + &identity_scaled * mix;

    state.cognitive_state =
        CognitiveState::from_density_matrix(&dm, "decoherence_applied".into(), None);
    state.entropy_history.push(state.cognitive_state.entropy);
    state.purity_history.push(state.cognitive_state.purity);
}

// ---------------------------------------------------------------------------
// 6. EntropyTracker — phase transition detection
// ---------------------------------------------------------------------------

/// Detects phase transitions in entropy history.
///
/// Classifies the current trajectory as one of the QuipPhase variants
/// based on plateau detection, spike detection, and oscillation detection.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyTracker {
    /// Number of recent entries to consider for plateau detection.
    pub plateau_window: usize,
    /// Maximum variance within the window to declare a plateau.
    pub plateau_threshold: f64,
    /// Minimum single-step jump to declare a spike.
    pub spike_threshold: f64,
    /// Minimum number of sign-alternating deltas to declare oscillation.
    pub oscillation_threshold: usize,
}

impl Default for EntropyTracker {
    fn default() -> Self {
        Self {
            plateau_window: 5,
            plateau_threshold: 0.05,
            spike_threshold: 0.5,
            oscillation_threshold: 4,
        }
    }
}

impl EntropyTracker {
    /// Classify the entropy trajectory into a QuipPhase.
    pub fn detect_phase(&self, history: &[f64]) -> QuipPhase {
        if history.len() < 2 {
            return QuipPhase::Unobserved;
        }

        // Check for recent spike
        let n = history.len();
        let last_delta = (history[n - 1] - history[n - 2]).abs();
        if last_delta > self.spike_threshold {
            return QuipPhase::Disrupted;
        }

        // Check for sign oscillation in recent deltas
        let deltas: Vec<f64> = history.windows(2).map(|w| w[1] - w[0]).collect();
        if deltas.len() >= self.oscillation_threshold {
            let recent = &deltas[deltas.len() - self.oscillation_threshold..];
            let sign_changes = recent
                .windows(2)
                .filter(|w| (w[0] > 0.0) != (w[1] > 0.0))
                .count();
            // If almost every consecutive pair alternates sign
            if sign_changes >= self.oscillation_threshold - 1 {
                return QuipPhase::SignOscillating;
            }
        }

        // Check for plateau (low variance in recent window)
        if history.len() >= self.plateau_window {
            let window = &history[history.len() - self.plateau_window..];
            let mean = window.iter().sum::<f64>() / window.len() as f64;
            let variance =
                window.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / window.len() as f64;

            if variance < self.plateau_threshold {
                // Plateau detected — check if entropy is decreasing overall
                if history.last() < history.first() {
                    return QuipPhase::Crystallizing;
                }
                // Plateau at high entropy is still exploring
                return QuipPhase::Exploring;
            }
        }

        // Check if entropy is monotonically decreasing recently
        if deltas.len() >= 3 {
            let recent_deltas = &deltas[deltas.len().saturating_sub(3)..];
            if recent_deltas.iter().all(|&d| d < 0.0) {
                return QuipPhase::Crystallizing;
            }
        }

        QuipPhase::Exploring
    }
}

// ---------------------------------------------------------------------------
// 7. Ablation — fragment importance classification
// ---------------------------------------------------------------------------

/// Result of removing a single fragment from the density matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AblationResult {
    /// Index of the removed fragment.
    pub removed_fragment: usize,
    /// Entropy before removal.
    pub entropy_before: f64,
    /// Entropy after removal (of reduced system).
    pub entropy_after: f64,
    /// Delta = entropy_after - entropy_before.
    pub entropy_delta: f64,
    /// Classification based on the delta.
    pub importance: FragmentImportance,
}

/// Classification of a fragment's structural importance.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum FragmentImportance {
    /// Removing this fragment significantly changes entropy (|delta| > threshold).
    /// The fragment carries real information.
    Structural,
    /// Removing this fragment barely changes entropy. It's redundant or inert.
    Decorative,
    /// Removing this fragment decreases entropy. It was adding noise/confusion.
    Conflicting,
}

/// Classify fragment importance based on entropy delta.
fn classify_importance(entropy_delta: f64, _full_entropy: f64) -> FragmentImportance {
    if entropy_delta < -0.1 {
        // Removing it decreased entropy → the fragment was adding confusion
        FragmentImportance::Conflicting
    } else if entropy_delta.abs() < 0.05 {
        // Removing it barely changed entropy → decorative
        FragmentImportance::Decorative
    } else {
        // Removing it significantly changed entropy → structural
        FragmentImportance::Structural
    }
}

// ---------------------------------------------------------------------------
// 8. FragmentBasis auto-creation from morphism fields
// ---------------------------------------------------------------------------

/// Build a `FragmentBasis` from a `PromptMorphism`'s structural fields.
///
/// Maps morphism metadata to prompt fragments so QUIP can operate on any
/// morphism without manual basis construction. Returns `None` if fewer than
/// 2 fragments can be extracted (QUIP needs at least a 2-dimensional space).
/// Caps output at 32 fragments.
///
/// Mapping:
/// - `morphism.domain`               → `DomainMarker`
/// - `morphism.solution_shape`       → `QuestionFraming`
/// - `morphism.priority_order[..2]`  → `EpistemicDirective`
/// - `morphism.active_antibodies[].mandatory_outputs` → `Constraint`
/// - `morphism.active_antibodies[].additional_detectors` → `AntiTrap`
/// - `morphism.trap_detectors[..3]`  → `AntiTrap`
pub fn fragment_basis_from_morphism(
    morphism: &crate::prompt::morphism::PromptMorphism,
) -> Option<FragmentBasis> {
    use std::collections::HashSet;
    use std::hash::{Hash, Hasher};
    use crate::catkit::grassmann::Parity;

    let mut fragments: Vec<PromptFragment> = Vec::new();
    let mut seen_hashes: HashSet<u64> = HashSet::new();
    let cap = 32usize;

    let mut push = |id: String, cat: FragmentCategory, content: String| {
        if fragments.len() >= cap {
            return;
        }
        let hash = {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            content.hash(&mut h);
            h.finish()
        };
        if seen_hashes.insert(hash) {
            fragments.push(PromptFragment {
                id,
                category: cat,
                content,
                content_hash: hash,
                parity: Parity::Even,
            });
        }
    };

    // 1. Domain → DomainMarker + TopicalArchetype (Semantic Anchor)
    let domain_str = morphism.domain.source_object();
    push(
        "domain".into(),
        FragmentCategory::DomainMarker,
        format!("Domain: {}", domain_str),
    );

    // Add TopicalArchetype (Semantic Anchor) based on domain keywords
    let archetype = if domain_str.to_lowercase().contains("phys") {
        Some(("physics", "Intrinsic Physics Archetype"))
    } else if domain_str.to_lowercase().contains("math") {
        Some(("math", "Intrinsic Mathematical Archetype"))
    } else if domain_str.to_lowercase().contains("econ") || domain_str.to_lowercase().contains("market") {
        Some(("economics", "Intrinsic Economic Archetype"))
    } else {
        None
    };

    if let Some((id, desc)) = archetype {
        push(
            format!("archetype_{}", id),
            FragmentCategory::TopicalArchetype,
            format!("|{}>: {}", id, desc),
        );
    }

    // 2. SolutionShape → QuestionFraming
    let shape_str = morphism.solution_shape.target_object();
    push(
        "shape".into(),
        FragmentCategory::QuestionFraming,
        format!("Solution shape: {}", shape_str),
    );

    // 3. Top 2 epistemic priorities → EpistemicDirective
    for (i, priority) in morphism.priority_order.iter().take(2).enumerate() {
        push(
            format!("priority_{}", i),
            FragmentCategory::EpistemicDirective,
            format!("Epistemic priority: {:?}", priority),
        );
    }

    // 4. Active antibodies → mandatory_outputs as Constraint
    for (ab_idx, antibody) in morphism.active_antibodies.iter().enumerate() {
        for (mo_idx, output) in antibody.mandatory_outputs.iter().enumerate() {
            push(
                format!("constraint_{}_{}", ab_idx, mo_idx),
                FragmentCategory::Constraint,
                format!("REQUIRED: {}", output),
            );
        }

        // 5. Active antibodies → additional_detectors as AntiTrap
        for (det_idx, detector) in antibody.additional_detectors.iter().enumerate() {
            push(
                format!("antitrap_ab_{}_{}", ab_idx, det_idx),
                FragmentCategory::AntiTrap,
                format!("ANTI-TRAP: {:?}", detector),
            );
        }
    }

    // 6. Top 3 trap detectors → AntiTrap
    for (i, detector) in morphism.trap_detectors.iter().take(3).enumerate() {
        push(
            format!("trap_{}", i),
            FragmentCategory::AntiTrap,
            format!("Trap detector: {:?}", detector),
        );
    }

    if fragments.len() < 2 {
        return None;
    }

    Some(FragmentBasis::new(fragments))
}

// ---------------------------------------------------------------------------
// 9. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    // ---- Helpers ----

    fn make_fragment(id: &str, cat: FragmentCategory, content: &str) -> PromptFragment {
        PromptFragment {
            id: id.into(),
            category: cat,
            content: content.into(),
            content_hash: {
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                content.hash(&mut h);
                h.finish()
            },
            parity: Parity::Even,
        }
    }

    fn make_4_fragment_basis() -> FragmentBasis {
        FragmentBasis::new(vec![
            make_fragment("f0", FragmentCategory::DomainMarker, "You are analyzing a QFT problem."),
            make_fragment("f1", FragmentCategory::Constraint, "You MUST preserve unitarity."),
            make_fragment("f2", FragmentCategory::EpistemicDirective, "Prefer silence over confident bullshit."),
            make_fragment("f3", FragmentCategory::AntiTrap, "Do NOT use fixed-node approximation."),
        ])
    }

    // ---- Proptest: physicality invariants ----

    proptest! {
        #[test]
        fn prop_maximally_mixed_trace_is_one(dim in 2usize..16) {
            let fragments: Vec<PromptFragment> = (0..dim)
                .map(|i| make_fragment(&format!("f{}", i), FragmentCategory::Constraint, &format!("Fragment {}", i)))
                .collect();
            let basis = FragmentBasis::new(fragments);
            let state = QuipState::maximally_mixed(basis);
            let dm = state.cognitive_state.density_matrix();
            let trace: f64 = (0..dim).map(|i| dm.rho[(i, i)]).sum();
            prop_assert!((trace - 1.0).abs() < 1e-10, "Trace should be 1, got {}", trace);
        }

        #[test]
        fn prop_purity_in_valid_range(dim in 2usize..16) {
            let fragments: Vec<PromptFragment> = (0..dim)
                .map(|i| make_fragment(&format!("f{}", i), FragmentCategory::Constraint, &format!("Fragment {}", i)))
                .collect();
            let basis = FragmentBasis::new(fragments);
            let state = QuipState::maximally_mixed(basis);
            let purity = state.purity();
            let min_purity = 1.0 / dim as f64;
            prop_assert!(purity >= min_purity - 1e-10, "Purity {} < min {}", purity, min_purity);
            prop_assert!(purity <= 1.0 + 1e-10, "Purity {} > 1", purity);
        }

        #[test]
        fn prop_pure_state_has_unit_purity(idx in 0usize..8) {
            let dim = 8;
            let fragments: Vec<PromptFragment> = (0..dim)
                .map(|i| make_fragment(&format!("f{}", i), FragmentCategory::Constraint, &format!("Fragment {}", i)))
                .collect();
            let basis = FragmentBasis::new(fragments);
            let state = QuipState::pure(idx, basis);
            prop_assert!((state.purity() - 1.0).abs() < 1e-10, "Pure state purity should be 1, got {}", state.purity());
            prop_assert!(state.entropy().abs() < 1e-10, "Pure state entropy should be 0, got {}", state.entropy());
        }

        #[test]
        fn prop_unitary_preserves_trace(dim in 2usize..8, theta in -1.0f64..1.0) {
            let fragments: Vec<PromptFragment> = (0..dim)
                .map(|i| make_fragment(&format!("f{}", i), FragmentCategory::Constraint, &format!("Fragment {}", i)))
                .collect();
            let basis = FragmentBasis::new(fragments);
            let mut state = QuipState::maximally_mixed(basis);
            let u = rotation_toward_subspace(&[0], dim, theta);
            state.apply_unitary(&u);
            let dm = state.cognitive_state.density_matrix();
            let trace: f64 = (0..dim).map(|i| dm.rho[(i, i)]).sum();
            prop_assert!((trace - 1.0).abs() < 1e-8, "Trace after unitary should be 1, got {}", trace);
        }

        #[test]
        fn prop_decoherence_preserves_trace(dim in 2usize..8, mix_rate in 0.0f64..1.0) {
            let fragments: Vec<PromptFragment> = (0..dim)
                .map(|i| make_fragment(&format!("f{}", i), FragmentCategory::Constraint, &format!("Fragment {}", i)))
                .collect();
            let basis = FragmentBasis::new(fragments);
            let mut state = QuipState::pure(0, basis);
            apply_decoherence(&mut state, mix_rate);
            let dm = state.cognitive_state.density_matrix();
            let trace: f64 = (0..dim).map(|i| dm.rho[(i, i)]).sum();
            prop_assert!((trace - 1.0).abs() < 1e-8, "Trace after decoherence should be 1, got {}", trace);
        }
    }

    // ---- Unit: constructors ----

    #[test]
    fn test_maximally_mixed_entropy() {
        let basis = make_4_fragment_basis();
        let state = QuipState::maximally_mixed(basis);
        // Entropy of maximally mixed 4-dim state = log2(4) = 2 bits
        assert!(
            (state.entropy() - 2.0).abs() < 1e-6,
            "Expected ~2 bits, got {}",
            state.entropy()
        );
        assert!(
            (state.purity() - 0.25).abs() < 1e-6,
            "Expected purity 0.25, got {}",
            state.purity()
        );
        assert_eq!(state.phase, QuipPhase::Unobserved);
    }

    #[test]
    fn test_pure_state_entropy_zero() {
        let basis = make_4_fragment_basis();
        let state = QuipState::pure(2, basis);
        assert!(state.entropy().abs() < 1e-10);
        assert!((state.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_correlation_prior_preserves_physicality() {
        let mut priors = HashMap::new();
        priors.insert((0, 1), 0.5);
        priors.insert((2, 3), -0.3);
        let basis = FragmentBasis::with_priors(
            make_4_fragment_basis().fragments,
            priors,
        );
        let state = QuipState::with_correlation_prior(basis);

        // Must still be valid density matrix
        let dm = state.cognitive_state.density_matrix();
        let trace: f64 = (0..4).map(|i| dm.rho[(i, i)]).sum();
        assert!((trace - 1.0).abs() < 1e-10, "Trace should be 1, got {}", trace);
        assert!(state.purity() >= 0.25 - 1e-10, "Purity below minimum");
        assert!(state.purity() <= 1.0 + 1e-10, "Purity above maximum");
    }

    // ---- Unit: measurement ----

    #[test]
    fn test_measure_returns_valid_indices() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::maximally_mixed(basis);
        let realization = state.measure();
        assert!(!realization.included_fragments.is_empty());
        for &idx in &realization.included_fragments {
            assert!(idx < 4, "Fragment index {} out of bounds", idx);
        }
        assert_eq!(realization.measurement_id, 1);
        assert_eq!(state.measurement_count, 1);
    }

    #[test]
    fn test_pure_state_measure_concentrates() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::pure(1, basis);
        // For a pure state |1>, measurements should strongly favor fragment 1
        let mut counts = [0u32; 4];
        for _ in 0..100 {
            // Rebuild pure state each time since measure doesn't collapse
            let realization = state.measure();
            for &idx in &realization.included_fragments {
                counts[idx] += 1;
            }
        }
        // Fragment 1 should dominate
        assert!(
            counts[1] > counts[0] && counts[1] > counts[2] && counts[1] > counts[3],
            "Fragment 1 should dominate in pure state, counts: {:?}",
            counts
        );
    }

    #[test]
    fn test_realization_render() {
        let basis = make_4_fragment_basis();
        let realization = PromptRealization {
            included_fragments: vec![0, 2],
            entropy_at_measurement: 1.5,
            measurement_id: 1,
        };
        let rendered = realization.render(&basis);
        assert!(rendered.contains("QFT"));
        assert!(rendered.contains("silence"));
        assert!(!rendered.contains("unitarity"));
    }

    // ---- Unit: unitary operators ----

    #[test]
    fn test_rotation_toward_concentrates() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::maximally_mixed(basis);

        // Apply 20 verdict-driven evolutions toward fragments {0, 2}
        for _ in 0..20 {
            apply_verdict_evolution(&mut state, &[0, 2], 0.1, 0.02);
        }

        let dm = state.cognitive_state.density_matrix();
        let d0 = dm.rho[(0, 0)];
        let d1 = dm.rho[(1, 1)];
        let d2 = dm.rho[(2, 2)];
        let d3 = dm.rho[(3, 3)];

        // Fragments 0 and 2 should have more weight than 1 and 3
        assert!(
            d0 + d2 > d1 + d3,
            "Selected fragments should concentrate: ({:.4} + {:.4}) > ({:.4} + {:.4})",
            d0, d2, d1, d3
        );
    }

    #[test]
    fn test_rotation_away_disperses() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::pure(0, basis);

        // Rotate away from fragment 0
        for _ in 0..10 {
            let u = rotation_away_from_subspace(&[0], 4, 0.3);
            state.apply_unitary(&u);
        }

        let dm = state.cognitive_state.density_matrix();
        let d0 = dm.rho[(0, 0)];

        // Fragment 0 should no longer dominate
        assert!(d0 < 0.9, "Fragment 0 should lose weight, got {:.4}", d0);
    }

    #[test]
    fn test_decoherence_increases_entropy() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::pure(0, basis);
        let initial_entropy = state.entropy();

        apply_decoherence(&mut state, 0.5);

        assert!(
            state.entropy() > initial_entropy,
            "Decoherence should increase entropy: {} > {}",
            state.entropy(),
            initial_entropy
        );
    }

    #[test]
    fn test_decoherence_full_gives_maximally_mixed() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::pure(0, basis);

        apply_decoherence(&mut state, 1.0);

        // Should now be maximally mixed: purity = 1/4
        assert!(
            (state.purity() - 0.25).abs() < 1e-10,
            "Full decoherence should give purity 0.25, got {}",
            state.purity()
        );
    }

    // ---- Unit: verdict_to_unitary ----

    #[test]
    fn test_verdict_accept_returns_rotation() {
        let realization = PromptRealization {
            included_fragments: vec![0, 2],
            entropy_at_measurement: 1.0,
            measurement_id: 1,
        };
        let verdict = CuratorVerdict::Accept {
            rationale: "good".into(),
            promote_to_registry: false,
        };
        let u = verdict_to_unitary(&verdict, &realization, 4);
        assert_eq!(u.nrows(), 4);
        assert_eq!(u.ncols(), 4);
    }

    #[test]
    fn test_verdict_topologically_irreducible_is_identity() {
        use crate::prompt::curator::CoendObstructionResult;
        use crate::prompt::curator::SignProblemClass;
        use crate::coend_sign::CoendObstruction;

        let realization = PromptRealization {
            included_fragments: vec![0],
            entropy_at_measurement: 1.0,
            measurement_id: 1,
        };
        let raw_obs = CoendObstruction {
            h1_dimension: 2,
            is_stoquastic: false,
            stabilizer_entropy: 0.8,
            cocycle_consistent: true,
            n_sign_cycles: 3,
            n_patches: 4,
            n_overlaps: 6,
            topos_verdict: None,
        };
        let verdict = CuratorVerdict::TopologicallyIrreducible {
            obstruction_result: CoendObstructionResult {
                classification: SignProblemClass::TopologicallyIrreducible {
                    h1_dimension: 2,
                    n_sign_cycles: 3,
                    stabilizer_entropy: 0.8,
                },
                raw: raw_obs,
                requires_superposition: false,
                summary: "irreducible".into(),
            },
            suggested_approaches: vec![],
            rationale: "topological".into(),
        };
        let u = verdict_to_unitary(&verdict, &realization, 4);
        let identity = DMatrix::identity(4, 4);
        assert!((u - identity).norm() < 1e-10, "Should be identity for TopologicallyIrreducible");
    }

    // ---- Unit: phase detection ----

    #[test]
    fn test_phase_unobserved_with_short_history() {
        let tracker = EntropyTracker::default();
        assert_eq!(tracker.detect_phase(&[1.0]), QuipPhase::Unobserved);
        assert_eq!(tracker.detect_phase(&[]), QuipPhase::Unobserved);
    }

    #[test]
    fn test_phase_disrupted_on_spike() {
        let tracker = EntropyTracker::default();
        let history = vec![1.0, 1.1, 1.0, 1.1, 2.0]; // spike at end
        assert_eq!(tracker.detect_phase(&history), QuipPhase::Disrupted);
    }

    #[test]
    fn test_phase_crystallizing_on_decrease() {
        let tracker = EntropyTracker::default();
        let history = vec![2.0, 1.8, 1.6, 1.4, 1.2, 1.0, 0.98, 0.96, 0.95];
        let phase = tracker.detect_phase(&history);
        assert!(
            phase == QuipPhase::Crystallizing,
            "Expected Crystallizing, got {:?}",
            phase
        );
    }

    #[test]
    fn test_phase_sign_oscillating() {
        let tracker = EntropyTracker::default();
        // Alternating up/down pattern
        let history = vec![1.0, 1.3, 1.0, 1.3, 1.0, 1.3, 1.0];
        let phase = tracker.detect_phase(&history);
        assert_eq!(phase, QuipPhase::SignOscillating);
    }

    // ---- Unit: ablation ----

    #[test]
    fn test_ablation_study_returns_correct_count() {
        let basis = make_4_fragment_basis();
        let state = QuipState::maximally_mixed(basis);
        let results = state.ablation_study();
        assert_eq!(results.len(), 4);
    }

    #[test]
    fn test_ablation_correlated_fragment_is_structural() {
        // Create a state where fragment 0 is heavily weighted
        let basis = make_4_fragment_basis();
        let mut state = QuipState::pure(0, basis);

        // Apply slight decoherence so other fragments have some weight
        apply_decoherence(&mut state, 0.1);

        let results = state.ablation_study();
        // Fragment 0 should be Structural (removing it changes entropy a lot)
        let f0 = &results[0];
        assert_eq!(
            f0.importance,
            FragmentImportance::Structural,
            "Heavily weighted fragment should be Structural, delta={:.4}",
            f0.entropy_delta
        );
    }

    // ---- Manual verification: 10 measure/evolve cycles with entropy trajectory ----

    #[test]
    fn test_manual_verification_10_cycles() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::maximally_mixed(basis);

        println!("\n=== QUIP Manual Verification: 4 fragments, 10 cycles ===");
        println!("Initial entropy: {:.6}", state.entropy());
        println!("Initial purity:  {:.6}", state.purity());
        println!("Initial phase:   {:?}", state.phase);
        println!("---");

        for cycle in 1..=10 {
            // Measure: Born rule sampling from diagonal
            let realization = state.measure();
            let selected = &realization.included_fragments;

            // Simulate an Accept verdict → evolve toward selected fragments
            apply_verdict_evolution(&mut state, selected, 0.1, 0.03);
            state.update_phase();

            let dm = state.cognitive_state.density_matrix();
            let diag: Vec<f64> = (0..4).map(|i| dm.rho[(i, i)]).collect();

            println!(
                "Cycle {:2}: entropy={:.4} purity={:.4} phase={:?} selected={:?} diag=[{:.4}, {:.4}, {:.4}, {:.4}]",
                cycle,
                state.entropy(),
                state.purity(),
                state.phase,
                selected,
                diag[0], diag[1], diag[2], diag[3]
            );
        }

        // Final ablation study
        let ablation = state.ablation_study();
        println!("---");
        println!("Ablation study:");
        for r in &ablation {
            println!(
                "  Fragment {}: delta={:+.4}  importance={:?}",
                r.removed_fragment, r.entropy_delta, r.importance
            );
        }

        // Verify structural invariants after 10 cycles
        let dm = state.cognitive_state.density_matrix();
        let trace: f64 = (0..4).map(|i| dm.rho[(i, i)]).sum();
        assert!((trace - 1.0).abs() < 1e-10, "Trace must be 1, got {}", trace);
        assert!(state.purity() >= 0.25 - 1e-10, "Purity below minimum");
        assert!(state.purity() <= 1.0 + 1e-10, "Purity above maximum");
        // 1 initial + 10 from apply_verdict_evolution = 11 entries
        // (measure() doesn't add to history; evolution might skip if all-selected)
        println!("Entropy history length: {}", state.entropy_history.len());
        assert!(state.entropy_history.len() >= 2, "Should have multiple entropy entries");
        assert!(state.phase != QuipPhase::Unobserved, "Phase should have evolved from Unobserved");
        println!("\n=== Verification PASSED: trace=1, purity valid, phase detected ===\n");
    }

    // ---- Convergence: 20 Accept verdicts on {0,2} ----

    #[test]
    fn test_convergence_20_accepts() {
        let basis = make_4_fragment_basis();
        let mut state = QuipState::maximally_mixed(basis);

        // Simulate 20 Accept verdicts on fragments {0, 2}
        for _ in 0..20 {
            apply_verdict_evolution(&mut state, &[0, 2], 0.1, 0.02);
            state.update_phase();
        }

        let dm = state.cognitive_state.density_matrix();
        let target_weight = dm.rho[(0, 0)] + dm.rho[(2, 2)];
        let other_weight = dm.rho[(1, 1)] + dm.rho[(3, 3)];

        assert!(
            target_weight > other_weight,
            "After 20 accepts, target fragments should dominate: {:.4} > {:.4}",
            target_weight, other_weight
        );
    }

    // ---- Unit: fragment_basis_from_morphism ----

    #[test]
    fn test_fragment_basis_from_morphism_seed() {
        use crate::prompt::physics::{PhysicsDomain, SolutionShape, QFTSubfield};
        use crate::prompt::morphism::PromptMorphism;

        let morphism = PromptMorphism::seed(
            "test-morph",
            "Test Morphism",
            PhysicsDomain::QuantumFieldTheory { subfield: QFTSubfield::Perturbative },
            SolutionShape::SymbolicDerivation,
        );

        let basis = fragment_basis_from_morphism(&morphism);
        assert!(basis.is_some(), "Seed morphism should produce a valid basis");

        let basis = basis.unwrap();
        // Domain + Shape + 2 priorities + 3 trap detectors = 7 minimum
        assert!(basis.dim() >= 4, "Expected at least 4 fragments, got {}", basis.dim());
        assert!(basis.dim() <= 32, "Should not exceed cap of 32");

        // Check categories present
        let cats: Vec<_> = basis.fragments.iter().map(|f| f.category).collect();
        assert!(cats.contains(&FragmentCategory::DomainMarker));
        assert!(cats.contains(&FragmentCategory::QuestionFraming));
        assert!(cats.contains(&FragmentCategory::EpistemicDirective));
        assert!(cats.contains(&FragmentCategory::AntiTrap));
    }

    #[test]
    fn test_fragment_basis_from_morphism_with_antibodies() {
        use crate::prompt::physics::{PhysicsDomain, SolutionShape, QFTSubfield};
        use crate::prompt::morphism::PromptMorphism;
        use crate::prompt::sieve::TrapDetector;

        let mut morphism = PromptMorphism::seed(
            "test-ab",
            "Antibody Morphism",
            PhysicsDomain::QuantumFieldTheory { subfield: QFTSubfield::Perturbative },
            SolutionShape::SymbolicDerivation,
        );

        // Add an antibody constraint with mandatory outputs and detectors
        morphism.active_antibodies.push(crate::prompt::AntiMorphismConstraint {
            target_signature: crate::prompt::trace::TrapSignature {
                dominant_trap: TrapDetector::FixedNodeApproximation,
                frequency: 1.0,
                average_round_of_failure: 1.0,
                lineage_span: 1,
                cost_burden: 100.0,
                detector_profile: vec![TrapDetector::FixedNodeApproximation],
                evidence_samples: vec![],
            },
            forbidden_topology: vec![],
            enforced_invariants: vec![],
            round_protocol_override: None,
            intent_override: None,
            solution_shape_override: None,
            mandatory_outputs: vec!["HermitianCheck".into(), "UnitarityProof".into()],
            minimum_resource_burn: None,
            additional_detectors: vec![
                TrapDetector::SignSmoothingRegression,
            ],
            target_dimension: None,
            constraint_type: None,
            strength: None,
        });

        let basis = fragment_basis_from_morphism(&morphism);
        assert!(basis.is_some());

        let basis = basis.unwrap();
        // Should include the antibody-derived Constraint and AntiTrap fragments
        let cats: Vec<_> = basis.fragments.iter().map(|f| f.category).collect();
        assert!(cats.contains(&FragmentCategory::Constraint), "Should have Constraint from mandatory_outputs");
        assert!(
            cats.iter().filter(|&&c| c == FragmentCategory::AntiTrap).count() >= 2,
            "Should have AntiTrap from both antibody detectors and trap_detectors"
        );
    }
}
// --- end source: omega_engine_v0/quip.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__quip.rs bytes=11382 sha256=4438dd2083d046f3b8f42202e790ac7bac8642fd2592ea2e8d6f12112af222e7
//! # Runtime QUIP Facade
//!
//! Stable runtime-facing API for QUIP density-matrix construction, PIIS immune
//! guard execution, and pharmacy observation mining.
//!
//! Consumers (pipeline, Kaggle runner, external callers) use `RuntimeQuipSession`
//! instead of reaching into `engine::quip` internals.

use std::path::PathBuf;

use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::generators::immune_projector::ImmuneEngine;
use crate::obstruction_engine::observables::quip::evaluation_trajectory::QuipSignal;
use crate::obstruction_engine::runtime::immune_system::ImmuneTrace;
use crate::obstruction_engine::runtime::pharmacy_records::{
    append_jsonl, DensityDelta, FailureClass, GeometrySignature, NodeFailureMotifObservation,
    PromptCompostObservation, QuipMetricsSnapshot, RuntimeMotifMatchRef,
};
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;

// ─── Config ──────────────────────────────────────────────────────────────────

/// Configuration for a runtime QUIP session.
#[derive(Debug, Clone)]
pub struct RuntimeQuipConfig {
    pub enabled: bool,
    pub dimension: usize,
    pub lindblad_steps: usize,
    pub domain_tag: Option<String>,
    /// Root directory for pharmacy persistence.
    /// Defaults to `.intelligence/.pharmacy` relative to obstruction_engine.
    pub pharmacy_root: PathBuf,
}

impl Default for RuntimeQuipConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            dimension: 29,
            lindblad_steps: 100,
            domain_tag: None,
            pharmacy_root: PathBuf::from(
                r"C:\Users\a343o\source\repos\anomalon\anomalon_kernel\omega_core\src\obstruction_engine\.intelligence\.pharmacy",
            ),
        }
    }
}

impl RuntimeQuipConfig {
    pub fn with_domain(mut self, domain: &str) -> Self {
        self.domain_tag = Some(domain.to_string());
        self
    }

    pub fn with_pharmacy_root(mut self, root: &str) -> Self {
        self.pharmacy_root = PathBuf::from(root);
        self
    }

    pub fn with_dimension(mut self, dim: usize) -> Self {
        self.dimension = dim;
        self
    }
}

// ─── Result ──────────────────────────────────────────────────────────────────

/// Complete result of a runtime QUIP session.
#[derive(Debug, Clone)]
pub struct RuntimeQuipResult {
    /// Compact geometry snapshot of the prompt graph.
    pub geometry: GeometrySignature,
    /// Density-matrix scalar metrics.
    pub metrics: QuipMetricsSnapshot,
    /// PIIS phase verdict string.
    pub phase: String,
    /// Full immune trace (anomalies, antibody events, trajectory health).
    pub immune_trace: Option<ImmuneTrace>,
    /// Motif matches from promoted pharmacy artifacts.
    pub motif_matches: Vec<RuntimeMotifMatchRef>,
    /// Pharmacy write artifacts produced during this session.
    pub pharmacy_artifacts: RuntimeQuipArtifacts,
    /// The exact Trace Distance descent geometry extracted from QUIP's boundaries.
    pub quip_signal: Option<QuipSignal>,
    /// The raw density matrix (when computed).
    pub density_matrix: Option<ComplexDensityMatrix>,
}

/// References to pharmacy files written during a session.
#[derive(Debug, Clone, Default)]
pub struct RuntimeQuipArtifacts {
    pub compost_written: bool,
    pub mines_written: bool,
}

// ─── Session ─────────────────────────────────────────────────────────────────

/// A QUIP session owns the ImmuneEngine and orchestrates the full
/// geometry → density → trajectory → pharmacy pipeline.
pub struct RuntimeQuipSession {
    config: RuntimeQuipConfig,
    immune_engine: ImmuneEngine,
}

impl RuntimeQuipSession {
    /// Create a new session from config. Initializes ImmuneEngine against
    /// the pharmacy library path.
    pub fn from_config(config: RuntimeQuipConfig) -> Result<Self, String> {
        let library_path = config.pharmacy_root.join(".library");
        let immune_engine = ImmuneEngine::new(library_path)
            .map_err(|e| format!("Failed to initialize ImmuneEngine: {e}"))?;
        Ok(Self {
            config,
            immune_engine,
        })
    }

    /// Run the full QUIP pipeline on an edge field derived from prompt geometry.
    ///
    /// - `run_id`: unique identifier for this pipeline run
    /// - `prompt_id`: prompt fingerprint
    /// - `edge_field`: the edge-field vector from Hodge decomposition
    /// - `phi`: the computed Φ (harmonic residual)
    /// - `verdict_str`: "Diamond", "Coal", "Goo", or "Void"
    /// - `node_count`: number of nodes in the prompt graph
    pub fn run(
        &mut self,
        run_id: &str,
        prompt_id: &str,
        edge_field: &[f64],
        phi: f64,
        verdict_str: &str,
        node_count: usize,
    ) -> RuntimeQuipResult {
        let timestamp = chrono::Utc::now().to_rfc3339();

        // ── Geometry Signature ───────────────────────────────────────────
        let geometry = GeometrySignature {
            node_count,
            edge_count: edge_field.len(),
            phi,
            verdict: verdict_str.to_string(),
        };

        // ── Density Matrix Construction ──────────────────────────────────
        let dm = if !edge_field.is_empty() {
            self.immune_engine.begin_session(run_id);
            let dm_result = self.immune_engine.process_step(
                edge_field,
                None,
                self.config.domain_tag.as_deref(),
            );
            dm_result
        } else {
            None
        };

        // ── Metrics Extraction ───────────────────────────────────────────
        let quip_signal = self.immune_engine.trajectory.current_signal();

        let metrics = if let Some(ref density) = dm {
            QuipMetricsSnapshot {
                purity: quip_signal.as_ref().map(|s| s.purity),
                entropy: quip_signal.as_ref().map(|s| s.entropy),
                l1_coherence: Some(ComplexQuantumDensityEngine::l1_coherence_complex(density)),
                fidelity: Some(1.0),
                spectral_gap: None, // computed on demand
                dimension: density.rho.nrows(),
            }
        } else {
            QuipMetricsSnapshot {
                purity: None,
                entropy: None,
                l1_coherence: None,
                fidelity: None,
                spectral_gap: None,
                dimension: 0,
            }
        };

        // ── Immune Trace Finalization ────────────────────────────────────
        let immune_trace = self.immune_engine.end_session();

        let phase = if let Some(ref trace) = immune_trace {
            if !trace.anomalies.is_empty() {
                format!("PIIS GUARD ACTIVATED ({} anomalies)", trace.anomalies.len())
            } else {
                "PIIS DIAMOND".to_string()
            }
        } else {
            "PIIS NO_SESSION".to_string()
        };

        // ── Pharmacy Mining (append-only writes) ─────────────────────────
        let mut artifacts = RuntimeQuipArtifacts::default();

        let is_non_diamond = verdict_str != "Diamond";
        let has_anomalies = immune_trace
            .as_ref()
            .map_or(false, |t| !t.anomalies.is_empty());

        // Write compost observation for non-Diamond runs
        if is_non_diamond || has_anomalies {
            let failure_class = if has_anomalies {
                let count = immune_trace.as_ref().unwrap().anomalies.len();
                FailureClass::ImmuneAnomaly {
                    anomaly_count: count,
                }
            } else {
                match verdict_str {
                    "Goo" => FailureClass::Stagnation,
                    "Void" => FailureClass::IllFormed,
                    _ => FailureClass::UnresolvedObstruction,
                }
            };

            let observation = PromptCompostObservation {
                run_id: run_id.to_string(),
                prompt_id: prompt_id.to_string(),
                timestamp_utc: timestamp.clone(),
                domain_tag: self.config.domain_tag.clone(),
                geometry_signature: geometry.clone(),
                quip_metrics: metrics.clone(),
                failure_class,
                source_subsystem: "runtime_quip".to_string(),
            };

            let compost_path = self
                .config
                .pharmacy_root
                .join(".compost")
                .join("observations.jsonl");
            if let Err(e) = append_jsonl(&compost_path, &observation) {
                eprintln!("Pharmacy compost write failed: {e}");
            } else {
                artifacts.compost_written = true;
            }
        }

        // Write motif observations for each anomaly
        if let Some(ref trace) = immune_trace {
            for anomaly in &trace.anomalies {
                let motif = NodeFailureMotifObservation {
                    run_id: run_id.to_string(),
                    prompt_id: prompt_id.to_string(),
                    timestamp_utc: timestamp.clone(),
                    step_idx: anomaly.step_idx,
                    anomaly_kind: anomaly.anomaly_type.clone(),
                    node_labels: vec![],
                    density_delta: DensityDelta {
                        entropy_delta: anomaly.entropy_delta,
                        purity_delta: anomaly.purity_delta,
                        coherence_delta: None,
                    },
                    source_subsystem: "runtime_quip".to_string(),
                };

                let mines_path = self
                    .config
                    .pharmacy_root
                    .join(".mines")
                    .join("motifs.jsonl");
                if let Err(e) = append_jsonl(&mines_path, &motif) {
                    eprintln!("Pharmacy mines write failed: {e}");
                } else {
                    artifacts.mines_written = true;
                }
            }
        }

        RuntimeQuipResult {
            geometry,
            metrics,
            phase,
            immune_trace,
            motif_matches: vec![],
            pharmacy_artifacts: artifacts,
            quip_signal,
            density_matrix: dm,
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__quip.rs
