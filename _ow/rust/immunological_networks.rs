// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__immunological_networks.rs bytes=16938 sha256=2d6817f01ca464d5d40a3d35c878ea89d19fd98e63ae6e5d1978d61d24fc6fc0
//! --- yaml
//! title: immunological_networks
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Topos Theory / VSA / Dynamical Systems
//! substrate: Rust
//! ---
//! # L042 — Immunological Networks
//!
//! **Core thesis:** The immune system is a strict Boolean state-machine
//! executing dynamic topological pattern matching in high-dimensional space.
//!
//! 1. Antigen-Antibody Binding ≡ Cosine similarity in VSA space.
//!    Binding affinity is the inner product of hyperdimensional molecular
//!    shape vectors.
//! 2. Cytokine Storms ≡ Unbounded Lyapunov exponents. When the signaling
//!    graph's maximal Lyapunov exponent λ_max > 0, the cytokine cascade
//!    diverges exponentially — a chaotic runaway.
//! 3. T-Cell Selection ≡ Autopoietic boundary constraint. T-cells that
//!    bind self-antigens above a threshold are eliminated (negative selection),
//!    while those that bind MHC above a minimum survive (positive selection).
//!
//! Tower bridges:
//!   down → l042::ring (algebraic structure of receptor binding)
//!   across → l039::complex_attractors (Lyapunov/chaos machinery)
//!   up → l030::biological_cobordisms (cellular fate maps)

// ---------------------------------------------------------------------------
// 1. VSA Molecular Shape Representation
// ---------------------------------------------------------------------------

/// A molecular shape encoded as a high-dimensional VSA vector.
/// Both antigens and antibodies live in the same hyperdimensional space.
#[derive(Debug, Clone)]
pub struct MolecularShape {
    pub name: String,
    pub epitope: Vec<f64>,
}

impl MolecularShape {
    /// Create a molecular shape with a deterministic pseudo-random epitope.
    pub fn from_seed(name: &str, dim: usize, seed: u64) -> Self {
        let mut vec = Vec::with_capacity(dim);
        let mut state = seed;
        for _ in 0..dim {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            // Bipolar encoding: {-1, +1}
            let bit = (state >> 33) & 1;
            vec.push(if bit == 0 { -1.0 } else { 1.0 });
        }
        Self {
            name: name.to_string(),
            epitope: vec,
        }
    }

    /// Cosine similarity: the binding affinity metric.
    pub fn binding_affinity(&self, other: &MolecularShape) -> f64 {
        let dot: f64 = self
            .epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| a * b)
            .sum();
        let norm_a: f64 = self.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = other.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm_a < 1e-15 || norm_b < 1e-15 {
            return 0.0;
        }
        dot / (norm_a * norm_b)
    }

    /// L1 distance between two molecular shapes.
    pub fn l1_distance(&self, other: &MolecularShape) -> f64 {
        self.epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

// ---------------------------------------------------------------------------
// 2. Antigen-Antibody Binding (Sheaf Section Matching)
// ---------------------------------------------------------------------------

/// Result of an antigen-antibody binding test.
#[derive(Debug, Clone)]
pub struct BindingResult {
    pub antigen: String,
    pub antibody: String,
    pub affinity: f64,
    pub binds: bool,
}

/// Test binding between an antigen and an antibody.
/// Binding occurs if cosine similarity exceeds the threshold.
pub fn test_binding(
    antigen: &MolecularShape,
    antibody: &MolecularShape,
    threshold: f64,
) -> BindingResult {
    let affinity = antigen.binding_affinity(antibody);
    BindingResult {
        antigen: antigen.name.clone(),
        antibody: antibody.name.clone(),
        affinity,
        binds: affinity >= threshold,
    }
}

/// Find the best-matching antibody for a given antigen from a repertoire.
pub fn best_match(antigen: &MolecularShape, repertoire: &[MolecularShape]) -> Option<(usize, f64)> {
    if repertoire.is_empty() {
        return None;
    }
    let mut best_idx = 0;
    let mut best_affinity = f64::NEG_INFINITY;
    for (i, ab) in repertoire.iter().enumerate() {
        let aff = antigen.binding_affinity(ab);
        if aff > best_affinity {
            best_affinity = aff;
            best_idx = i;
        }
    }
    Some((best_idx, best_affinity))
}

// ---------------------------------------------------------------------------
// 3. Cytokine Signaling Graph & Storm Detection (Lyapunov)
// ---------------------------------------------------------------------------

/// A cytokine signaling graph: nodes are cytokines, edges are
/// activating (+) or inhibiting (-) interactions with weights.
#[derive(Debug, Clone)]
pub struct CytokineGraph {
    /// Number of cytokine species.
    pub n: usize,
    /// Adjacency/interaction matrix W[i][j]: influence of j on i.
    pub weights: Vec<Vec<f64>>,
    /// Current concentration levels.
    pub concentrations: Vec<f64>,
}

impl CytokineGraph {
    /// Create a new cytokine graph with `n` species and zero interactions.
    pub fn new(n: usize) -> Self {
        Self {
            n,
            weights: vec![vec![0.0; n]; n],
            concentrations: vec![1.0; n],
        }
    }

    /// Set the interaction weight from cytokine `src` → `dst`.
    pub fn set_interaction(&mut self, src: usize, dst: usize, weight: f64) {
        if src < self.n && dst < self.n {
            self.weights[dst][src] = weight;
        }
    }

    /// One step of the discrete cytokine dynamics:
    ///   c_i(t+1) = max(0, c_i(t) + Σ_j W[i][j] * c_j(t))
    /// Concentrations are clamped to [0, ∞).
    pub fn step(&mut self) {
        let mut next = vec![0.0_f64; self.n];
        for i in 0..self.n {
            let mut influence = 0.0_f64;
            for j in 0..self.n {
                influence += self.weights[i][j] * self.concentrations[j];
            }
            next[i] = (self.concentrations[i] + influence).max(0.0);
        }
        self.concentrations = next;
    }

    /// Run the dynamics for `steps` iterations and return the trajectory.
    pub fn run(&mut self, steps: usize) -> Vec<Vec<f64>> {
        let mut trajectory = Vec::with_capacity(steps + 1);
        trajectory.push(self.concentrations.clone());
        for _ in 0..steps {
            self.step();
            trajectory.push(self.concentrations.clone());
        }
        trajectory
    }
}

/// Result of cytokine storm detection.
#[derive(Debug, Clone)]
pub struct CytokineStormResult {
    /// Estimated maximal Lyapunov exponent from the trajectory.
    pub max_lyapunov_exponent: f64,
    /// True if λ_max > 0 (exponential divergence = storm).
    pub is_storm: bool,
    /// Total cytokine load at final time step.
    pub final_load: f64,
    /// The l1-norm growth rate (log ratio of final/initial l1-norm).
    pub l1_growth_rate: f64,
}

/// Detect a cytokine storm by estimating the maximal Lyapunov exponent
/// from a concentration trajectory.
///
/// Method: Compute the log of the l1-norm growth between successive steps.
/// If the average growth rate > 0, the system is diverging exponentially.
pub fn detect_cytokine_storm(trajectory: &[Vec<f64>]) -> CytokineStormResult {
    if trajectory.len() < 2 {
        return CytokineStormResult {
            max_lyapunov_exponent: 0.0,
            is_storm: false,
            final_load: 0.0,
            l1_growth_rate: 0.0,
        };
    }

    let l1_norm = |v: &[f64]| -> f64 { v.iter().map(|x| x.abs()).sum() };

    let initial_norm = l1_norm(&trajectory[0]).max(1e-15);
    let final_norm = l1_norm(trajectory.last().unwrap()).max(1e-15);
    let t = (trajectory.len() - 1) as f64;

    // Lyapunov exponent estimate: λ ≈ (1/T) * ln(||x(T)|| / ||x(0)||)
    let l1_growth_rate = (final_norm / initial_norm).ln() / t;

    // Per-step log growth rates for a refined estimate.
    let mut log_growths = Vec::with_capacity(trajectory.len() - 1);
    for i in 1..trajectory.len() {
        let prev = l1_norm(&trajectory[i - 1]).max(1e-15);
        let curr = l1_norm(&trajectory[i]).max(1e-15);
        log_growths.push((curr / prev).ln());
    }
    let max_lyapunov = if log_growths.is_empty() {
        0.0
    } else {
        log_growths.iter().copied().sum::<f64>() / log_growths.len() as f64
    };

    CytokineStormResult {
        max_lyapunov_exponent: max_lyapunov,
        is_storm: max_lyapunov > 0.0,
        final_load: final_norm,
        l1_growth_rate,
    }
}

// ---------------------------------------------------------------------------
// 4. T-Cell Selection — Autopoietic Boundary Constraint
// ---------------------------------------------------------------------------

/// A T-cell receptor encoded in VSA space.
#[derive(Debug, Clone)]
pub struct TCell {
    pub id: usize,
    pub receptor: MolecularShape,
}

/// Result of thymic selection for a single T-cell.
#[derive(Debug, Clone, PartialEq)]
pub enum SelectionOutcome {
    /// Survived both positive and negative selection.
    Mature,
    /// Eliminated during negative selection (binds self too strongly).
    NegativelySelected,
    /// Eliminated during positive selection (fails to bind MHC).
    PositivelySelected,
}

/// T-cell thymic selection result.
#[derive(Debug, Clone)]
pub struct ThymicSelectionResult {
    pub outcomes: Vec<(usize, SelectionOutcome)>,
    pub survival_rate: f64,
    pub negative_selection_count: usize,
    pub positive_selection_count: usize,
}

/// Run thymic selection on a T-cell repertoire.
///
/// - Positive selection: T-cells must bind MHC with affinity ≥ `mhc_threshold`.
/// - Negative selection: T-cells binding any self-antigen with affinity ≥ `self_threshold`
///   are eliminated (autoimmunity prevention).
///
/// This is the autopoietic boundary: the system defines its own boundary
/// by eliminating components that fail the self/non-self partition.
pub fn thymic_selection(
    t_cells: &[TCell],
    mhc: &MolecularShape,
    self_antigens: &[MolecularShape],
    mhc_threshold: f64,
    self_threshold: f64,
) -> ThymicSelectionResult {
    let mut outcomes = Vec::with_capacity(t_cells.len());
    let mut neg_count = 0_usize;
    let mut pos_count = 0_usize;

    for tc in t_cells {
        // Positive selection: must bind MHC.
        let mhc_affinity = tc.receptor.binding_affinity(mhc);
        if mhc_affinity < mhc_threshold {
            pos_count += 1;
            outcomes.push((tc.id, SelectionOutcome::PositivelySelected));
            continue;
        }

        // Negative selection: must NOT bind self-antigens too strongly.
        let mut auto_reactive = false;
        for self_ag in self_antigens {
            if tc.receptor.binding_affinity(self_ag) >= self_threshold {
                auto_reactive = true;
                break;
            }
        }

        if auto_reactive {
            neg_count += 1;
            outcomes.push((tc.id, SelectionOutcome::NegativelySelected));
        } else {
            outcomes.push((tc.id, SelectionOutcome::Mature));
        }
    }

    let total = t_cells.len() as f64;
    let mature = outcomes
        .iter()
        .filter(|(_, o)| *o == SelectionOutcome::Mature)
        .count() as f64;

    ThymicSelectionResult {
        outcomes,
        survival_rate: if total > 0.0 { mature / total } else { 0.0 },
        negative_selection_count: neg_count,
        positive_selection_count: pos_count,
    }
}

// ---------------------------------------------------------------------------
// 5. Immune Repertoire Diversity (H^0 of the Receptor Sheaf)
// ---------------------------------------------------------------------------

/// Compute the Shannon entropy of the immune repertoire's binding profile.
/// Higher entropy → more diverse repertoire → better coverage.
pub fn repertoire_diversity(repertoire: &[MolecularShape], antigens: &[MolecularShape]) -> f64 {
    if repertoire.is_empty() || antigens.is_empty() {
        return 0.0;
    }

    // For each antigen, find the best-matching antibody and record the
    // binding strength. Then compute the entropy of the binding distribution.
    let mut binding_scores: Vec<f64> = Vec::with_capacity(antigens.len());
    for ag in antigens {
        let max_aff = repertoire
            .iter()
            .map(|ab| ag.binding_affinity(ab))
            .fold(f64::NEG_INFINITY, f64::max);
        binding_scores.push(max_aff.max(0.0));
    }

    // Normalize to a probability distribution.
    let total: f64 = binding_scores.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    let probs: Vec<f64> = binding_scores.iter().map(|s| s / total).collect();

    // Shannon entropy H = -Σ p_i * ln(p_i)
    probs
        .iter()
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.ln())
        .sum()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binding_affinity_self() {
        let mol = MolecularShape::from_seed("antigen_A", 500, 42);
        // Self-similarity should be 1.0.
        let aff = mol.binding_affinity(&mol);
        assert!((aff - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_binding_quasi_orthogonality() {
        let a = MolecularShape::from_seed("antigen_A", 1000, 1);
        let b = MolecularShape::from_seed("antibody_B", 1000, 2);
        let sim = a.binding_affinity(&b);
        // Random high-dim bipolar vectors are quasi-orthogonal.
        assert!(sim.abs() < 0.15, "Expected quasi-orthogonality, got {sim}");
    }

    #[test]
    fn test_binding_result() {
        let ag = MolecularShape::from_seed("pathogen", 500, 10);
        // An antibody with the same seed → identical → affinity = 1.0.
        let ab = MolecularShape::from_seed("antibody", 500, 10);
        let result = test_binding(&ag, &ab, 0.9);
        assert!(result.binds);
        assert!(result.affinity > 0.99);
    }

    #[test]
    fn test_cytokine_storm_stable() {
        let mut graph = CytokineGraph::new(3);
        // Weak inhibitory connections → stable system.
        graph.set_interaction(0, 1, -0.01);
        graph.set_interaction(1, 2, -0.01);
        graph.set_interaction(2, 0, -0.01);
        let trajectory = graph.run(50);
        let result = detect_cytokine_storm(&trajectory);
        assert!(!result.is_storm, "Stable system should not be a storm");
    }

    #[test]
    fn test_cytokine_storm_divergent() {
        let mut graph = CytokineGraph::new(3);
        // Strong positive feedback → divergence.
        graph.set_interaction(0, 1, 0.5);
        graph.set_interaction(1, 2, 0.5);
        graph.set_interaction(2, 0, 0.5);
        let trajectory = graph.run(20);
        let result = detect_cytokine_storm(&trajectory);
        assert!(result.is_storm, "Positive feedback should cause storm");
        assert!(result.max_lyapunov_exponent > 0.0);
    }

    #[test]
    fn test_thymic_selection() {
        let dim = 500;
        let mhc = MolecularShape::from_seed("MHC", dim, 100);
        let self_ag = MolecularShape::from_seed("self_protein", dim, 200);

        let t_cells: Vec<TCell> = (0..10)
            .map(|i| TCell {
                id: i,
                receptor: MolecularShape::from_seed(&format!("tcr_{i}"), dim, (i as u64 + 1) * 777),
            })
            .collect();

        let result = thymic_selection(&t_cells, &mhc, &[self_ag], 0.9, 0.9);
        // With random high-dim vectors, most should fail positive selection
        // (random TCRs won't bind MHC with > 0.9 affinity).
        assert!(result.positive_selection_count > 0);
    }

    #[test]
    fn test_repertoire_diversity() {
        let dim = 200;
        let repertoire: Vec<MolecularShape> = (0..5)
            .map(|i| MolecularShape::from_seed(&format!("ab_{i}"), dim, (i + 1) * 111))
            .collect();
        let antigens: Vec<MolecularShape> = (0..3)
            .map(|i| MolecularShape::from_seed(&format!("ag_{i}"), dim, (i + 1) * 222))
            .collect();

        let entropy = repertoire_diversity(&repertoire, &antigens);
        assert!(entropy >= 0.0, "Entropy should be non-negative");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__immunological_networks.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__immunological_networks.rs bytes=10774 sha256=b70e63ecd36f5bb6e4586cac120eeb5eca9fc014b757eee3d1ef940ffe949715


#[derive(Debug, Clone)]
pub struct MolecularShape {
    pub name: String,
    pub epitope: Vec<f64>,
}

impl MolecularShape {
    pub fn from_seed(name: &str, dim: usize, seed: u64) -> Self {
        let mut vec = Vec::with_capacity(dim);
        let mut state = seed;
        for _ in 0..dim {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bit = (state >> 33) & 1;
            vec.push(if bit == 0 { -1.0 } else { 1.0 });
        }
        Self {
            name: name.to_string(),
            epitope: vec,
        }
    }

    pub fn binding_affinity(&self, other: &MolecularShape) -> f64 {
        let dot: f64 = self
            .epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| a * b)
            .sum();
        let norm_a: f64 = self.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = other.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm_a < 1e-15 || norm_b < 1e-15 {
            return 0.0;
        }
        dot / (norm_a * norm_b)
    }

    pub fn l1_distance(&self, other: &MolecularShape) -> f64 {
        self.epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

#[derive(Debug, Clone)]
pub struct BindingResult {
    pub antigen: String,
    pub antibody: String,
    pub affinity: f64,
    pub binds: bool,
}

pub fn test_binding(
    antigen: &MolecularShape,
    antibody: &MolecularShape,
    threshold: f64,
) -> BindingResult {
    let affinity = antigen.binding_affinity(antibody);
    BindingResult {
        antigen: antigen.name.clone(),
        antibody: antibody.name.clone(),
        affinity,
        binds: affinity >= threshold,
    }
}

pub fn best_match(antigen: &MolecularShape, repertoire: &[MolecularShape]) -> Option<(usize, f64)> {
    if repertoire.is_empty() {
        return None;
    }
    let mut best_idx = 0;
    let mut best_affinity = f64::NEG_INFINITY;
    for (i, ab) in repertoire.iter().enumerate() {
        let aff = antigen.binding_affinity(ab);
        if aff > best_affinity {
            best_affinity = aff;
            best_idx = i;
        }
    }
    Some((best_idx, best_affinity))
}

#[derive(Debug, Clone)]
pub struct CytokineGraph {
    pub n: usize,
    pub weights: Vec<Vec<f64>>,
    pub concentrations: Vec<f64>,
}

impl CytokineGraph {
    pub fn new(n: usize) -> Self {
        Self {
            n,
            weights: vec![vec![0.0; n]; n],
            concentrations: vec![1.0; n],
        }
    }

    pub fn set_interaction(&mut self, src: usize, dst: usize, weight: f64) {
        if src < self.n && dst < self.n {
            self.weights[dst][src] = weight;
        }
    }

    pub fn step(&mut self) {
        let mut next = vec![0.0_f64; self.n];
        for i in 0..self.n {
            let mut influence = 0.0_f64;
            for j in 0..self.n {
                influence += self.weights[i][j] * self.concentrations[j];
            }
            next[i] = (self.concentrations[i] + influence).max(0.0);
        }
        self.concentrations = next;
    }

    pub fn run(&mut self, steps: usize) -> Vec<Vec<f64>> {
        let mut trajectory = Vec::with_capacity(steps + 1);
        trajectory.push(self.concentrations.clone());
        for _ in 0..steps {
            self.step();
            trajectory.push(self.concentrations.clone());
        }
        trajectory
    }
}

#[derive(Debug, Clone)]
pub struct CytokineStormResult {
    pub max_lyapunov_exponent: f64,
    pub is_storm: bool,
    pub final_load: f64,
    pub l1_growth_rate: f64,
}

pub fn detect_cytokine_storm(trajectory: &[Vec<f64>]) -> CytokineStormResult {
    if trajectory.len() < 2 {
        return CytokineStormResult {
            max_lyapunov_exponent: 0.0,
            is_storm: false,
            final_load: 0.0,
            l1_growth_rate: 0.0,
        };
    }

    let l1_norm = |v: &[f64]| -> f64 { v.iter().map(|x| x.abs()).sum() };

    let initial_norm = l1_norm(&trajectory[0]).max(1e-15);
    let final_norm = l1_norm(trajectory.last().unwrap()).max(1e-15);
    let t = (trajectory.len() - 1) as f64;

    let l1_growth_rate = (final_norm / initial_norm).ln() / t;

    let mut log_growths = Vec::with_capacity(trajectory.len() - 1);
    for i in 1..trajectory.len() {
        let prev = l1_norm(&trajectory[i - 1]).max(1e-15);
        let curr = l1_norm(&trajectory[i]).max(1e-15);
        log_growths.push((curr / prev).ln());
    }
    let max_lyapunov = if log_growths.is_empty() {
        0.0
    } else {
        log_growths.iter().copied().sum::<f64>() / log_growths.len() as f64
    };

    CytokineStormResult {
        max_lyapunov_exponent: max_lyapunov,
        is_storm: max_lyapunov > 0.0,
        final_load: final_norm,
        l1_growth_rate,
    }
}

#[derive(Debug, Clone)]
pub struct TCell {
    pub id: usize,
    pub receptor: MolecularShape,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SelectionOutcome {
    Mature,
    NegativelySelected,
    PositivelySelected,
}

#[derive(Debug, Clone)]
pub struct ThymicSelectionResult {
    pub outcomes: Vec<(usize, SelectionOutcome)>,
    pub survival_rate: f64,
    pub negative_selection_count: usize,
    pub positive_selection_count: usize,
}

pub fn thymic_selection(
    t_cells: &[TCell],
    mhc: &MolecularShape,
    self_antigens: &[MolecularShape],
    mhc_threshold: f64,
    self_threshold: f64,
) -> ThymicSelectionResult {
    let mut outcomes = Vec::with_capacity(t_cells.len());
    let mut neg_count = 0_usize;
    let mut pos_count = 0_usize;

    for tc in t_cells {
        let mhc_affinity = tc.receptor.binding_affinity(mhc);
        if mhc_affinity < mhc_threshold {
            pos_count += 1;
            outcomes.push((tc.id, SelectionOutcome::PositivelySelected));
            continue;
        }

        let mut auto_reactive = false;
        for self_ag in self_antigens {
            if tc.receptor.binding_affinity(self_ag) >= self_threshold {
                auto_reactive = true;
                break;
            }
        }

        if auto_reactive {
            neg_count += 1;
            outcomes.push((tc.id, SelectionOutcome::NegativelySelected));
        } else {
            outcomes.push((tc.id, SelectionOutcome::Mature));
        }
    }

    let total = t_cells.len() as f64;
    let mature = outcomes
        .iter()
        .filter(|(_, o)| *o == SelectionOutcome::Mature)
        .count() as f64;

    ThymicSelectionResult {
        outcomes,
        survival_rate: if total > 0.0 { mature / total } else { 0.0 },
        negative_selection_count: neg_count,
        positive_selection_count: pos_count,
    }
}

pub fn repertoire_diversity(repertoire: &[MolecularShape], antigens: &[MolecularShape]) -> f64 {
    if repertoire.is_empty() || antigens.is_empty() {
        return 0.0;
    }

    let mut binding_scores: Vec<f64> = Vec::with_capacity(antigens.len());
    for ag in antigens {
        let max_aff = repertoire
            .iter()
            .map(|ab| ag.binding_affinity(ab))
            .fold(f64::NEG_INFINITY, f64::max);
        binding_scores.push(max_aff.max(0.0));
    }

    let total: f64 = binding_scores.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    let probs: Vec<f64> = binding_scores.iter().map(|s| s / total).collect();

    probs
        .iter()
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.ln())
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binding_affinity_self() {
        let mol = MolecularShape::from_seed("antigen_A", 500, 42);
        let aff = mol.binding_affinity(&mol);
        assert!((aff - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_binding_quasi_orthogonality() {
        let a = MolecularShape::from_seed("antigen_A", 1000, 1);
        let b = MolecularShape::from_seed("antibody_B", 1000, 2);
        let sim = a.binding_affinity(&b);
        assert!(sim.abs() < 0.15, "Expected quasi-orthogonality, got {sim}");
    }

    #[test]
    fn test_binding_result() {
        let ag = MolecularShape::from_seed("pathogen", 500, 10);
        let ab = MolecularShape::from_seed("antibody", 500, 10);
        let result = test_binding(&ag, &ab, 0.9);
        assert!(result.binds);
        assert!(result.affinity > 0.99);
    }

    #[test]
    fn test_cytokine_storm_stable() {
        let mut graph = CytokineGraph::new(3);
        graph.set_interaction(0, 1, -0.01);
        graph.set_interaction(1, 2, -0.01);
        graph.set_interaction(2, 0, -0.01);
        let trajectory = graph.run(50);
        let result = detect_cytokine_storm(&trajectory);
        assert!(!result.is_storm, "Stable system should not be a storm");
    }

    #[test]
    fn test_cytokine_storm_divergent() {
        let mut graph = CytokineGraph::new(3);
        graph.set_interaction(0, 1, 0.5);
        graph.set_interaction(1, 2, 0.5);
        graph.set_interaction(2, 0, 0.5);
        let trajectory = graph.run(20);
        let result = detect_cytokine_storm(&trajectory);
        assert!(result.is_storm, "Positive feedback should cause storm");
        assert!(result.max_lyapunov_exponent > 0.0);
    }

    #[test]
    fn test_thymic_selection() {
        let dim = 500;
        let mhc = MolecularShape::from_seed("MHC", dim, 100);
        let self_ag = MolecularShape::from_seed("self_protein", dim, 200);

        let t_cells: Vec<TCell> = (0..10)
            .map(|i| TCell {
                id: i,
                receptor: MolecularShape::from_seed(&format!("tcr_{i}"), dim, (i as u64 + 1) * 777),
            })
            .collect();

        let result = thymic_selection(&t_cells, &mhc, &[self_ag], 0.9, 0.9);
        assert!(result.positive_selection_count > 0);
    }

    #[test]
    fn test_repertoire_diversity() {
        let dim = 200;
        let repertoire: Vec<MolecularShape> = (0..5)
            .map(|i| MolecularShape::from_seed(&format!("ab_{i}"), dim, (i + 1) * 111))
            .collect();
        let antigens: Vec<MolecularShape> = (0..3)
            .map(|i| MolecularShape::from_seed(&format!("ag_{i}"), dim, (i + 1) * 222))
            .collect();

        let entropy = repertoire_diversity(&repertoire, &antigens);
        assert!(entropy >= 0.0, "Entropy should be non-negative");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__immunological_networks.rs
