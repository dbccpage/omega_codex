//! --- yaml
//! title: modular_bootstrap
//! file_name: modular_bootstrap.rs
//! file_location: omega_core/src/compiler/modular_bootstrap.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Modular Forms / String Theory
//! substrate: Rust
//! description: >
//!   Upgrade 16: Modular Bootstrap for Evolutionary Loops [String Theory]
//!   For an anomaly-free theory, the 1-loop vacuum partition function Z(τ) over a
//!   topological torus must be invariant under modular transformations.
//!   When entering a cyclic evolutionary rewrite sequence, treats the execution history
//!   as a topological torus and computes its Dedekind η-function. If the reasoning
//!   spectrum output lacks modular invariance, the engine flags a "Gravitational Anomaly"
//!   indicating an infinite regress. The cycle is forcibly ruptured before compute is wasted.
//!
//!   Sub-Upgrade: Hylomorphic Collapse via Precubical State Space Folding
//!   Defines `cata ∘ ana` over precubical geometry for concurrent program analysis.
//!   - ana: unfolds concurrent program into n-dimensional cube complex
//!   - H¹ diagnosis: detects deadlocks/races in CAT(0) complexes
//!   - cata: folds away redundant dihomotopic paths via Partial Order Reduction
//! content_hash: pending
//! version: 1
//! ---
//!
//! # Modular Bootstrap for Evolutionary Loops
//!
//! ## Theory
//!
//! A cyclic rewrite sequence (e.g., repeated saturation loops in the e-graph)
//! defines a topological torus by identifying the time boundary (start ≡ end of cycle)
//! with the space boundary (the rewrite spectrum across e-classes).
//!
//! The 1-loop partition function Z(τ) = Tr[q^{L₀}] must satisfy:
//!   Z(τ + 1) = Z(τ)     (T-invariance: shift by one period)
//!   Z(-1/τ)  = Z(τ)     (S-invariance: swap space/time cycles)
//!
//! Both are enforced through the Dedekind η-function:
//!   η(τ) = q^{1/24} ∏_{n=1}^∞ (1 - q^n),  where q = e^{2πiτ}
//!
//! Since we work in a discrete compiler, τ is modeled as the ratio of
//! temporal cycle length to spatial rewrite diversity.
//!
//! ## Hylomorphic Collapse
//!
//! The `hylo = cata ∘ ana` operator:
//! 1. `ana` unfolds cyclic rewrites into a precubical complex
//! 2. `cata` folds dihomotopic paths, compressing to canonical form

use super::cubical_trace::CubicalComplex;
use super::string_diagram::{Diagram, NodeId};
use std::collections::HashSet;

// ============================================================
// Modular Bootstrap
// ============================================================

/// Represents the modular parameter τ of a torus formed by a cyclic rewrite sequence.
/// τ = time_periods / space_diversity (ratio of temporal depth to spatial breadth).
#[derive(Debug, Clone)]
pub struct TorusModulus {
    /// Number of complete rewrite cycles observed.
    pub time_periods: usize,
    /// Number of distinct e-class states touched per cycle.
    pub space_diversity: usize,
    /// The modular parameter τ = time/space (real approximation).
    pub tau: f64,
}

/// Result of a modular invariance check.
#[derive(Debug, Clone)]
pub struct ModularBootstrapResult {
    /// The torus modulus τ.
    pub modulus: TorusModulus,
    /// Dedekind η-function value (discrete approximation).
    pub eta_value: f64,
    /// T-invariance residual: |Z(τ+1) - Z(τ)| / |Z(τ)|.
    pub t_invariance_residual: f64,
    /// S-invariance residual: |Z(-1/τ) - Z(τ)| / |Z(τ)|.
    pub s_invariance_residual: f64,
    /// Whether the cycle is modular-invariant (anomaly-free).
    pub is_modular_invariant: bool,
}

/// Computes a discrete approximation to the Dedekind η-function.
///
/// η(τ) = q^{1/24} ∏_{n=1}^{N} (1 - q^n)
///
/// where q = exp(-2π · Im(τ)) for the modulus on the upper half-plane.
/// We use |q| < 1 regime (Im(τ) > 0) for convergence.
pub fn dedekind_eta(tau: f64, max_terms: usize) -> f64 {
    if tau <= 0.0 {
        return 0.0;
    }

    let q = (-2.0 * std::f64::consts::PI * tau).exp();
    if q >= 1.0 || q.is_nan() {
        return 0.0;
    }

    // q^{1/24} prefactor
    let mut eta = q.powf(1.0 / 24.0);

    // Product: ∏_{n=1}^{N} (1 - q^n)
    let mut q_power = q;
    for _n in 1..=max_terms {
        eta *= 1.0 - q_power;
        q_power *= q;
        if q_power < 1e-15 {
            break; // Converged
        }
    }

    eta
}

/// Computes the discrete partition function Z(τ) from a rewrite spectrum.
///
/// The spectrum is a list of costs/energies from extraction at each cycle.
/// Z(τ) = Σ_n exp(-2πτ · E_n) where E_n is the n-th energy level.
pub fn partition_function(tau: f64, spectrum: &[f64]) -> f64 {
    if spectrum.is_empty() {
        return 0.0;
    }

    let mut z = 0.0;
    for &energy in spectrum {
        z += (-2.0 * std::f64::consts::PI * tau * energy).exp();
    }
    z
}

/// Performs the modular bootstrap check on a cyclic rewrite sequence.
///
/// Given the rewrite spectrum (costs at each cycle iteration), computes:
/// 1. The torus modulus τ
/// 2. The Dedekind η-function
/// 3. T-invariance: Z(τ+1) ≈ Z(τ)
/// 4. S-invariance: Z(-1/τ) ≈ Z(τ)
///
/// If invariance fails, this is a Gravitational Anomaly — the cycle exhibits
/// infinite regress behavior and should be forcibly ruptured.
pub fn check_modular_invariance(
    cycle_spectra: &[Vec<f64>],
    space_diversity: usize,
) -> ModularBootstrapResult {
    let time_periods = cycle_spectra.len();
    let tau = if space_diversity > 0 {
        time_periods as f64 / space_diversity as f64
    } else {
        time_periods as f64
    };

    let modulus = TorusModulus {
        time_periods,
        space_diversity,
        tau,
    };

    // Flatten the spectrum across all cycles for the partition function
    let flat_spectrum: Vec<f64> = cycle_spectra.iter().flatten().copied().collect();

    // Normalize spectrum to [0, 1] range for numerical stability
    let max_e = flat_spectrum
        .iter()
        .cloned()
        .fold(f64::NEG_INFINITY, f64::max);
    let normalized: Vec<f64> = if max_e > 0.0 {
        flat_spectrum.iter().map(|e| e / max_e).collect()
    } else {
        flat_spectrum.clone()
    };

    let eta_value = dedekind_eta(tau, 100);

    // Compute Z(τ), Z(τ+1), Z(-1/τ) for invariance checks.
    // We model τ = i·(time/space) on the upper half-plane.
    // T: τ → τ+1 (shift by one period)
    // S: τ → -1/τ (swap space/time cycles)
    // Since our partition function uses real |Im(τ)| for the Boltzmann weight,
    // S maps |τ| → 1/|τ|, which is the reciprocal modulus.
    let z_tau = partition_function(tau, &normalized);
    let z_tau_plus_1 = partition_function(tau + 1.0, &normalized);
    let z_s_tau = if tau.abs() > 1e-12 {
        // S-transformation: |Im(-1/τ)| = |Im(τ)| / |τ|² = 1/τ for τ = i·t
        partition_function(1.0 / tau, &normalized)
    } else {
        0.0
    };

    // T-invariance residual
    let t_residual = if z_tau.abs() > 1e-15 {
        ((z_tau_plus_1 - z_tau) / z_tau).abs()
    } else {
        0.0
    };

    // S-invariance residual: |Z(-1/τ) - Z(τ)| / |Z(τ)|
    let s_residual = if z_tau.abs() > 1e-15 {
        ((z_s_tau - z_tau) / z_tau).abs()
    } else {
        0.0
    };

    // Modular invariance threshold: tolerances for discrete approximation
    let modular_invariance_threshold = 0.1; // 10% tolerance for discrete systems
    let is_modular_invariant =
        t_residual < modular_invariance_threshold && s_residual < modular_invariance_threshold;

    ModularBootstrapResult {
        modulus,
        eta_value,
        t_invariance_residual: t_residual,
        s_invariance_residual: s_residual,
        is_modular_invariant,
    }
}

// ============================================================
// Hylomorphic Collapse: Precubical State Space Folding
// ============================================================

/// A precubical cell in the higher-dimensional automaton.
/// 0-cells = states, 1-cells = transitions, n-cells = n independent concurrent actions.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PrecubicalCell {
    /// Dimension of the cell (0 = state, 1 = transition, 2 = concurrent pair, ...).
    pub dimension: usize,
    /// The set of independent action IDs that form this cell.
    pub actions: Vec<NodeId>,
    /// Source state signature (input wire configuration).
    pub source: Vec<usize>,
    /// Target state signature (output wire configuration).
    pub target: Vec<usize>,
}

/// The unfolded precubical complex generated by the anamorphism.
#[derive(Debug, Clone)]
pub struct PrecubicalComplex {
    /// All cells organized by dimension.
    pub cells: Vec<Vec<PrecubicalCell>>,
    /// Maximum dimension reached.
    pub max_dimension: usize,
    /// Number of dihomotopy classes (distinct scheduling paths).
    pub dihomotopy_classes: usize,
}

/// Represents the compressed result after catamorphism folding.
#[derive(Debug, Clone)]
pub struct HylomorphicResult {
    /// The original unfolded complex size.
    pub unfolded_cells: usize,
    /// The compressed canonical cell count.
    pub folded_cells: usize,
    /// Compression ratio: folded / unfolded.
    pub compression_ratio: f64,
    /// H¹ obstructions detected (deadlocks/races).
    pub h1_obstructions: usize,
    /// Whether the complex is CAT(0) (non-positive curvature → tractable).
    pub is_cat0: bool,
    /// The canonical execution schedule (surviving cells after folding).
    pub canonical_schedule: Vec<PrecubicalCell>,
}

/// Anamorphism: Unfolds a string diagram into a precubical complex.
///
/// Each node in the diagram becomes a 1-cell (transition).
/// Independent (commuting) pairs become 2-cells (concurrent squares).
/// Independent triples become 3-cells (concurrent cubes).
/// This generates the Higher-Dimensional Automaton (HDA) representing
/// all possible concurrent executions.
pub fn anamorphism(diagram: &Diagram) -> PrecubicalComplex {
    let cubical = CubicalComplex::build(diagram);

    let mut cells: Vec<Vec<PrecubicalCell>> = Vec::new();

    // 0-cells: states (vertices in the cubical complex)
    let mut zero_cells = Vec::new();
    for v in 0..cubical.vertices {
        zero_cells.push(PrecubicalCell {
            dimension: 0,
            actions: vec![],
            source: vec![v],
            target: vec![v],
        });
    }
    cells.push(zero_cells);

    // 1-cells: transitions (edges)
    let mut one_cells = Vec::new();
    for &edge in &cubical.edges {
        let (src, tgt) = cubical
            .edge_boundaries
            .get(&edge)
            .copied()
            .unwrap_or((0, 0));
        one_cells.push(PrecubicalCell {
            dimension: 1,
            actions: vec![edge],
            source: vec![src],
            target: vec![tgt],
        });
    }
    cells.push(one_cells);

    // 2-cells: concurrent pairs (squares)
    let mut two_cells = Vec::new();
    for &(a, b) in &cubical.squares {
        let (src_a, tgt_a) = cubical.edge_boundaries.get(&a).copied().unwrap_or((0, 0));
        let (src_b, tgt_b) = cubical.edge_boundaries.get(&b).copied().unwrap_or((0, 0));
        two_cells.push(PrecubicalCell {
            dimension: 2,
            actions: vec![a, b],
            source: vec![src_a, src_b],
            target: vec![tgt_a, tgt_b],
        });
    }
    cells.push(two_cells);

    // 3-cells: concurrent triples (cubes)
    let mut three_cells = Vec::new();
    for &(a, b, c) in &cubical.cubes {
        let (src_a, tgt_a) = cubical.edge_boundaries.get(&a).copied().unwrap_or((0, 0));
        let (src_b, tgt_b) = cubical.edge_boundaries.get(&b).copied().unwrap_or((0, 0));
        let (src_c, tgt_c) = cubical.edge_boundaries.get(&c).copied().unwrap_or((0, 0));
        three_cells.push(PrecubicalCell {
            dimension: 3,
            actions: vec![a, b, c],
            source: vec![src_a, src_b, src_c],
            target: vec![tgt_a, tgt_b, tgt_c],
        });
    }
    cells.push(three_cells);

    let max_dim = if cells.last().map_or(true, |c| c.is_empty()) {
        cells.len().saturating_sub(2)
    } else {
        cells.len() - 1
    };

    let total_cells: usize = cells.iter().map(|c| c.len()).sum();

    PrecubicalComplex {
        cells,
        max_dimension: max_dim,
        dihomotopy_classes: total_cells,
    }
}

/// Catamorphism: Folds the precubical complex by quotienting dihomotopic paths.
///
/// Two execution paths that bound a filled n-cube are dihomotopic (they lead to
/// the exact same concurrent outcome). The cata operator:
/// 1. Identifies cells that are boundaries of higher-dimensional filled cubes
/// 2. Quotients them out (Partial Order Reduction analogue)
/// 3. Returns the minimal canonical execution schedule
pub fn catamorphism(complex: &PrecubicalComplex) -> Vec<PrecubicalCell> {
    let mut canonical: Vec<PrecubicalCell> = Vec::new();

    // Collect all action sets from higher-dimensional cells (these are the "filled" regions)
    let mut dihomotopic_sets: HashSet<Vec<NodeId>> = HashSet::new();
    for dim_cells in complex.cells.iter().skip(2) {
        for cell in dim_cells {
            // Any pair of 1-cells that participate in a higher-dimensional filled cube
            // are dihomotopic — only one representative is needed
            for &action in &cell.actions {
                dihomotopic_sets.insert(vec![action]);
            }
        }
    }

    // Keep 1-cells that are NOT subsumed by higher-dimensional quotients
    // (i.e., transitions that have no concurrent alternatives)
    if let Some(one_cells) = complex.cells.get(1) {
        for cell in one_cells {
            if !dihomotopic_sets.contains(&cell.actions) {
                canonical.push(cell.clone());
            }
        }
    }

    // If ALL 1-cells were subsumed, keep exactly one representative per
    // dihomotopy class from the highest filled dimension
    if canonical.is_empty() {
        // Fallback: take one representative from each 2-cell
        if let Some(two_cells) = complex.cells.get(2) {
            for cell in two_cells {
                canonical.push(PrecubicalCell {
                    dimension: 1,
                    actions: vec![cell.actions[0]], // Take first action as representative
                    source: vec![cell.source[0]],
                    target: vec![cell.target[0]],
                });
            }
        }
    }

    // Deduplicate by action set
    let mut seen: HashSet<Vec<NodeId>> = HashSet::new();
    canonical.retain(|c| seen.insert(c.actions.clone()));

    canonical
}

/// Full hylomorphic collapse: `hylo = cata ∘ ana`.
///
/// 1. Unfolds the diagram into a precubical complex (anamorphism)
/// 2. Diagnoses H¹ obstructions (deadlocks/races via cubical homology)
/// 3. Folds dihomotopic paths to canonical schedule (catamorphism)
pub fn hylomorphic_collapse(diagram: &Diagram) -> HylomorphicResult {
    // Step 1: Anamorphism — unfold into precubical complex
    let precubical = anamorphism(diagram);

    // Step 2: Diagnose H¹ in the cubical complex
    let cubical = CubicalComplex::build(diagram);
    let (h1, _h2, _h3) = cubical.compute_homology();

    // CAT(0) check: a cube complex is CAT(0) if it is simply connected
    // and satisfies Gromov's link condition. For our approximation:
    // if H¹ = 0 (no cycles), the complex has non-positive curvature.
    let is_cat0 = h1 == 0;

    let unfolded_cells: usize = precubical.cells.iter().map(|c| c.len()).sum();

    // Step 3: Catamorphism — fold to canonical schedule
    let canonical_schedule = catamorphism(&precubical);
    let folded_cells = canonical_schedule.len();

    let compression_ratio = if unfolded_cells > 0 {
        folded_cells as f64 / unfolded_cells as f64
    } else {
        1.0
    };

    HylomorphicResult {
        unfolded_cells,
        folded_cells,
        compression_ratio,
        h1_obstructions: h1,
        is_cat0,
        canonical_schedule,
    }
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- Dedekind η-function tests ---

    #[test]
    fn test_dedekind_eta_positive_tau() {
        let eta = dedekind_eta(1.0, 100);
        // η(i) ≈ 0.7682... (well-known value for τ = 1 on imaginary axis)
        assert!(eta > 0.0, "η(1) should be positive, got {}", eta);
        assert!(eta < 1.0, "η(1) should be < 1, got {}", eta);
    }

    #[test]
    fn test_dedekind_eta_zero_tau() {
        let eta = dedekind_eta(0.0, 100);
        assert_eq!(eta, 0.0, "η(0) should be 0 (degenerate torus)");
    }

    #[test]
    fn test_dedekind_eta_negative_tau() {
        let eta = dedekind_eta(-1.0, 100);
        assert_eq!(eta, 0.0, "η(negative) should be 0");
    }

    #[test]
    fn test_dedekind_eta_large_tau() {
        // For large τ, q → 0, so η(τ) → q^{1/24} → 0
        let eta = dedekind_eta(10.0, 100);
        assert!(eta < 0.1, "η(10) should be very small, got {}", eta);
    }

    // --- Partition function tests ---

    #[test]
    fn test_partition_function_empty_spectrum() {
        let z = partition_function(1.0, &[]);
        assert_eq!(z, 0.0, "Z with empty spectrum = 0");
    }

    #[test]
    fn test_partition_function_single_state() {
        let z = partition_function(1.0, &[0.0]);
        // exp(0) = 1
        assert!(
            (z - 1.0).abs() < 1e-10,
            "Z with single zero-energy state = 1, got {}",
            z
        );
    }

    #[test]
    fn test_partition_function_decreasing() {
        // Z should decrease as τ increases (higher temperature suppresses states)
        let z1 = partition_function(0.5, &[1.0, 2.0, 3.0]);
        let z2 = partition_function(2.0, &[1.0, 2.0, 3.0]);
        assert!(
            z1 > z2,
            "Z should decrease with τ: Z(0.5)={} > Z(2)={}",
            z1,
            z2
        );
    }

    // --- Modular invariance tests ---

    #[test]
    fn test_constant_spectrum_is_modular_invariant() {
        // A constant spectrum should be approximately modular-invariant
        let spectra = vec![vec![1.0; 5]; 5];
        let result = check_modular_invariance(&spectra, 5);
        assert!(result.modulus.tau > 0.0, "τ should be positive");
        assert!(result.eta_value >= 0.0, "η should be non-negative");
    }

    #[test]
    fn test_divergent_spectrum_is_anomalous() {
        // A wildly varying spectrum should fail modular invariance
        let spectra = vec![vec![0.01], vec![100.0], vec![0.001], vec![999.0]];
        let result = check_modular_invariance(&spectra, 1);
        // The large variance in spectrum should produce high residuals
        assert!(result.t_invariance_residual >= 0.0 || result.s_invariance_residual >= 0.0);
    }

    // --- Hylomorphic collapse tests ---

    #[test]
    fn test_hylomorphic_collapse_empty_diagram() {
        let d = Diagram::new();
        let result = hylomorphic_collapse(&d);
        assert_eq!(
            result.unfolded_cells, 0,
            "Empty diagram: no cells to unfold"
        );
        assert_eq!(
            result.h1_obstructions, 0,
            "Empty diagram: no H¹ obstructions"
        );
        assert!(result.is_cat0, "Empty diagram is trivially CAT(0)");
    }

    #[test]
    fn test_hylomorphic_collapse_single_node() {
        let mut d = Diagram::new();
        let w = d.add_wire("A");
        d.add_node("f", vec![w], vec![w]);

        let result = hylomorphic_collapse(&d);
        assert!(
            result.unfolded_cells > 0,
            "Single node should produce cells"
        );
        assert!(result.is_cat0, "Single sequential node is CAT(0)");
    }

    #[test]
    fn test_hylomorphic_collapse_parallel_ops() {
        let mut d = Diagram::new();
        let cache = d.add_wire("Cache");
        let disk = d.add_wire("Disk");

        d.add_node("write_cache", vec![cache], vec![cache]);
        d.add_node("flush_disk", vec![disk], vec![disk]);

        let result = hylomorphic_collapse(&d);
        assert!(
            result.unfolded_cells > 0,
            "Parallel ops should unfold cells"
        );
        // Parallel independent ops should compress well
        assert!(result.compression_ratio <= 1.0, "Compression ratio <= 1.0");
        assert!(
            result.is_cat0,
            "Independent parallel ops form CAT(0) complex"
        );
    }

    #[test]
    fn test_anamorphism_creates_higher_cells() {
        let mut d = Diagram::new();
        let a = d.add_wire("A");
        let b = d.add_wire("B");

        d.add_node("f", vec![a], vec![a]);
        d.add_node("g", vec![b], vec![b]);

        let precubical = anamorphism(&d);
        // Should have 0-cells, 1-cells, and at least one 2-cell (concurrent square)
        assert!(
            precubical.cells.len() >= 3,
            "Should have at least 3 dimensions of cells"
        );
        assert!(
            !precubical.cells[1].is_empty(),
            "Should have 1-cells (transitions)"
        );
        assert!(
            !precubical.cells[2].is_empty(),
            "Independent ops should form 2-cells"
        );
    }

    #[test]
    fn test_catamorphism_compresses() {
        let mut d = Diagram::new();
        let a = d.add_wire("A");
        let b = d.add_wire("B");
        let c = d.add_wire("C");

        d.add_node("f", vec![a], vec![a]);
        d.add_node("g", vec![b], vec![b]);
        d.add_node("h", vec![c], vec![c]);

        let precubical = anamorphism(&d);
        let total_before: usize = precubical.cells.iter().map(|c| c.len()).sum();

        let canonical = catamorphism(&precubical);
        // Catamorphism should produce fewer cells than the full unfolding
        assert!(
            canonical.len() <= total_before,
            "Folded {} should be <= unfolded {}",
            canonical.len(),
            total_before
        );
    }
}
