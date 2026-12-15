// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__symmetry_breaking_engine.rs bytes=22866 sha256=382cf8b1c5853d6c9babe6cf3439c2c7251ceff8572ba1d1e6edb41506e34033
//! --- yaml
//! title: sbe
//! file_name: symmetry_breaking_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l097/symmetry_breaking_engine.rs
//! lambda: L097
//! tower_address: ascent/lambdas/l097/symmetry_breaking_engine.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 40344ef12c1bc8f46379c71dd30d3142189e7c100811e696e968b29b0a91233a
//! version: 4
//! ---

//! # Symmetry Breaking Engine (SBE) — Diagnostic Pipeline
//!
//! Thin orchestrator composing the categorical layers in `sbe/`:
//!
//! ```text
//! Data →{F} DensityMatrix(ρ) →{η} Observables →{Φ} SymmetryClass
//! ```
//!
//! All mathematics lives in `sbe/`. This file is PyO3 glue + config.

use pyo3::prelude::*;

// Re-export everything from the sbe module tree for backward compatibility.
// External consumers (`causal_set.rs`, `prompt_geometry.rs`, `lib.rs`, etc.)
// access types via `omega_engine_sbe::{C64, DensityMatrix, CechCohomology, ...}`.
pub use super::sbe::*;

// ============================================================================
// PyO3 Config + Result types
// ============================================================================

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEConfig {
    #[pyo3(get)]
    pub model_name: String,
    #[pyo3(get)]
    pub distance_threshold: f64,
    #[pyo3(get)]
    pub coherence_threshold: f64,
    #[pyo3(get)]
    pub entropy_threshold: f64,
    /// Hilbert space dimension for the SBE density matrix.
    /// Default: 28 (a-z + space + other). Read from config.yaml `sbe.hilbert_dim`.
    #[pyo3(get)]
    pub hilbert_dim: usize,
}

impl Default for SBEConfig {
    fn default() -> Self {
        SBEConfig {
            model_name: "density_matrix".to_string(),
            distance_threshold: 2.0,
            coherence_threshold: 0.1,
            entropy_threshold: 5.0, // bits — matches sbe_process gate
            hilbert_dim: DEFAULT_HILBERT_DIM,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEProcessResult {
    #[pyo3(get)]
    pub agent_id: String,
    #[pyo3(get)]
    pub coherence: f64,
    #[pyo3(get)]
    pub entropy: f64,
    #[pyo3(get)]
    pub symmetry_group: String,
    #[pyo3(get)]
    pub coherence_ok: bool,
    #[pyo3(get)]
    pub entropy_ok: bool,
    #[pyo3(get)]
    pub gravitational_anomaly: bool,
    #[pyo3(get)]
    pub hilbert_dim: usize,
    #[pyo3(get)]
    pub purity: f64,
    #[pyo3(get)]
    pub von_neumann_entropy_nats: f64,
    /// True when input text is too short (< 50 chars) for reliable metrics.
    /// Bigram statistics from short texts are dominated by regularization noise.
    #[pyo3(get)]
    pub low_confidence: bool,
}

// ============================================================================
// Pipeline functions (PyO3 interface)
// ============================================================================

/// Process text through the density matrix pipeline.
///
/// Thresholds for `coherence_ok` and `entropy_ok` are drawn from `SBEConfig`.
/// Pass `config=None` to use `SBEConfig::default()`.
#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", expected_dim=None, config=None))]
pub fn sbe_process(
    text: &str,
    agent_id: &str,
    expected_dim: Option<usize>,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);

    let gravitational_anomaly = expected_dim.is_some_and(|dim| dim != rho.dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}

/// Process pre-computed embeddings through the density matrix pipeline.
#[pyfunction]
#[pyo3(signature = (embeddings, agent_id="unknown", config=None))]
pub fn sbe_process_embeddings(
    embeddings: Vec<Vec<f64>>,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();

    if embeddings.is_empty() {
        return SBEProcessResult {
            agent_id: agent_id.to_string(),
            coherence: 0.0,
            entropy: 0.0,
            symmetry_group: "maximally_mixed".to_string(),
            coherence_ok: false,
            entropy_ok: true,
            gravitational_anomaly: false,
            hilbert_dim: 1,
            purity: 1.0,
            von_neumann_entropy_nats: 0.0,
            low_confidence: true,
        };
    }

    let dim = embeddings[0].len();
    let n_vectors = embeddings.len();
    let flat: Vec<f64> = embeddings.into_iter().flatten().collect();

    let rho = embeddings_to_density_matrix(&flat, n_vectors, dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: n_vectors < 2,
    }
}

/// Process text through the complex-phase density matrix pipeline.
#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", config=None))]
pub fn sbe_process_complex(
    text: &str,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}

/// Process a reasoning proof graph through the density matrix pipeline.
///
/// Returns (von_neumann_entropy, purity, l1_coherence, exact_sequence).
#[pyfunction]
#[pyo3(signature = (edges, num_nodes))]
pub fn sbe_process_proof_graph(
    edges: Vec<(usize, usize)>,
    num_nodes: usize,
) -> (f64, f64, f64, bool) {
    let cech = CechCohomology::compute(num_nodes, &edges);
    let mut rho = graph_to_density_matrix(num_nodes, &edges);

    // Geometric penalty: If H¹ > 0 (cycles/hallucinations), density matrix inherits entropy
    if cech.betti_1 > 0 {
        rho = DensityMatrix::maximally_mixed(rho.dim);
    }

    let vn_entropy = rho.von_neumann_entropy();
    let purity = rho.purity();
    let coherence = rho.l1_coherence();

    (vn_entropy, purity, coherence, cech.exact)
}

/// Expose the full density matrix for a text prompt (diagnostic tracing).
///
/// Returns a JSON string with the full density matrix data, eigenvalues,
/// diagonal entries, top off-diagonal coherences, and all scalar metrics.
#[pyfunction]
#[pyo3(signature = (text, hilbert_dim=None))]
pub fn sbe_density_matrix(text: &str, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho = text_to_density_matrix_complex(text, dim);
    let dim = rho.dim;
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let eigenvalues = rho.eigenvalues();

    let labels = make_bin_labels(dim);

    let diagonal: Vec<f64> = (0..dim).map(|i| rho.data[i * dim + i].re).collect();

    let mut off_diags: Vec<(usize, usize, f64, f64, f64)> = Vec::new();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let c = rho.data[i * dim + j];
                                let mag = c.norm();
                                if mag > 1e-10 {
                                    off_diags.push((i, j, c.re, c.im, mag));
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    off_diags.sort_by(|a, b| b.4.partial_cmp(&a.4).unwrap());
    off_diags.truncate(20);

    let diag_json: Vec<String> = diagonal
        .iter()
        .enumerate()
        .map(|(i, v)| format!("{{\"bin\":\"{}\",\"prob\":{:.6}}}", labels[i], v))
        .collect();

    let offdiag_json: Vec<String> = off_diags
        .iter()
        .map(|(i, j, re, im, mag)| {
            format!(
                "{{\"from\":\"{}\",\"to\":\"{}\",\"re\":{:.6},\"im\":{:.6},\"magnitude\":{:.6}}}",
                labels[*i], labels[*j], re, im, mag
            )
        })
        .collect();

    let eig_json: Vec<String> = eigenvalues
        .iter()
        .enumerate()
        .filter(|(_, v)| **v > 1e-10)
        .map(|(i, v)| format!("{{\"index\":{},\"value\":{:.8}}}", i, v))
        .collect();

    format!(
        r#"{{"dim":{},"purity":{:.8},"von_neumann_entropy_nats":{:.8},"entropy_bits":{:.8},"l1_coherence":{:.8},"trace":{:.8},"diagonal":[{}],"top_off_diagonal":[{}],"nonzero_eigenvalues":[{}],"total_eigenvalues":{}}}"#,
        dim,
        purity,
        vn_entropy,
        vn_entropy / std::f64::consts::LN_2,
        coherence,
        rho.trace(),
        diag_json.join(","),
        offdiag_json.join(","),
        eig_json.join(","),
        eigenvalues.len(),
    )
}

#[pyfunction]
pub fn sbe_config_default() -> SBEConfig {
    SBEConfig::default()
}

// ============================================================================
// Quantum Metrics (PyO3 interface)
// ============================================================================

/// Compute trace distance between two text prompts.
///
/// Returns D_tr ∈ [0, 1]: 0 = identical reasoning states, 1 = maximally distant.
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_trace_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    trace_distance(&rho_a, &rho_b)
}

/// Compute Bures distance between two text prompts.
///
/// Returns D_B ∈ [0, √2]: geodesic distance on the quantum information manifold.
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_bures_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    bures_distance(&rho_a, &rho_b)
}

/// Compute quantum fidelity between two text prompts.
///
/// Returns F ∈ [0, 1]: 1 = identical states.
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_fidelity(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    quantum_fidelity(&rho_a, &rho_b)
}

/// Compute quantum relative entropy S(ρ_a ‖ ρ_b).
///
/// Returns S ∈ [0, ∞): measures how surprising text_a would be if
/// text_b were the expected state. Infinity if supports don't overlap.
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_relative_entropy(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    relative_entropy(&rho_a, &rho_b)
}

/// Analyze a trajectory of text prompts through reasoning space.
///
/// Returns a JSON string with stepwise distances, total drift,
/// path curvature, and collapse detection.
#[pyfunction]
#[pyo3(signature = (texts, hilbert_dim=None))]
pub fn sbe_trajectory_analysis(texts: Vec<String>, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let states: Vec<DensityMatrix> = texts
        .iter()
        .map(|t| text_to_density_matrix_complex(t, dim))
        .collect();

    let traj = ReasoningTrajectory::new(states);
    let analysis = traj.analyze();

    let steps_json: Vec<String> = analysis.step_trace_distances
        .iter()
        .zip(analysis.step_bures_distances.iter())
        .zip(analysis.step_fidelities.iter())
        .enumerate()
        .map(|(i, ((td, bd), f))| {
            format!(
                "{{\"step\":{},\"trace_distance\":{:.8},\"bures_distance\":{:.8},\"fidelity\":{:.8}}}",
                i, td, bd, f
            )
        })
        .collect();

    format!(
        r#"{{"n_states":{},"total_trace_drift":{:.8},"total_bures_drift":{:.8},"path_length_trace":{:.8},"path_length_bures":{:.8},"curvature_ratio":{:.8},"has_collapse":{},"max_step_index":{},"max_step_distance":{:.8},"steps":[{}]}}"#,
        analysis.n_states,
        analysis.total_trace_drift,
        analysis.total_bures_drift,
        analysis.path_length_trace,
        analysis.path_length_bures,
        analysis.curvature_ratio,
        analysis.has_collapse,
        analysis.max_step_index,
        analysis.max_step_distance,
        steps_json.join(","),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::{FRAC_1_SQRT_2, LN_2};

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() < tol
    }

    // --- Pure states ---

    #[test]
    fn test_pure_state_purity_is_one() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_pure_state_entropy_is_zero() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
    }

    #[test]
    fn test_pure_superposition() {
        let rho = DensityMatrix::pure(&[C64::real(FRAC_1_SQRT_2), C64::real(FRAC_1_SQRT_2)]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_pure_state_eigenvalues() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let eigs = rho.eigenvalues();
        assert_eq!(eigs.len(), 2);
        assert!(approx_eq(eigs[0], 1.0, TOL));
        assert!(approx_eq(eigs[1], 0.0, TOL));
    }

    // --- Mixed states ---

    #[test]
    fn test_maximally_mixed_purity() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.purity(), 0.25, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_maximally_mixed_entropy() {
        let d = 4;
        let rho = DensityMatrix::maximally_mixed(d);
        let expected = (d as f64).ln();
        assert!(approx_eq(rho.von_neumann_entropy(), expected, TOL));
    }

    #[test]
    fn test_maximally_mixed_zero_coherence() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.l1_coherence(), 0.0, TOL));
    }

    // --- Bloch sphere ---

    #[test]
    fn test_bloch_north_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 0.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    #[test]
    fn test_bloch_south_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, -1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 0.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 1.0, TOL));
    }

    #[test]
    fn test_bloch_origin_is_maximally_mixed() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 0.5, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), LN_2, TOL));
    }

    #[test]
    fn test_bloch_equator_pure() {
        let rho = DensityMatrix::from_bloch([1.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_bloch_roundtrip() {
        let r_in = [0.3, -0.5, 0.7];
        let rho = DensityMatrix::from_bloch(r_in);
        let r_out = rho.bloch_vector().unwrap();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            approx_eq(r_in[i], r_out[i], TOL),
                            "Bloch component {} mismatch: {} vs {}",
                            i,
                            r_in[i],
                            r_out[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- Thermal states ---

    #[test]
    fn test_thermal_infinite_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 0.0);
        assert!(approx_eq(rho.purity(), 1.0 / 3.0, TOL));
    }

    #[test]
    fn test_thermal_zero_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1000.0);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    // --- Validity ---

    #[test]
    fn test_all_constructors_produce_valid_states() {
        assert!(DensityMatrix::pure(&[C64::ONE, C64::new(0.0, 1.0)]).is_valid());
        assert!(DensityMatrix::maximally_mixed(4).is_valid());
        assert!(DensityMatrix::from_probabilities(&[0.5, 0.3, 0.2]).is_valid());
        assert!(DensityMatrix::from_bloch([0.3, 0.4, 0.5]).is_valid());
        assert!(DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1.0).is_valid());
    }

    // --- Text-to-state mapping ---

    #[test]
    fn test_text_density_matrix_valid() {
        let rho = text_to_density_matrix(
            "the quick brown fox jumps over the lazy dog",
            DEFAULT_HILBERT_DIM,
        );
        assert!(rho.is_valid());
        assert_eq!(rho.dim, 28);
    }

    #[test]
    fn test_sbe_process_returns_real_values() {
        let result = sbe_process("Hello world", "test", None, None);
        assert!(result.purity > 0.0);
        assert!(result.purity <= 1.0);
        assert!(result.von_neumann_entropy_nats >= 0.0);
        assert_eq!(result.hilbert_dim, 28);
    }

    #[test]
    fn test_graph_density_matrix_physical_validity() {
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let rho = graph_to_density_matrix(4, &edges);
        assert!(rho.is_valid());
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }
}

// ============================================================================
// Property-based tests (proptest)
// ============================================================================

#[cfg(test)]
mod prop_tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        /// sbe_process never panics for any valid UTF-8 string.
        #[test]
        fn sbe_never_panics(text in ".*") {
            let result = sbe_process(&text, "prop", None, None);
            let _ = result.purity;
        }

        /// Purity is always in [1/28, 1] for any text with >= 2 chars.
        #[test]
        fn purity_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let p = rho.purity();
            let min_purity = 1.0 / 28.0 - 1e-6;
            prop_assert!(p >= min_purity, "Purity {:.8} below min {:.8}", p, min_purity);
            prop_assert!(p <= 1.0 + 1e-10, "Purity {:.8} above 1.0", p);
        }

        /// Von Neumann entropy is non-negative and bounded by ln(28).
        #[test]
        fn entropy_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let s = rho.von_neumann_entropy();
            let max_entropy = (28.0f64).ln() + 1e-6;
            prop_assert!(s >= -1e-10, "Entropy {:.8} is negative", s);
            prop_assert!(s <= max_entropy, "Entropy {:.8} above max {:.8}", s, max_entropy);
        }

        /// Density matrix from text is always valid (Hermitian, Tr=1, PSD).
        #[test]
        fn text_density_matrix_always_valid(text in ".{2,200}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            prop_assert!(rho.is_valid(), "text_to_density_matrix produced invalid state");
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__symmetry_breaking_engine.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__python__symmetry_breaking_engine.rs bytes=19503 sha256=df847b2a0de6a029eb8cb8d51cba2ffb79beb5fb8619248d3bce5bef4b03c835
use pyo3::prelude::*;
// Intentional: this adapter delegates all SBE density matrix operations to Python.
pub use crate::obstruction_engine::runtime::l097::sbe::*;
use crate::obstruction_engine::analysis::cohomology::cech_from_graph;
#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEConfig {
    #[pyo3(get)]
    pub model_name: String,
    #[pyo3(get)]
    pub distance_threshold: f64,
    #[pyo3(get)]
    pub coherence_threshold: f64,
    #[pyo3(get)]
    pub entropy_threshold: f64,
    #[pyo3(get)]
    pub hilbert_dim: usize,
}
impl Default for SBEConfig {
    fn default() -> Self {
        SBEConfig {
            model_name: "density_matrix".to_string(),
            distance_threshold: 2.0,
            coherence_threshold: 0.1,
            entropy_threshold: 5.0,
            hilbert_dim: DEFAULT_HILBERT_DIM,
        }
    }
}
#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEProcessResult {
    #[pyo3(get)]
    pub agent_id: String,
    #[pyo3(get)]
    pub coherence: f64,
    #[pyo3(get)]
    pub entropy: f64,
    #[pyo3(get)]
    pub symmetry_group: String,
    #[pyo3(get)]
    pub coherence_ok: bool,
    #[pyo3(get)]
    pub entropy_ok: bool,
    #[pyo3(get)]
    pub gravitational_anomaly: bool,
    #[pyo3(get)]
    pub hilbert_dim: usize,
    #[pyo3(get)]
    pub purity: f64,
    #[pyo3(get)]
    pub von_neumann_entropy_nats: f64,
    #[pyo3(get)]
    pub low_confidence: bool,
}
#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", expected_dim=None, config=None))]
pub fn sbe_process(
    text: &str,
    agent_id: &str,
    expected_dim: Option<usize>,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);
    let gravitational_anomaly = expected_dim.is_some_and(|dim| dim != rho.dim);
    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}
#[pyfunction]
#[pyo3(signature = (embeddings, agent_id="unknown", config=None))]
pub fn sbe_process_embeddings(
    embeddings: Vec<Vec<f64>>,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    if embeddings.is_empty() {
        return SBEProcessResult {
            agent_id: agent_id.to_string(),
            coherence: 0.0,
            entropy: 0.0,
            symmetry_group: "maximally_mixed".to_string(),
            coherence_ok: false,
            entropy_ok: true,
            gravitational_anomaly: false,
            hilbert_dim: 1,
            purity: 1.0,
            von_neumann_entropy_nats: 0.0,
            low_confidence: true,
        };
    }
    let dim = embeddings[0].len();
    let n_vectors = embeddings.len();
    let flat: Vec<f64> = embeddings.into_iter().flatten().collect();
    let rho = embeddings_to_density_matrix(&flat, n_vectors, dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, dim);
    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: n_vectors < 2,
    }
}
#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", config=None))]
pub fn sbe_process_complex(
    text: &str,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);
    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}
#[pyfunction]
#[pyo3(signature = (edges, num_nodes))]
pub fn sbe_process_proof_graph(
    edges: Vec<(usize, usize)>,
    num_nodes: usize,
) -> (f64, f64, f64, bool) {
    let cech = cech_from_graph(num_nodes, &edges);
    let mut rho = graph_to_density_matrix(num_nodes, &edges);
    if cech.betti_1 > 0 {
        rho = DensityMatrix::maximally_mixed(rho.dim);
    }
    let vn_entropy = rho.von_neumann_entropy();
    let purity = rho.purity();
    let coherence = rho.l1_coherence();
    (vn_entropy, purity, coherence, cech.exact)
}
#[pyfunction]
#[pyo3(signature = (text, hilbert_dim=None))]
pub fn sbe_density_matrix(text: &str, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho = text_to_density_matrix_complex(text, dim);
    let dim = rho.dim;
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let eigenvalues = rho.eigenvalues();
    let labels = make_bin_labels(dim);
    let diagonal: Vec<f64> = (0..dim).map(|i| rho.data[i * dim + i].re).collect();
    let mut off_diags: Vec<(usize, usize, f64, f64, f64)> = Vec::new();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let c = rho.data[i * dim + j];
                                let mag = c.norm();
                                if mag > 1e-10 {
                                    off_diags.push((i, j, c.re, c.im, mag));
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    off_diags.sort_by(|a, b| b.4.partial_cmp(&a.4).unwrap());
    off_diags.truncate(20);
    let diag_json: Vec<String> = diagonal
        .iter()
        .enumerate()
        .map(|(i, v)| format!("{{\"bin\":\"{}\",\"prob\":{:.6}}}", labels[i], v))
        .collect();
    let offdiag_json: Vec<String> = off_diags
        .iter()
        .map(|(i, j, re, im, mag)| {
            format!(
                "{{\"from\":\"{}\",\"to\":\"{}\",\"re\":{:.6},\"im\":{:.6},\"magnitude\":{:.6}}}",
                labels[*i], labels[*j], re, im, mag
            )
        })
        .collect();
    let eig_json: Vec<String> = eigenvalues
        .iter()
        .enumerate()
        .filter(|(_, v)| **v > 1e-10)
        .map(|(i, v)| format!("{{\"index\":{},\"value\":{:.8}}}", i, v))
        .collect();
    format!(
        r#"{{"dim":{},"purity":{:.8},"von_neumann_entropy_nats":{:.8},"entropy_bits":{:.8},"l1_coherence":{:.8},"trace":{:.8},"diagonal":[{}],"top_off_diagonal":[{}],"nonzero_eigenvalues":[{}],"total_eigenvalues":{}}}"#,
        dim,
        purity,
        vn_entropy,
        vn_entropy / std::f64::consts::LN_2,
        coherence,
        rho.trace(),
        diag_json.join(","),
        offdiag_json.join(","),
        eig_json.join(","),
        eigenvalues.len(),
    )
}
#[pyfunction]
pub fn sbe_config_default() -> SBEConfig {
    SBEConfig::default()
}
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_trace_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    trace_distance(&rho_a, &rho_b)
}
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_bures_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    bures_distance(&rho_a, &rho_b)
}
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_fidelity(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    quantum_fidelity(&rho_a, &rho_b)
}
#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_relative_entropy(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    relative_entropy(&rho_a, &rho_b)
}
#[pyfunction]
#[pyo3(signature = (texts, hilbert_dim=None))]
pub fn sbe_trajectory_analysis(texts: Vec<String>, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let states: Vec<DensityMatrix> = texts
        .iter()
        .map(|t| text_to_density_matrix_complex(t, dim))
        .collect();
    let traj = EvaluationTrajectory::new(states);
    let analysis = traj.analyze();
    let steps_json: Vec<String> = analysis.step_trace_distances
        .iter()
        .zip(analysis.step_bures_distances.iter())
        .zip(analysis.step_fidelities.iter())
        .enumerate()
        .map(|(i, ((td, bd), f))| {
            format!(
                "{{\"step\":{},\"trace_distance\":{:.8},\"bures_distance\":{:.8},\"fidelity\":{:.8}}}",
                i, td, bd, f
            )
        })
        .collect();
    format!(
        r#"{{"n_states":{},"total_trace_drift":{:.8},"total_bures_drift":{:.8},"path_length_trace":{:.8},"path_length_bures":{:.8},"curvature_ratio":{:.8},"has_collapse":{},"max_step_index":{},"max_step_distance":{:.8},"steps":[{}]}}"#,
        analysis.n_states,
        analysis.total_trace_drift,
        analysis.total_bures_drift,
        analysis.path_length_trace,
        analysis.path_length_bures,
        analysis.curvature_ratio,
        analysis.has_collapse,
        analysis.max_step_index,
        analysis.max_step_distance,
        steps_json.join(","),
    )
}
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<SBEConfig>()?;
    m.add_class::<SBEProcessResult>()?;
    m.add_function(wrap_pyfunction!(sbe_process, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_process_embeddings, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_process_complex, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_process_proof_graph, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_density_matrix, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_config_default, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_trace_distance, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_bures_distance, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_fidelity, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_relative_entropy, m)?)?;
    m.add_function(wrap_pyfunction!(sbe_trajectory_analysis, m)?)?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::{FRAC_1_SQRT_2, LN_2};
    const TOL: f64 = 1e-10;
    fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() < tol
    }
    #[test]
    fn test_pure_state_purity_is_one() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }
    #[test]
    fn test_pure_state_entropy_is_zero() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
    }
    #[test]
    fn test_pure_superposition() {
        let rho = DensityMatrix::pure(&[C64::real(FRAC_1_SQRT_2), C64::real(FRAC_1_SQRT_2)]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }
    #[test]
    fn test_pure_state_eigenvalues() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let eigs = rho.eigenvalues();
        assert_eq!(eigs.len(), 2);
        assert!(approx_eq(eigs[0], 1.0, TOL));
        assert!(approx_eq(eigs[1], 0.0, TOL));
    }
    #[test]
    fn test_maximally_mixed_purity() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.purity(), 0.25, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }
    #[test]
    fn test_maximally_mixed_entropy() {
        let d = 4;
        let rho = DensityMatrix::maximally_mixed(d);
        let expected = (d as f64).ln();
        assert!(approx_eq(rho.von_neumann_entropy(), expected, TOL));
    }
    #[test]
    fn test_maximally_mixed_zero_coherence() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.l1_coherence(), 0.0, TOL));
    }
    #[test]
    fn test_bloch_north_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 0.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }
    #[test]
    fn test_bloch_south_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, -1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 0.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 1.0, TOL));
    }
    #[test]
    fn test_bloch_origin_is_maximally_mixed() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 0.5, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), LN_2, TOL));
    }
    #[test]
    fn test_bloch_equator_pure() {
        let rho = DensityMatrix::from_bloch([1.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }
    #[test]
    fn test_bloch_roundtrip() {
        let r_in = [0.3, -0.5, 0.7];
        let rho = DensityMatrix::from_bloch(r_in);
        let r_out = rho.bloch_vector().unwrap();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            approx_eq(r_in[i], r_out[i], TOL),
                            "Bloch component {} mismatch: {} vs {}",
                            i,
                            r_in[i],
                            r_out[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }
    #[test]
    fn test_thermal_infinite_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 0.0);
        assert!(approx_eq(rho.purity(), 1.0 / 3.0, TOL));
    }
    #[test]
    fn test_thermal_zero_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1000.0);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }
    #[test]
    fn test_all_constructors_produce_valid_states() {
        assert!(DensityMatrix::pure(&[C64::ONE, C64::new(0.0, 1.0)]).is_valid());
        assert!(DensityMatrix::maximally_mixed(4).is_valid());
        assert!(DensityMatrix::from_probabilities(&[0.5, 0.3, 0.2]).is_valid());
        assert!(DensityMatrix::from_bloch([0.3, 0.4, 0.5]).is_valid());
        assert!(DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1.0).is_valid());
    }
    #[test]
    fn test_text_density_matrix_valid() {
        let rho = text_to_density_matrix(
            "the quick brown fox jumps over the lazy dog",
            DEFAULT_HILBERT_DIM,
        );
        assert!(rho.is_valid());
        assert_eq!(rho.dim, 28);
    }
    #[test]
    fn test_sbe_process_returns_real_values() {
        let result = sbe_process("Hello world", "test", None, None);
        assert!(result.purity > 0.0);
        assert!(result.purity <= 1.0);
        assert!(result.von_neumann_entropy_nats >= 0.0);
        assert_eq!(result.hilbert_dim, 28);
    }
    #[test]
    fn test_graph_density_matrix_physical_validity() {
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let rho = graph_to_density_matrix(4, &edges);
        assert!(rho.is_valid());
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }
}
#[cfg(test)]
mod prop_tests {
    use super::*;
    use proptest::prelude::*;
    proptest! {
        #[test]
        fn sbe_never_panics(text in ".*") {
            let result = sbe_process(&text, "prop", None, None);
            let _ = result.purity;
        }
        #[test]
        fn purity_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let p = rho.purity();
            let min_purity = 1.0 / 28.0 - 1e-6;
            prop_assert!(p >= min_purity, "Purity {:.8} below min {:.8}", p, min_purity);
            prop_assert!(p <= 1.0 + 1e-10, "Purity {:.8} above 1.0", p);
        }
        #[test]
        fn entropy_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let s = rho.von_neumann_entropy();
            let max_entropy = (28.0f64).ln() + 1e-6;
            prop_assert!(s >= -1e-10, "Entropy {:.8} is negative", s);
            prop_assert!(s <= max_entropy, "Entropy {:.8} above max {:.8}", s, max_entropy);
        }
        #[test]
        fn text_density_matrix_always_valid(text in ".{2,200}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            prop_assert!(rho.is_valid(), "text_to_density_matrix produced invalid state");
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__python__symmetry_breaking_engine.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__symmetry_breaking_engine.rs bytes=18624 sha256=97813f63136b940daf80c0571b8e45ef112a25e4aaeaee4d8f3fd6f2ea9bf69b


use pyo3::prelude::*;

pub use super::sbe::*;

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEConfig {
    #[pyo3(get)]
    pub model_name: String,
    #[pyo3(get)]
    pub distance_threshold: f64,
    #[pyo3(get)]
    pub coherence_threshold: f64,
    #[pyo3(get)]
    pub entropy_threshold: f64,
    #[pyo3(get)]
    pub hilbert_dim: usize,
}

impl Default for SBEConfig {
    fn default() -> Self {
        SBEConfig {
            model_name: "density_matrix".to_string(),
            distance_threshold: 2.0,
            coherence_threshold: 0.1,
            entropy_threshold: 5.0, // bits — matches sbe_process gate
            hilbert_dim: DEFAULT_HILBERT_DIM,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEProcessResult {
    #[pyo3(get)]
    pub agent_id: String,
    #[pyo3(get)]
    pub coherence: f64,
    #[pyo3(get)]
    pub entropy: f64,
    #[pyo3(get)]
    pub symmetry_group: String,
    #[pyo3(get)]
    pub coherence_ok: bool,
    #[pyo3(get)]
    pub entropy_ok: bool,
    #[pyo3(get)]
    pub gravitational_anomaly: bool,
    #[pyo3(get)]
    pub hilbert_dim: usize,
    #[pyo3(get)]
    pub purity: f64,
    #[pyo3(get)]
    pub von_neumann_entropy_nats: f64,
    #[pyo3(get)]
    pub low_confidence: bool,
}

#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", expected_dim=None, config=None))]
pub fn sbe_process(
    text: &str,
    agent_id: &str,
    expected_dim: Option<usize>,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);

    let gravitational_anomaly = expected_dim.is_some_and(|dim| dim != rho.dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}

#[pyfunction]
#[pyo3(signature = (embeddings, agent_id="unknown", config=None))]
pub fn sbe_process_embeddings(
    embeddings: Vec<Vec<f64>>,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();

    if embeddings.is_empty() {
        return SBEProcessResult {
            agent_id: agent_id.to_string(),
            coherence: 0.0,
            entropy: 0.0,
            symmetry_group: "maximally_mixed".to_string(),
            coherence_ok: false,
            entropy_ok: true,
            gravitational_anomaly: false,
            hilbert_dim: 1,
            purity: 1.0,
            von_neumann_entropy_nats: 0.0,
            low_confidence: true,
        };
    }

    let dim = embeddings[0].len();
    let n_vectors = embeddings.len();
    let flat: Vec<f64> = embeddings.into_iter().flatten().collect();

    let rho = embeddings_to_density_matrix(&flat, n_vectors, dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: n_vectors < 2,
    }
}

#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", config=None))]
pub fn sbe_process_complex(
    text: &str,
    agent_id: &str,
    config: Option<SBEConfig>,
) -> SBEProcessResult {
    let cfg = config.unwrap_or_default();
    let text_len = text.chars().count();
    let rho = text_to_density_matrix_complex(text, cfg.hilbert_dim);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= cfg.coherence_threshold,
        entropy_ok: entropy_bits <= cfg.entropy_threshold,
        gravitational_anomaly: false,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
        low_confidence: text_len < MIN_RELIABLE_TEXT_LEN,
    }
}

#[pyfunction]
#[pyo3(signature = (edges, num_nodes))]
pub fn sbe_process_proof_graph(
    edges: Vec<(usize, usize)>,
    num_nodes: usize,
) -> (f64, f64, f64, bool) {
    let cech = CechCohomology::compute(num_nodes, &edges);
    let mut rho = graph_to_density_matrix(num_nodes, &edges);

    if cech.betti_1 > 0 {
        rho = DensityMatrix::maximally_mixed(rho.dim);
    }

    let vn_entropy = rho.von_neumann_entropy();
    let purity = rho.purity();
    let coherence = rho.l1_coherence();

    (vn_entropy, purity, coherence, cech.exact)
}

#[pyfunction]
#[pyo3(signature = (text, hilbert_dim=None))]
pub fn sbe_density_matrix(text: &str, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho = text_to_density_matrix_complex(text, dim);
    let dim = rho.dim;
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let eigenvalues = rho.eigenvalues();

    let labels = make_bin_labels(dim);

    let diagonal: Vec<f64> = (0..dim).map(|i| rho.data[i * dim + i].re).collect();

    let mut off_diags: Vec<(usize, usize, f64, f64, f64)> = Vec::new();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let c = rho.data[i * dim + j];
                                let mag = c.norm();
                                if mag > 1e-10 {
                                    off_diags.push((i, j, c.re, c.im, mag));
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    off_diags.sort_by(|a, b| b.4.partial_cmp(&a.4).unwrap());
    off_diags.truncate(20);

    let diag_json: Vec<String> = diagonal
        .iter()
        .enumerate()
        .map(|(i, v)| format!("{{\"bin\":\"{}\",\"prob\":{:.6}}}", labels[i], v))
        .collect();

    let offdiag_json: Vec<String> = off_diags
        .iter()
        .map(|(i, j, re, im, mag)| {
            format!(
                "{{\"from\":\"{}\",\"to\":\"{}\",\"re\":{:.6},\"im\":{:.6},\"magnitude\":{:.6}}}",
                labels[*i], labels[*j], re, im, mag
            )
        })
        .collect();

    let eig_json: Vec<String> = eigenvalues
        .iter()
        .enumerate()
        .filter(|(_, v)| **v > 1e-10)
        .map(|(i, v)| format!("{{\"index\":{},\"value\":{:.8}}}", i, v))
        .collect();

    format!(
        r#"{{"dim":{},"purity":{:.8},"von_neumann_entropy_nats":{:.8},"entropy_bits":{:.8},"l1_coherence":{:.8},"trace":{:.8},"diagonal":[{}],"top_off_diagonal":[{}],"nonzero_eigenvalues":[{}],"total_eigenvalues":{}}}"#,
        dim,
        purity,
        vn_entropy,
        vn_entropy / std::f64::consts::LN_2,
        coherence,
        rho.trace(),
        diag_json.join(","),
        offdiag_json.join(","),
        eig_json.join(","),
        eigenvalues.len(),
    )
}

#[pyfunction]
pub fn sbe_config_default() -> SBEConfig {
    SBEConfig::default()
}

#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_trace_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    trace_distance(&rho_a, &rho_b)
}

#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_bures_distance(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    bures_distance(&rho_a, &rho_b)
}

#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_fidelity(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    quantum_fidelity(&rho_a, &rho_b)
}

#[pyfunction]
#[pyo3(signature = (text_a, text_b, hilbert_dim=None))]
pub fn sbe_relative_entropy(text_a: &str, text_b: &str, hilbert_dim: Option<usize>) -> f64 {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let rho_a = text_to_density_matrix_complex(text_a, dim);
    let rho_b = text_to_density_matrix_complex(text_b, dim);
    relative_entropy(&rho_a, &rho_b)
}

#[pyfunction]
#[pyo3(signature = (texts, hilbert_dim=None))]
pub fn sbe_trajectory_analysis(texts: Vec<String>, hilbert_dim: Option<usize>) -> String {
    let dim = hilbert_dim.unwrap_or(DEFAULT_HILBERT_DIM);
    let states: Vec<DensityMatrix> = texts
        .iter()
        .map(|t| text_to_density_matrix_complex(t, dim))
        .collect();

    let traj = ReasoningTrajectory::new(states);
    let analysis = traj.analyze();

    let steps_json: Vec<String> = analysis.step_trace_distances
        .iter()
        .zip(analysis.step_bures_distances.iter())
        .zip(analysis.step_fidelities.iter())
        .enumerate()
        .map(|(i, ((td, bd), f))| {
            format!(
                "{{\"step\":{},\"trace_distance\":{:.8},\"bures_distance\":{:.8},\"fidelity\":{:.8}}}",
                i, td, bd, f
            )
        })
        .collect();

    format!(
        r#"{{"n_states":{},"total_trace_drift":{:.8},"total_bures_drift":{:.8},"path_length_trace":{:.8},"path_length_bures":{:.8},"curvature_ratio":{:.8},"has_collapse":{},"max_step_index":{},"max_step_distance":{:.8},"steps":[{}]}}"#,
        analysis.n_states,
        analysis.total_trace_drift,
        analysis.total_bures_drift,
        analysis.path_length_trace,
        analysis.path_length_bures,
        analysis.curvature_ratio,
        analysis.has_collapse,
        analysis.max_step_index,
        analysis.max_step_distance,
        steps_json.join(","),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::{FRAC_1_SQRT_2, LN_2};

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() < tol
    }

    #[test]
    fn test_pure_state_purity_is_one() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_pure_state_entropy_is_zero() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
    }

    #[test]
    fn test_pure_superposition() {
        let rho = DensityMatrix::pure(&[C64::real(FRAC_1_SQRT_2), C64::real(FRAC_1_SQRT_2)]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_pure_state_eigenvalues() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let eigs = rho.eigenvalues();
        assert_eq!(eigs.len(), 2);
        assert!(approx_eq(eigs[0], 1.0, TOL));
        assert!(approx_eq(eigs[1], 0.0, TOL));
    }

    #[test]
    fn test_maximally_mixed_purity() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.purity(), 0.25, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_maximally_mixed_entropy() {
        let d = 4;
        let rho = DensityMatrix::maximally_mixed(d);
        let expected = (d as f64).ln();
        assert!(approx_eq(rho.von_neumann_entropy(), expected, TOL));
    }

    #[test]
    fn test_maximally_mixed_zero_coherence() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.l1_coherence(), 0.0, TOL));
    }

    #[test]
    fn test_bloch_north_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 0.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    #[test]
    fn test_bloch_south_pole() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, -1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 0.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 1.0, TOL));
    }

    #[test]
    fn test_bloch_origin_is_maximally_mixed() {
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 0.5, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), LN_2, TOL));
    }

    #[test]
    fn test_bloch_equator_pure() {
        let rho = DensityMatrix::from_bloch([1.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_bloch_roundtrip() {
        let r_in = [0.3, -0.5, 0.7];
        let rho = DensityMatrix::from_bloch(r_in);
        let r_out = rho.bloch_vector().unwrap();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            approx_eq(r_in[i], r_out[i], TOL),
                            "Bloch component {} mismatch: {} vs {}",
                            i,
                            r_in[i],
                            r_out[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_thermal_infinite_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 0.0);
        assert!(approx_eq(rho.purity(), 1.0 / 3.0, TOL));
    }

    #[test]
    fn test_thermal_zero_temperature() {
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1000.0);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    #[test]
    fn test_all_constructors_produce_valid_states() {
        assert!(DensityMatrix::pure(&[C64::ONE, C64::new(0.0, 1.0)]).is_valid());
        assert!(DensityMatrix::maximally_mixed(4).is_valid());
        assert!(DensityMatrix::from_probabilities(&[0.5, 0.3, 0.2]).is_valid());
        assert!(DensityMatrix::from_bloch([0.3, 0.4, 0.5]).is_valid());
        assert!(DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1.0).is_valid());
    }

    #[test]
    fn test_text_density_matrix_valid() {
        let rho = text_to_density_matrix(
            "the quick brown fox jumps over the lazy dog",
            DEFAULT_HILBERT_DIM,
        );
        assert!(rho.is_valid());
        assert_eq!(rho.dim, 28);
    }

    #[test]
    fn test_sbe_process_returns_real_values() {
        let result = sbe_process("Hello world", "test", None, None);
        assert!(result.purity > 0.0);
        assert!(result.purity <= 1.0);
        assert!(result.von_neumann_entropy_nats >= 0.0);
        assert_eq!(result.hilbert_dim, 28);
    }

    #[test]
    fn test_graph_density_matrix_physical_validity() {
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let rho = graph_to_density_matrix(4, &edges);
        assert!(rho.is_valid());
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }
}

#[cfg(test)]
mod prop_tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn sbe_never_panics(text in ".*") {
            let result = sbe_process(&text, "prop", None, None);
            let _ = result.purity;
        }

        #[test]
        fn purity_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let p = rho.purity();
            let min_purity = 1.0 / 28.0 - 1e-6;
            prop_assert!(p >= min_purity, "Purity {:.8} below min {:.8}", p, min_purity);
            prop_assert!(p <= 1.0 + 1e-10, "Purity {:.8} above 1.0", p);
        }

        #[test]
        fn entropy_bounded(text in ".{2,500}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            let s = rho.von_neumann_entropy();
            let max_entropy = (28.0f64).ln() + 1e-6;
            prop_assert!(s >= -1e-10, "Entropy {:.8} is negative", s);
            prop_assert!(s <= max_entropy, "Entropy {:.8} above max {:.8}", s, max_entropy);
        }

        #[test]
        fn text_density_matrix_always_valid(text in ".{2,200}") {
            let rho = text_to_density_matrix(&text, DEFAULT_HILBERT_DIM);
            prop_assert!(rho.is_valid(), "text_to_density_matrix produced invalid state");
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__symmetry_breaking_engine.rs
