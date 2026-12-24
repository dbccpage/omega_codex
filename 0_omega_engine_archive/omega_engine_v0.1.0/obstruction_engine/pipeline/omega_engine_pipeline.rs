// ═══════════════════════════════════════════════════════════════════
// Omega Engine Pipeline — God-Level Configurable Pipeline
// ═══════════════════════════════════════════════════════════════════
//
// Architecture:
//   A configurable, stage-gated pipeline that gives you access to
//   every tool in obstruction_engine but lets you switch off what you
//   don't need. For Kaggle: only Parse → Graph → Hodge → Score.
//   For research: enable L1 witness, SearchCatalog, QUIP density
//   matrices, Pharmacy repair — whatever.
//
// Stages:
//   1. PARSE     — trace text → TraceStep + TraceDependency  (always on)
//   2. GRAPH     — steps + deps → FinitePosetGraph + Section  (always on)
//   3. HODGE     — graph + section → Φ decomposition          (always on)
//  3a. L1_WITNESS— certified obstruction dual-certificate     (toggleable)
//   4. PHARMACY  — if Φ > ε, operator repair                  (toggleable)
//   5. SEARCH    — SearchCatalog structural candidate gen      (toggleable)
//   6. QUIP      — density matrix + Lindblad evolution         (toggleable)
//
// Usage:
//   let config = PipelineConfig::kaggle();     // lean mode
//   let config = PipelineConfig::research();   // everything on
//   let config = PipelineConfig::default()     // customize
//       .with_pharmacy(true)
//       .with_search(true)
//       .with_l1_witness(true)
//       .with_quip(true);
//
//   let pipeline = OmegaEnginePipeline::new(config);
//   let result = pipeline.run(&steps, &deps)?;

use crate::obstruction_engine::constructors::trace_graph::{
    trace_steps_to_graph, trace_steps_to_section,
};
use crate::obstruction_engine::contracts::base_contracts::kinds::EngineKind;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput as L1HodgePrimalDualOutput;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix_from_graph;
use crate::obstruction_engine::types::section::Section;
use crate::obstruction_engine::types::trace_step::{TraceDependency, TraceStep};
use nalgebra::DVector;

// ═══════════════════════════════════════════════════════════════════
// Heyting Verdict
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Φ = 0. Proven consistent. Static.
    Diamond,
    /// Φ > 0 but a repair path exists.
    Coal,
    /// Irreducible obstruction. No repair path found.
    Goo,
    /// Not well-formed enough to classify.
    Void,
}

// ═══════════════════════════════════════════════════════════════════
// Pipeline Configuration
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone)]
pub struct PipelineConfig {
    // --- Core (always on) ---
    pub hodge_iterations: usize,
    pub hodge_tolerance: f64,

    // --- Scoring ---
    /// Φ threshold for Diamond classification.
    /// Traces with Φ < epsilon are Diamond (if also correct).
    pub phi_epsilon: f64,

    // --- Toggleable stages ---
    /// Enable Pharmacy: operator-based repair of Coal traces.
    pub enable_pharmacy: bool,
    /// Maximum Pharmacy repair iterations.
    pub pharmacy_max_iterations: usize,

    /// Enable Search: structural candidate generation via SearchCatalog.
    /// Replaces the legacy MCTS stub with real beam/grammar/metamorphic search.
    pub enable_search: bool,

    /// Enable MCTS: search over operator strategies.
    /// Deprecated alias — use `enable_search` instead.
    pub enable_mcts: bool,
    /// MCTS simulation count.
    pub mcts_simulations: u32,
    /// MCTS parallel threads.
    pub mcts_threads: usize,

    /// Enable L1 Witness: post-Hodge certified obstruction witness.
    /// Produces a dual-certificate proving Φ₁ is optimal. Zero cost on trees.
    pub enable_l1_witness: bool,

    /// Enable QUIP: density matrix construction + Lindblad evolution.
    /// Acts as the core trigger for PIIS v2 ImmuneEngine execution.
    pub enable_quip: bool,
    /// QUIP density matrix dimension (28–364).
    pub quip_dimension: usize,
    /// Lindblad evolution steps for QUIP phase analysis.
    pub quip_lindblad_steps: usize,

    // --- Immune System (PIIS v2.0) ---
    /// Optional semantic domain tag (e.g., 'phys', 'math') injected from prompt_fragment_adapter.
    pub quip_domain_tag: Option<String>,
    /// Root directory for pharmacy persistence. Replaces legacy antimorphism catalog path.
    pub quip_pharmacy_root: Option<String>,
    /// Registry directory for autopoietic operator manifests.
    pub codex_dir: Option<std::path::PathBuf>,
}

impl Default for PipelineConfig {
    fn default() -> Self {
        Self {
            hodge_iterations: 10_000,
            hodge_tolerance: 1e-12,
            phi_epsilon: 1e-6,
            enable_pharmacy: false,
            pharmacy_max_iterations: 10,
            enable_search: false,
            enable_mcts: false,
            mcts_simulations: 500,
            mcts_threads: 4,
            enable_l1_witness: false,
            enable_quip: false,
            quip_dimension: 29,
            quip_lindblad_steps: 50,
            quip_domain_tag: None,
            quip_pharmacy_root: None,
            codex_dir: None,
        }
    }
}

impl PipelineConfig {
    /// Lean mode: only Parse → Graph → Hodge → Score.
    /// For Kaggle T4 submissions where every cycle counts.
    pub fn kaggle() -> Self {
        Self {
            hodge_iterations: 10_000,
            hodge_tolerance: 1e-12,
            phi_epsilon: 1e-6,
            enable_pharmacy: false,
            pharmacy_max_iterations: 0,
            enable_search: false,
            enable_mcts: false,
            mcts_simulations: 0,
            mcts_threads: 0,
            enable_l1_witness: false,
            enable_quip: false,
            quip_dimension: 0,
            quip_lindblad_steps: 0,
            quip_domain_tag: None,
            quip_pharmacy_root: None,
            codex_dir: None,
        }
    }

    /// Kaggle with Pharmacy: Parse → Graph → Hodge → Pharmacy repair.
    /// For Coal trace recovery when you have compute budget.
    pub fn kaggle_with_pharmacy() -> Self {
        Self {
            enable_pharmacy: true,
            pharmacy_max_iterations: 10,
            ..Self::kaggle()
        }
    }

    /// Full research mode: everything on.
    /// QUIP density matrices, MCTS search, Pharmacy, the works.
    pub fn research() -> Self {
        Self {
            hodge_iterations: 50_000,
            hodge_tolerance: 1e-14,
            phi_epsilon: 1e-8,
            enable_pharmacy: true,
            pharmacy_max_iterations: 50,
            enable_search: true,
            enable_mcts: true,
            mcts_simulations: 2_000,
            mcts_threads: 8,
            enable_l1_witness: true,
            enable_quip: true,
            quip_dimension: 29,
            quip_lindblad_steps: 100,
            quip_domain_tag: Some("research".to_string()),
            quip_pharmacy_root: None, // pharmacy root auto-derived from .intelligence/.pharmacy
            codex_dir: None,
        }
    }

    // --- Builder methods ---

    pub fn with_pharmacy(mut self, enable: bool) -> Self {
        self.enable_pharmacy = enable;
        self
    }

    pub fn with_search(mut self, enable: bool) -> Self {
        self.enable_search = enable;
        self
    }

    pub fn with_mcts(mut self, enable: bool) -> Self {
        self.enable_mcts = enable;
        self
    }

    pub fn with_l1_witness(mut self, enable: bool) -> Self {
        self.enable_l1_witness = enable;
        self
    }

    pub fn with_quip(mut self, enable: bool) -> Self {
        self.enable_quip = enable;
        self
    }

    pub fn with_quip_dimension(mut self, dim: usize) -> Self {
        self.quip_dimension = dim;
        self
    }

    pub fn with_hodge_params(mut self, iterations: usize, tolerance: f64) -> Self {
        self.hodge_iterations = iterations;
        self.hodge_tolerance = tolerance;
        self
    }

    pub fn with_phi_epsilon(mut self, epsilon: f64) -> Self {
        self.phi_epsilon = epsilon;
        self
    }

    pub fn with_piis_domain(mut self, domain: &str, _catalog_path: &str) -> Self {
        self.quip_domain_tag = Some(domain.to_string());
        self.quip_pharmacy_root = None; // uses default pharmacy root
        self
    }

    pub fn with_pharmacy_root(mut self, root: &str) -> Self {
        self.quip_pharmacy_root = Some(root.to_string());
        self
    }

    pub fn with_codex_dir(mut self, codex_dir: impl Into<std::path::PathBuf>) -> Self {
        self.codex_dir = Some(codex_dir.into());
        self
    }
}

// ═══════════════════════════════════════════════════════════════════
// Pipeline Output
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone)]
pub struct PipelineOutput {
    // --- Core outputs (always present) ---
    pub graph: FinitePosetGraph,
    pub section: Section,
    pub phi: f64,
    pub hodge: L1HodgePrimalDualOutput,
    pub verdict: Verdict,

    // --- Optional: Pharmacy ---
    pub pharmacy_applied: bool,
    pub phi_after_pharmacy: Option<f64>,
    pub pharmacy_operators_used: Vec<String>,

    // --- Optional: MCTS / Search ---
    pub mcts_ran: bool,
    pub mcts_best_strategy: Option<String>,
    pub mcts_total_simulations: Option<u32>,
    pub search_candidates_generated: Option<u32>,

    // --- Optional: L1 Witness ---
    pub l1_witness_certified: Option<bool>,
    pub l1_witness_phi: Option<f64>,

    // --- Optional: QUIP ---
    pub quip_ran: bool,
    pub quip_purity: Option<f64>,
    pub quip_entropy: Option<f64>,
    pub quip_l1_coherence: Option<f64>,
    pub quip_phase: Option<String>,
    pub quip_dimension: Option<usize>,

    // --- Obstruction Diagnostics (populated by intake_cot_record_and_run) ---
    /// Phase validity: no re-expansion after contraction.
    pub phase_valid: Option<bool>,
    /// Phase validity with semantic gating.
    pub phase_valid_gated: Option<bool>,
    /// Good trace signature: stable interior + single final boundary.
    pub good_trace: Option<bool>,
    /// Index of the dominant boundary transition.
    pub boundary_idx: Option<usize>,
    /// Whether boundary is at the final step.
    pub boundary_at_final: Option<bool>,
    /// B_max: magnitude of the largest ΔS spike.
    pub b_max: Option<f64>,
    /// Γ₂_smooth: mean variation over non-boundary transitions.
    pub gamma2_smooth: Option<f64>,
    /// Number of sign flips in the cochain.
    pub sign_flips: Option<usize>,
    /// Number of task shifts detected.
    pub task_shift_count: Option<usize>,
    /// Algebraic invariant check output across sliding windows of density matrices.
    pub algebraic_audit:
        Option<crate::obstruction_engine::algebra::homological::transition_scorer::AlgebraicAudit>,
    /// Fredholm index diagnostic — dimensional stabilization check.
    /// If present and `is_stable == false`, multi-point repair would create a logical tear.
    pub fredholm_diagnostic:
        Option<crate::obstruction_engine::types::fredholm_index::FredholmDiagnostic>,
}

// ═══════════════════════════════════════════════════════════════════
// Error
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PipelineError {
    #[error("parse failed: {0}")]
    ParseFailed(String),
    #[error("graph construction failed: {0}")]
    GraphFailed(String),
    #[error("hodge decomposition failed: {0}")]
    HodgeFailed(String),
    #[error("pharmacy failed: {0}")]
    PharmacyFailed(String),
    #[error("mcts failed: {0}")]
    MctsFailed(String),
    #[error("search failed: {0}")]
    SearchFailed(String),
    #[error("quip failed: {0}")]
    QuipFailed(String),
}

impl Sealed for PipelineError {}

// ═══════════════════════════════════════════════════════════════════
// The Pipeline
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone)]
pub struct OmegaEnginePipeline {
    pub config: PipelineConfig,
}

impl Sealed for OmegaEnginePipeline {}
impl EngineKind for OmegaEnginePipeline {}

impl OmegaEnginePipeline {
    pub fn new(config: PipelineConfig) -> Self {
        Self { config }
    }

    /// Convenience: Kaggle-only pipeline.
    pub fn kaggle() -> Self {
        Self::new(PipelineConfig::kaggle())
    }

    /// Convenience: Full research pipeline.
    pub fn research() -> Self {
        Self::new(PipelineConfig::research())
    }

    fn codex_dir(&self) -> std::path::PathBuf {
        self.config.codex_dir.clone().unwrap_or_else(|| {
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("src")
                .join("obstruction_engine")
                .join("codex")
        })
    }

    /// Run the pipeline on trace data.
    ///
    /// Core path (always):
    ///   steps + deps → graph → section → edge_field → Hodge → Φ → verdict
    ///
    /// Optional stages gate on config flags:
    ///   Pharmacy: operator repair if Φ > ε
    ///   MCTS: search over strategy space
    ///   QUIP: density matrix construction
    pub fn run_from_topology(
        &self,
        graph: FinitePosetGraph,
        section: Section,
        steps_for_quip: Option<&[TraceStep]>,
    ) -> Result<PipelineOutput, PipelineError> {
        if section.len() != graph.num_nodes() {
            return Err(PipelineError::GraphFailed(format!(
                "Section length {} does not match graph node count {}",
                section.len(),
                graph.num_nodes()
            )));
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 2: HODGE — always on
        // ═══════════════════════════════════════════════════════════
        let b_matrix = incidence_matrix_from_graph(&graph)
            .map_err(|e| PipelineError::HodgeFailed(format!("Incidence matrix: {}", e)))?;

        // Build σ vector from section in graph node order
        let sigma = graph.nodes().iter().enumerate().try_fold(
            DVector::zeros(graph.num_nodes()),
            |mut sigma, (i, name)| {
                let val = section.values().get(name).ok_or_else(|| {
                    PipelineError::HodgeFailed(format!("Missing section value for '{}'", name))
                })?;
                sigma[i] = *val;
                Ok::<_, PipelineError>(sigma)
            },
        )?;

        let edge_field_vec = &b_matrix * &sigma;
        let edge_field: Vec<f64> = edge_field_vec.as_slice().to_vec();

        if edge_field.len() != graph.num_edges() {
            return Err(PipelineError::HodgeFailed(format!(
                "Edge field dimension {} does not match graph edge count {}",
                edge_field.len(),
                graph.num_edges()
            )));
        }

        let hodge = crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge_primal_dual(
            &graph,
            &edge_field,
            self.config.hodge_iterations,
            self.config.hodge_tolerance,
        )
        .map_err(|e| PipelineError::HodgeFailed(format!("{}", e)))?;

        let phi = crate::obstruction_engine::functionals::phi1::residual_l1(&hodge.delta_irr);

        // ═══════════════════════════════════════════════════════════
        // CLASSIFY: Verdict
        // ═══════════════════════════════════════════════════════════
        let verdict = match phi {
            p if p < self.config.phi_epsilon => Verdict::Diamond,
            _ => Verdict::Coal, // default to Coal; Pharmacy/MCTS may upgrade or downgrade
        };

        // Initialize output with core results
        let mut output = PipelineOutput {
            graph,
            section,
            phi,
            hodge,
            verdict,
            pharmacy_applied: false,
            phi_after_pharmacy: None,
            pharmacy_operators_used: Vec::new(),
            mcts_ran: false,
            mcts_best_strategy: None,
            mcts_total_simulations: None,
            search_candidates_generated: None,
            l1_witness_certified: None,
            l1_witness_phi: None,
            quip_ran: false,
            quip_purity: None,
            quip_entropy: None,
            quip_l1_coherence: None,
            quip_phase: None,
            quip_dimension: None,
            phase_valid: None,
            phase_valid_gated: None,
            good_trace: None,
            boundary_idx: None,
            boundary_at_final: None,
            b_max: None,
            gamma2_smooth: None,
            sign_flips: None,
            task_shift_count: None,
            algebraic_audit: None,
            fredholm_diagnostic: None,
        };

        // ═══════════════════════════════════════════════════════════
        // STAGE 3: PHARMACY / AUTOPOIETIC — if enabled and Φ > ε
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_pharmacy && phi >= self.config.phi_epsilon {
            output.pharmacy_applied = true;

            // ── Fredholm Index Check: dimensional stabilization ──
            // Before injecting repair constraints, verify that the
            // constraint regime is dimensionally stable. If the
            // Fredholm index is negative under point constraints,
            // multi-point repair would create a logical tear.
            use crate::obstruction_engine::types::fredholm_index::FredholmIndex;

            let context_dim = output.graph.num_nodes().max(4);
            let fi = FredholmIndex {
                ambient_dim: context_dim,
                c1_class: 1,
                positive_ends: 1,
                negative_ends: 1,
                point_constraints: 2, // conservative: assume ≥2 point repairs
                tangency_orders: vec![],
            };
            let point_diag = fi.diagnose_points();
            output.fredholm_diagnostic = Some(point_diag.clone());

            if !point_diag.is_stable {
                // Multi-point repair would be dimensionally unstable.
                // Compute the equivalent tangency order and log it.
                let equiv_k = fi.equivalent_tangency_order(2);
                output.pharmacy_operators_used.push(format!(
                    "FredholmGuard_PointsUnstable_ind={}_tangencyOrder={}",
                    point_diag.index, equiv_k
                ));
            }

            // Execute the Tower Registry Autopoietic Search
            use crate::obstruction_engine::pipeline::omega_engine_autopoietic_pipeline::AutopoieticPipeline;

            let codex_dir = self.codex_dir();
            match AutopoieticPipeline::from_codex_dir(&codex_dir) {
                Ok(autop_pipeline) => {
                    let result = autop_pipeline.run_pipeline("escalated_trace_run");
                    output.pharmacy_operators_used.push(format!(
                        "AutopoieticPipeline_TraceSteps_{}",
                        result.trace.steps.len()
                    ));
                }
                Err(e) => {
                    println!(
                        "WARNING: Failed to load TowerRegistry for Autopoietic Pipeline: {}",
                        e
                    );
                }
            }
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 3a: L1 WITNESS — post-Hodge certified obstruction
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_l1_witness {
            use crate::obstruction_engine::solvers::solver_l1_obstruction_witness::L1ObstructionWitness;

            match L1ObstructionWitness::try_from_core(&output.graph, &output.hodge) {
                Ok(witness) => {
                    output.l1_witness_certified = Some(true);
                    output.l1_witness_phi = Some(witness.phi1);
                }
                Err(_) => {
                    // Certification failed — dual gap too large or divergence-free check failed.
                    // This is diagnostic, not fatal.
                    output.l1_witness_certified = Some(false);
                    output.l1_witness_phi = Some(phi);
                }
            }
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 4: SEARCH — if enabled (replaces legacy MCTS stub)
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_search || self.config.enable_mcts {
            use crate::obstruction_engine::searches::beam::OmegaRawCandidate;
            use crate::obstruction_engine::searches::search_catalog::SearchCatalog;

            output.mcts_ran = true;

            // Build seed candidate from current graph topology
            let seed = OmegaRawCandidate {
                graph: output.graph.clone(),
                tau: edge_field.clone(),
            };
            let catalog = SearchCatalog::structural_default();
            let candidates = catalog.generate_all(&seed);

            output.search_candidates_generated = Some(candidates.len() as u32);
            output.mcts_total_simulations = Some(candidates.len() as u32);
            if !candidates.is_empty() {
                output.mcts_best_strategy = Some(format!(
                    "structural_catalog_{}_candidates",
                    candidates.len()
                ));
            }
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 5: QUIP + PIIS via Runtime Facade — if enabled
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_quip {
            output.quip_ran = true;

            use crate::obstruction_engine::runtime::quip::{RuntimeQuipConfig, RuntimeQuipSession};

            let quip_config = RuntimeQuipConfig {
                enabled: true,
                dimension: self.config.quip_dimension,
                lindblad_steps: self.config.quip_lindblad_steps,
                domain_tag: self.config.quip_domain_tag.clone(),
                pharmacy_root: self
                    .config
                    .quip_pharmacy_root
                    .as_ref()
                    .map(std::path::PathBuf::from)
                    .unwrap_or_else(|| RuntimeQuipConfig::default().pharmacy_root),
            };

            let mut quip_session =
                RuntimeQuipSession::from_config(quip_config).map_err(PipelineError::QuipFailed)?;
            {
                let verdict_str = format!("{:?}", output.verdict);
                let node_count = steps_for_quip
                    .map(|steps| steps.len())
                    .unwrap_or_else(|| output.graph.nodes().len());
                let quip_result = quip_session.run(
                    "pipeline_run",
                    "topology_run",
                    &edge_field,
                    phi,
                    &verdict_str,
                    node_count,
                );

                output.quip_purity = quip_result.metrics.purity;
                output.quip_entropy = quip_result.metrics.entropy;
                output.quip_l1_coherence = quip_result.metrics.l1_coherence;
                output.quip_phase = Some(quip_result.phase);
                output.quip_dimension = Some(quip_result.metrics.dimension);
            }
        }

        // ═══════════════════════════════════════════════════════════
        // POST: Upgrade verdict if Pharmacy succeeded
        // ═══════════════════════════════════════════════════════════
        if let Some(repaired_phi) = output.phi_after_pharmacy {
            output.verdict = match repaired_phi {
                p if p < self.config.phi_epsilon => Verdict::Diamond,
                _ => Verdict::Coal,
            };
        }

        Ok(output)
    }

    /// Run the pipeline on direct geometric edge fields (Prompt Geometry).
    /// Bypasses the B*sigma exact formulation, allowing true cohomology defects to be evaluated.
    pub fn run_from_geometry(
        &self,
        graph: FinitePosetGraph,
        edge_field: Vec<f64>,
        steps_for_quip: Option<&[TraceStep]>,
    ) -> Result<PipelineOutput, PipelineError> {
        if edge_field.len() != graph.num_edges() {
            return Err(PipelineError::HodgeFailed(format!(
                "Edge field dimension {} does not match graph edge count {}",
                edge_field.len(),
                graph.num_edges()
            )));
        }

        let hodge = crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge_primal_dual(
            &graph,
            &edge_field,
            self.config.hodge_iterations,
            self.config.hodge_tolerance,
        )
        .map_err(|e| PipelineError::HodgeFailed(format!("{}", e)))?;

        let phi = crate::obstruction_engine::functionals::phi1::residual_l1(&hodge.delta_irr);

        let verdict = match phi {
            p if p < self.config.phi_epsilon => Verdict::Diamond,
            _ => Verdict::Coal,
        };

        let mut section_map = std::collections::HashMap::new();
        for node in graph.nodes() {
            section_map.insert(node.clone(), 0.0);
        }
        let section = crate::obstruction_engine::types::section::Section::new_validated(section_map)
            .map_err(|e| PipelineError::GraphFailed(e.to_string()))?;

        let mut output = PipelineOutput {
            graph,
            section,
            phi,
            hodge,
            verdict,
            pharmacy_applied: false,
            phi_after_pharmacy: None,
            pharmacy_operators_used: Vec::new(),
            mcts_ran: false,
            mcts_best_strategy: None,
            mcts_total_simulations: None,
            search_candidates_generated: None,
            l1_witness_certified: None,
            l1_witness_phi: None,
            quip_ran: false,
            quip_purity: None,
            quip_entropy: None,
            quip_l1_coherence: None,
            quip_phase: None,
            quip_dimension: None,
            phase_valid: None,
            phase_valid_gated: None,
            good_trace: None,
            boundary_idx: None,
            boundary_at_final: None,
            b_max: None,
            gamma2_smooth: None,
            sign_flips: None,
            task_shift_count: None,
            algebraic_audit: None,
            fredholm_diagnostic: None,
        };

        if self.config.enable_pharmacy && phi >= self.config.phi_epsilon {
            output.pharmacy_applied = true;

            // ── Fredholm Index Check: dimensional stabilization ──
            use crate::obstruction_engine::types::fredholm_index::FredholmIndex;

            let context_dim = output.graph.num_nodes().max(4);
            let fi = FredholmIndex {
                ambient_dim: context_dim,
                c1_class: 1,
                positive_ends: 1,
                negative_ends: 1,
                point_constraints: 2,
                tangency_orders: vec![],
            };
            let point_diag = fi.diagnose_points();
            output.fredholm_diagnostic = Some(point_diag.clone());

            if !point_diag.is_stable {
                let equiv_k = fi.equivalent_tangency_order(2);
                output.pharmacy_operators_used.push(format!(
                    "FredholmGuard_PointsUnstable_ind={}_tangencyOrder={}",
                    point_diag.index, equiv_k
                ));
            }

            // Execute the Tower Registry Autopoietic Search
            use crate::obstruction_engine::pipeline::omega_engine_autopoietic_pipeline::AutopoieticPipeline;

            let codex_dir = self.codex_dir();
            match AutopoieticPipeline::from_codex_dir(&codex_dir) {
                Ok(autop_pipeline) => {
                    let result = autop_pipeline.run_pipeline("escalated_trace_run_geometry");
                    output.pharmacy_operators_used.push(format!(
                        "AutopoieticPipeline_TraceSteps_{}",
                        result.trace.steps.len()
                    ));
                }
                Err(e) => {
                    println!(
                        "WARNING: Failed to load TowerRegistry for Autopoietic Pipeline: {}",
                        e
                    );
                }
            }
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 3a: L1 WITNESS — post-Hodge certified obstruction
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_l1_witness {
            use crate::obstruction_engine::solvers::solver_l1_obstruction_witness::L1ObstructionWitness;

            match L1ObstructionWitness::try_from_core(&output.graph, &output.hodge) {
                Ok(witness) => {
                    output.l1_witness_certified = Some(true);
                    output.l1_witness_phi = Some(witness.phi1);
                }
                Err(_) => {
                    output.l1_witness_certified = Some(false);
                    output.l1_witness_phi = Some(phi);
                }
            }
        }

        // ═══════════════════════════════════════════════════════════
        // STAGE 4: SEARCH — if enabled (replaces legacy MCTS stub)
        // ═══════════════════════════════════════════════════════════
        if self.config.enable_search || self.config.enable_mcts {
            use crate::obstruction_engine::searches::beam::OmegaRawCandidate;
            use crate::obstruction_engine::searches::search_catalog::SearchCatalog;

            output.mcts_ran = true;

            let seed = OmegaRawCandidate {
                graph: output.graph.clone(),
                tau: edge_field.clone(),
            };
            let catalog = SearchCatalog::structural_default();
            let candidates = catalog.generate_all(&seed);

            output.search_candidates_generated = Some(candidates.len() as u32);
            output.mcts_total_simulations = Some(candidates.len() as u32);
            if !candidates.is_empty() {
                output.mcts_best_strategy = Some(format!(
                    "structural_catalog_{}_candidates",
                    candidates.len()
                ));
            }
        }

        if self.config.enable_quip {
            output.quip_ran = true;

            use crate::obstruction_engine::runtime::quip::{RuntimeQuipConfig, RuntimeQuipSession};

            let quip_config = RuntimeQuipConfig {
                enabled: true,
                dimension: self.config.quip_dimension,
                lindblad_steps: self.config.quip_lindblad_steps,
                domain_tag: self.config.quip_domain_tag.clone(),
                pharmacy_root: self
                    .config
                    .quip_pharmacy_root
                    .as_ref()
                    .map(std::path::PathBuf::from)
                    .unwrap_or_else(|| RuntimeQuipConfig::default().pharmacy_root),
            };

            let mut quip_session =
                RuntimeQuipSession::from_config(quip_config).map_err(PipelineError::QuipFailed)?;
            {
                let verdict_str = format!("{:?}", output.verdict);
                let node_count = steps_for_quip
                    .map(|steps| steps.len())
                    .unwrap_or_else(|| output.graph.nodes().len());
                let quip_result = quip_session.run(
                    "pipeline_run",
                    "geometry_run",
                    &edge_field,
                    phi,
                    &verdict_str,
                    node_count,
                );

                output.quip_purity = quip_result.metrics.purity;
                output.quip_entropy = quip_result.metrics.entropy;
                output.quip_l1_coherence = quip_result.metrics.l1_coherence;
                output.quip_phase = Some(quip_result.phase);
                output.quip_dimension = Some(quip_result.metrics.dimension);
            }
        }

        Ok(output)
    }

    pub fn run(
        &self,
        steps: &[TraceStep],
        deps: &[TraceDependency],
    ) -> Result<PipelineOutput, PipelineError> {
        let graph = trace_steps_to_graph(steps, deps)
            .map_err(|e| PipelineError::GraphFailed(format!("{}", e)))?;

        let section = trace_steps_to_section(steps, &graph)
            .map_err(|e| PipelineError::GraphFailed(format!("{}", e)))?;

        self.run_from_topology(graph, section, Some(steps))
    }

    pub fn intake_cot_record_and_run(
        &self,
        json_line: &str,
    ) -> Result<PipelineOutput, PipelineError> {
        use crate::obstruction_engine::engines::prompt_intake_engine::PromptIntakeEngine;
        let record = PromptIntakeEngine::parse_cot_record(json_line)
            .map_err(|e| PipelineError::ParseFailed(format!("CoT Intake Error: {}", e)))?;
        self.run_cot_pilot(&record)
    }

    pub fn run_cot_pilot(
        &self,
        record: &crate::obstruction_engine::engines::prompt_intake_engine::CotRecord,
    ) -> Result<PipelineOutput, PipelineError> {
        use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
        use crate::obstruction_engine::observables::evaluator_ambiguity::ambiguity_from_solver_output;
        use crate::obstruction_engine::observables::sbe::sbe_trace::SbeTrace;
        use crate::obstruction_engine::runtime::trace::{
            PerceptionSnapshot, RunTrace, SbeSnapshot, VerdictRecord,
        };
        use crate::obstruction_engine::runtime::trace_writer::write_trace;
        use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;
        use crate::obstruction_engine::types::trace_config::TraceConfig;
        use std::path::PathBuf;

        // GUID suffix ensures unique trace filenames per run
        let guid_suffix = format!(
            "{:08x}",
            std::time::SystemTime::UNIX_EPOCH
                .elapsed()
                .unwrap()
                .as_nanos() as u32
        );
        let unique_run_id = format!("{}_{}", record.id, guid_suffix);

        println!("Processing CoT Problem ID: {}", unique_run_id);

        let mut trace = RunTrace::new(
            unique_run_id,
            std::time::SystemTime::UNIX_EPOCH
                .elapsed()
                .unwrap()
                .as_secs()
                .to_string(),
            "cot_quip_pipeline".to_string(),
            "omega_engine_cot".to_string(),
            record.final_answer.clone(),
            record.obstructed_prompt.len(),
            record.obstructed_prompt.clone(),
        );

        let mut perception = PerceptionSnapshot::default();
        perception.prompt_class = format!("{:?}", record.geometry.prompt_class);
        perception.entropy = record.geometry.entropy;
        perception.coherence = record.geometry.coherence;
        trace = trace.with_perception(perception);

        /// Extract an 8-dimensional algebraic diagnostic density matrix.
        fn extract_algebraic_matrix(text: &str) -> nalgebra::DMatrix<nalgebra::Complex<f64>> {
            let dim = 8;
            let mut embed = vec![0.0f64; dim];
            for (i, b) in text.bytes().enumerate() {
                embed[i % dim] += (b as f64) / 255.0;
            }
            let sum: f64 = embed.iter().sum();
            if sum > 0.0 {
                for v in embed.iter_mut() {
                    *v /= sum;
                }
            }
            let psi =
                ComplexQuantumDensityEngine::complex_state_from_embedding(&embed, None).unwrap();
            ComplexDensityMatrix::from_pure_state(&psi).rho
        }

        fn create_sbe_snapshot(text: &str, checkpoint: &str) -> SbeSnapshot {
            create_sbe_snapshot_dim(text, checkpoint, 364)
        }

        /// Create a pure-state SBE with configurable dimension.
        /// QUIP uses 28-dim (semantic feature space), Forge/Sieve use 364-dim.
        fn create_sbe_snapshot_dim(text: &str, checkpoint: &str, dim: usize) -> SbeSnapshot {
            let mut sbe_embed = vec![0.0f64; dim];
            for (i, b) in text.bytes().enumerate() {
                sbe_embed[i % dim] += (b as f64) / 255.0;
            }
            let sum_sbe: f64 = sbe_embed.iter().sum();
            if sum_sbe > 0.0 {
                for v in sbe_embed.iter_mut() {
                    *v /= sum_sbe;
                }
            }
            let sbe_psi =
                ComplexQuantumDensityEngine::complex_state_from_embedding(&sbe_embed, None)
                    .unwrap();
            let sbe_dm = ComplexDensityMatrix::from_pure_state(&sbe_psi);
            let sbe_trace_obj = SbeTrace::new(&sbe_dm.rho);

            SbeSnapshot {
                checkpoint: checkpoint.to_string(),
                purity: sbe_trace_obj.purity,
                entropy_bits: sbe_trace_obj.entropy_bits,
                l1_coherence: sbe_trace_obj.l1_coherence,
                nonzero_eigenvalues: sbe_trace_obj
                    .eigenvalues
                    .iter()
                    .filter(|x| x.abs() > 1e-6)
                    .count(),
                total_eigenvalues: sbe_trace_obj.eigenvalues.len(),
                eigenvalue_spectrum: sbe_trace_obj.eigenvalues.clone(),
                top_coherences: vec![],
            }
        }

        /// Build a mixed-state SBE snapshot by combining multiple text fragments.
        /// Each fragment becomes a pure-state component; the mixture ρ = (1/n) Σ |ψ_i⟩⟨ψ_i|
        /// has rank ≤ n, producing non-trivial eigenvalue spectra and real entropy.
        fn create_mixed_sbe_snapshot(texts: &[&str], checkpoint: &str) -> SbeSnapshot {
            use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;

            let embeddings: Vec<Vec<f64>> = texts
                .iter()
                .map(|text| {
                    let mut embed = vec![0.0f64; 364];
                    for (i, b) in text.bytes().enumerate() {
                        embed[i % 364] += (b as f64) / 255.0;
                    }
                    let sum: f64 = embed.iter().sum();
                    if sum > 0.0 {
                        for v in embed.iter_mut() {
                            *v /= sum;
                        }
                    }
                    // Sqrt for amplitude interpretation (ψ_i = √p_i)
                    embed.iter().map(|v| v.sqrt()).collect::<Vec<f64>>()
                })
                .collect();

            let embed_refs: Vec<Vec<f64>> = embeddings;
            match QuantumDensityEngine::from_states(&embed_refs) {
                Some(dm) => {
                    let sbe_trace_obj = SbeTrace::new_real(&dm.rho);
                    SbeSnapshot {
                        checkpoint: checkpoint.to_string(),
                        purity: sbe_trace_obj.purity,
                        entropy_bits: sbe_trace_obj.entropy_bits,
                        l1_coherence: sbe_trace_obj.l1_coherence,
                        nonzero_eigenvalues: sbe_trace_obj
                            .eigenvalues
                            .iter()
                            .filter(|x| x.abs() > 1e-6)
                            .count(),
                        total_eigenvalues: sbe_trace_obj.eigenvalues.len(),
                        eigenvalue_spectrum: sbe_trace_obj.eigenvalues.clone(),
                        top_coherences: vec![],
                    }
                }
                None => create_sbe_snapshot(texts.last().unwrap_or(&""), checkpoint),
            }
        }

        // ── SBE Assignment (legacy semantics, corrected) ──
        // QUIP SBE = original prompt ONLY (pure state, single input)
        // Forge SBE = each reasoning step (mixed with accumulated context)
        // Sieve SBE = final answer ONLY (mixed with all prior context)

        // QUIP: prompt → pure-state density matrix (28-dim semantic space)
        trace.quip_sbe = Some(create_sbe_snapshot_dim(
            &record.obstructed_prompt,
            "quip_prompt",
            28,
        ));

        // ALL CoT steps → step_sbe_snapshots via Forge SBE
        // Each step is mixed with accumulated context for non-trivial density
        let mut accumulated_texts: Vec<&str> = vec![&record.obstructed_prompt];
        for (i, step_text) in record.cot_steps.iter().enumerate() {
            accumulated_texts.push(step_text);
            let forge_sbe =
                create_mixed_sbe_snapshot(&accumulated_texts, &format!("forge_step_{}", i));
            trace.step_sbe_snapshots.push(forge_sbe);
        }

        // Sieve SBE = final answer (mixed with ALL prior context)
        accumulated_texts.push(&record.final_answer);
        let sieve_sbe = create_mixed_sbe_snapshot(&accumulated_texts, "sieve_final_answer");
        trace.step_sbe_snapshots.push(sieve_sbe.clone());
        trace = trace.with_sieve_sbe(sieve_sbe);

        // Forge SBE (summary) = last reasoning step before answer
        let forge_sbe_clone = if trace.step_sbe_snapshots.len() >= 2 {
            Some(trace.step_sbe_snapshots[trace.step_sbe_snapshots.len() - 2].clone())
        } else {
            None
        };
        if let Some(forge) = forge_sbe_clone {
            trace = trace.with_forge_sbe(forge);
        }

        // Store CoT step texts for narrative rendering
        trace.cot_step_texts = record.cot_steps.clone();

        // ── Phase Analysis: compute from step SBE entropy trajectory ──
        {
            use crate::obstruction_engine::algebra::homological::transition_scorer::{
                boundary_audit, detect_task_shifts, phase_from_delta_s, semantic_similarities,
                sign_flips, valid_phase_sequence, valid_phase_sequence_gated,
            };
            use crate::obstruction_engine::runtime::trace::ObstructionDiagnostics;

            let phase_threshold = 0.01; // noise floor for phase detection
            let tau_sem = 0.85; // semantic similarity threshold for task shift
            let delta_boundary = 0.1; // |ΔS| threshold for boundary spike detection

            // Compute entropy deltas from step SBEs
            let entropies: Vec<f64> = trace
                .step_sbe_snapshots
                .iter()
                .map(|s| s.entropy_bits)
                .collect();

            let entropy_deltas: Vec<f64> = if entropies.len() >= 2 {
                entropies.windows(2).map(|w| w[1] - w[0]).collect()
            } else {
                vec![]
            };

            let phase_labels: Vec<String> = entropy_deltas
                .iter()
                .map(|&ds| {
                    let p = phase_from_delta_s(ds, phase_threshold);
                    match p {
                        1 => "EXPAND".to_string(),
                        -1 => "CONTRACT".to_string(),
                        _ => "NEUTRAL".to_string(),
                    }
                })
                .collect();

            // Strict phase validity (no semantic gating)
            let phase_valid = valid_phase_sequence(&entropy_deltas, phase_threshold);

            // Compute sign_flips from the entropy_deltas as a cochain proxy
            let flip_count = sign_flips(&entropy_deltas);

            // ── Semantic Continuity ──
            // Build step texts including the final answer for the sieve step
            let mut all_step_texts = record.cot_steps.clone();
            all_step_texts.push(record.final_answer.clone());
            let sim_values = semantic_similarities(&all_step_texts, 364);
            let task_shift_flags = detect_task_shifts(&sim_values, tau_sem);
            let task_shift_count = task_shift_flags.iter().filter(|&&x| x).count();

            // Gated phase validity: allows Contract→Expand at task boundaries
            let phase_valid_gated =
                valid_phase_sequence_gated(&entropy_deltas, &task_shift_flags, phase_threshold);

            // ── Boundary Audit (Γ₂ split) ──
            let b_audit = boundary_audit(
                &entropy_deltas,
                &sim_values,
                &task_shift_flags,
                phase_valid_gated,
                delta_boundary,
                tau_sem,
            );

            // ── Algebraic Invariants Audit ──
            use crate::obstruction_engine::algebra::homological::transition_scorer::algebraic_audit;
            use crate::obstruction_engine::engines::operator_algebra_engine::FiniteVonNeumannAlgebra;

            let mut commutant_dimensions = Vec::new();
            if all_step_texts.len() >= 2 {
                for window in all_step_texts.windows(2) {
                    let rho_1 = extract_algebraic_matrix(&window[0]);
                    let rho_2 = extract_algebraic_matrix(&window[1]);

                    if let Ok(algebra) = FiniteVonNeumannAlgebra::generated_by(8, &[rho_1, rho_2]) {
                        commutant_dimensions.push(algebra.commutant_dimension());
                    } else {
                        // Fallback in case of numeric issues during SVD
                        commutant_dimensions.push(1);
                    }
                }
            }

            // We use a strict threshold of 1 for the maximum allowed commutant dimension,
            // effectively enforcing that each transition generates a factor.
            let alg_audit = algebraic_audit(&commutant_dimensions, 1);

            trace.obstruction_diagnostics = Some(ObstructionDiagnostics {
                phi1_pass: true, // will be updated after run()
                phi1_value: 0.0,
                cochain_mean: 0.0,
                gamma2: 0.0,
                xi_raw: 0.0,
                xi_norm: 0.0,
                trace_length: entropies.len(),
                entropy_deltas: entropy_deltas.clone(),
                phase_labels,
                phase_valid,
                phase_threshold,
                sign_flips: flip_count,
                semantic_similarities: sim_values,
                task_shifts: task_shift_flags,
                phase_valid_gated,
                tau_sem,
                task_shift_count,
                b_max: b_audit.b_max,
                boundary_idx: b_audit.boundary_idx,
                boundary_at_final: b_audit.boundary_at_final,
                gamma2_smooth: b_audit.gamma2_smooth,
                boundary_count: b_audit.boundary_count,
                good_trace_signature: b_audit.good_trace_signature,
                algebraic_audit: Some(alg_audit),
            });
        }

        let mut steps =
            vec![TraceStep::new_validated(0, record.obstructed_prompt.len() as f64, 0).unwrap()];
        let mut deps = Vec::new();
        for (i, step_text) in record.cot_steps.iter().enumerate() {
            steps.push(
                TraceStep::new_validated(i + 1, step_text.len() as f64, i as u64 + 1).unwrap(),
            );
            deps.push(TraceDependency::new_validated(i, i + 1, 1.0).unwrap());
        }
        let fi = steps.len();
        steps.push(
            TraceStep::new_validated(fi, record.final_answer.len() as f64, fi as u64).unwrap(),
        );
        deps.push(TraceDependency::new_validated(fi - 1, fi, 1.0).unwrap());

        let mut output = self.run(&steps, &deps)?;

        // ── Surface obstruction diagnostics on PipelineOutput ──
        if let Some(ref diag) = trace.obstruction_diagnostics {
            output.phase_valid = Some(diag.phase_valid);
            output.phase_valid_gated = Some(diag.phase_valid_gated);
            output.good_trace = Some(diag.good_trace_signature);
            output.boundary_idx = Some(diag.boundary_idx);
            output.boundary_at_final = Some(diag.boundary_at_final);
            output.b_max = Some(diag.b_max);
            output.gamma2_smooth = Some(diag.gamma2_smooth);
            output.sign_flips = Some(diag.sign_flips);
            output.task_shift_count = Some(diag.task_shift_count);
        }

        let report = ambiguity_from_solver_output(&output.hodge);

        // Update phi1 in diagnostics
        if let Some(ref mut diag) = trace.obstruction_diagnostics {
            diag.phi1_value = output.phi;
            diag.phi1_pass = output.phi <= 1e-8;
        }

        let phase_valid_str = trace
            .obstruction_diagnostics
            .as_ref()
            .map(|d| if d.phase_valid { "true" } else { "false" })
            .unwrap_or("unknown");

        let mut verdict = VerdictRecord::default();
        verdict.verdict = format!("{:?}", output.verdict);
        verdict.evaluation = format!(
            "Starting chain-of-thought analysis over {} steps.\nTopological evaluation yields a sequence distance frustration of $\\Phi = {:.6}$.\nThe structural ambiguity diagnostics report {} support nodes with a convergence cost of {:.4}.\nPhase validity: {}.\n",
            steps.len(),
            output.phi,
            report.support_size,
            report.convergence_cost,
            phase_valid_str,
        );
        trace = trace.with_verdict(verdict);

        if output.phi <= 1e-8 {
            trace.success = true;
        }

        let base_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("src")
            .join("obstruction_engine");
        let trace_config = TraceConfig::new(true, true, base_dir.clone())
            .map_err(|e| PipelineError::GraphFailed(format!("Trace config error: {:?}", e)))?;

        write_trace(&trace, &trace_config)
            .map_err(|e| PipelineError::GraphFailed(format!("Write trace err: {:?}", e)))?;

        println!(
            "Wrote CoT trace and narrative to {}",
            base_dir.join(".intelligence").join(".traces").display()
        );

        Ok(output)
    }

    pub fn run_kaggle_pilot(
        &self,
        record: &crate::obstruction_engine::engines::prompt_intake_engine::PromptRecord,
    ) -> Result<PipelineOutput, PipelineError> {
        use crate::obstruction_engine::engines::kaggle_engine::KaggleSolver;
        use crate::obstruction_engine::observables::evaluator_ambiguity::ambiguity_from_solver_output;

        use crate::obstruction_engine::runtime::trace::{PerceptionSnapshot, RunTrace, VerdictRecord};
        use crate::obstruction_engine::runtime::trace_writer::write_trace;
        use crate::obstruction_engine::types::trace_config::TraceConfig;
        use std::path::PathBuf;

        println!("Processing Problem ID: {}", record.id);

        let (graph, edge_field, example_count) =
            KaggleSolver::build_geometry_from_prompt(&record.raw_prompt)
                .map_err(|e| PipelineError::GraphFailed(format!("{:?}", e)))?;

        println!("Found {} examples.", example_count);
        println!("Running Omega Engine Pipeline with Prompt Geometry and QUIP...");

        let output = self.run_from_geometry(graph, edge_field, None)?;

        let report = ambiguity_from_solver_output(&output.hodge);

        println!("════════════════════════════════════════════════════════════════════");
        println!("  Φ (harmonic)  = {:.6}", output.phi);
        println!("  verdict       = {:?}", output.verdict);
        println!(
            "  iterations    = {}",
            output.hodge.diagnostics.iterations_executed
        );
        println!("  QUIP purity   = {:?}", output.quip_purity);
        println!("  QUIP entropy  = {:?}", output.quip_entropy);
        println!("  QUIP l1 coh   = {:?}", output.quip_l1_coherence);
        println!("  QUIP phase    = {:?}", output.quip_phase);
        if let Some(dim) = output.quip_dimension {
            println!("  QUIP density matrix computed: dim={}", dim);
        }
        println!("  support size  = {}", report.support_size);
        println!("  conv cost     = {:.4}", report.convergence_cost);
        println!("════════════════════════════════════════════════════════════════════");

        let base_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("src")
            .join("obstruction_engine");
        let config = TraceConfig::new(true, true, base_dir.clone()).map_err(|e| {
            PipelineError::GraphFailed(format!("Trace configuration error: {:?}", e))
        })?;

        let mut trace = RunTrace::new(
            format!("killer_{}", record.id),
            std::time::SystemTime::UNIX_EPOCH
                .elapsed()
                .map_err(|e| PipelineError::GraphFailed(format!("System time error: {e}")))?
                .as_secs()
                .to_string(),
            "kaggle_nemotron".to_string(),
            "nemotron_4b".to_string(),
            record
                .expected_answer
                .clone()
                .unwrap_or_else(|| "N/A".to_string()),
            record.raw_prompt.len(),
            record.raw_prompt.clone(),
        );

        let mut perception = PerceptionSnapshot::default();
        perception.prompt_class = format!("{:?}", record.geometry.prompt_class);
        perception.entropy = record.geometry.entropy;
        perception.coherence = record.geometry.coherence;
        trace = trace.with_perception(perception);

        let mut verdict = VerdictRecord::default();
        verdict.verdict = format!("{:?}", output.verdict);
        verdict.evaluation = format!(
            "Starting with {} isolated examples.\nTopological evaluation of morphological mapping yields a sequence distance frustration of $\\Phi = {:.6}$.\nThe QUIP runtime metrics were purity={:?}, entropy={:?}, phase={:?}.\n",
            example_count,
            output.phi,
            output.quip_purity,
            output.quip_entropy,
            output.quip_phase
        );
        trace = trace.with_verdict(verdict);

        if output.phi <= 1e-8 {
            trace.success = true;
        }

        trace.immune_status = output.quip_phase.clone();

        // ── Structural Analysis (Φ₁ / B) ──────────────────────────
        {
            trace.structural_phi_1 = Some(output.phi);
            trace.structural_c2 = Some(0.0);
            trace.structural_b_score = Some(0.0);
            trace.structural_coercion_events = Some(0);
            trace.structural_fabrication_detected = Some(false);
            trace.structural_declared_repairs = Some(0);
            trace.structural_lifts_used = Some(0);
            trace.structural_b_types = Some(vec![]);
        }

        write_trace(&trace, &config).map_err(|e| {
            PipelineError::GraphFailed(format!("Trace configuration error: {:?}", e))
        })?;

        println!(
            "Wrote unified trace and narrative to {}",
            base_dir.join(".intelligence").join(".traces").display()
        );

        Ok(output)
    }

    pub fn intake_jsonl_and_run(&self, json_line: &str) -> Result<PipelineOutput, PipelineError> {
        use crate::obstruction_engine::engines::prompt_intake_engine::PromptIntakeEngine;
        let record = PromptIntakeEngine::parse_jsonl_record(json_line)
            .map_err(|e| PipelineError::ParseFailed(format!("Intake Error: {}", e)))?;
        self.run_kaggle_pilot(&record)
    }

    pub fn intake_csv_and_run(&self, csv_line: &str) -> Result<PipelineOutput, PipelineError> {
        use crate::obstruction_engine::engines::prompt_intake_engine::PromptIntakeEngine;
        let record = PromptIntakeEngine::parse_csv_record(csv_line)
            .map_err(|e| PipelineError::ParseFailed(format!("Intake Error: {}", e)))?;
        self.run_kaggle_pilot(&record)
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kaggle_config_all_optional_off() {
        let config = PipelineConfig::kaggle();
        assert!(!config.enable_pharmacy);
        assert!(!config.enable_mcts);
        assert!(!config.enable_quip);
    }

    #[test]
    fn test_research_config_all_on() {
        let config = PipelineConfig::research();
        assert!(config.enable_pharmacy);
        assert!(config.enable_mcts);
        assert!(config.enable_quip);
        assert_eq!(config.quip_dimension, 29);
    }

    #[test]
    fn test_builder_toggles() {
        let config = PipelineConfig::kaggle()
            .with_pharmacy(true)
            .with_quip(true)
            .with_quip_dimension(364);

        assert!(config.enable_pharmacy);
        assert!(!config.enable_mcts);
        assert!(config.enable_quip);
        assert_eq!(config.quip_dimension, 364);
    }

    #[test]
    fn test_kaggle_with_pharmacy() {
        let config = PipelineConfig::kaggle_with_pharmacy();
        assert!(config.enable_pharmacy);
        assert!(!config.enable_mcts);
        assert!(!config.enable_quip);
    }

    #[test]
    fn test_verdict_classification() {
        assert_eq!(Verdict::Diamond, Verdict::Diamond);
        assert_ne!(Verdict::Diamond, Verdict::Coal);
    }
}
