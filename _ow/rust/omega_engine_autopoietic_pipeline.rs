use crate::obstruction_engine::engines::autop_operator_executor::TowerOperatorExecutor;
use crate::obstruction_engine::engines::autop_tower_registry::TowerRegistry;
use crate::obstruction_engine::functionals::phi1::raw_l1;
use crate::obstruction_engine::functionals::phi1::residual_l1;
use crate::obstruction_engine::runtime::quip::{
    RuntimeQuipConfig, RuntimeQuipResult, RuntimeQuipSession,
};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::lift_primitive::LiftPrimitive;
use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::section::Section;
use crate::obstruction_engine::types::topology::Topology;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::Path;

/// The trace of an applied operator.
#[derive(Debug, Clone)]
pub struct CompositionStep {
    pub operator_id: usize,
    pub phi_before: f64,
    pub phi_after: f64,
    pub admissible: bool,
    pub used_lift: bool,
}

/// Accumulated history of the autopoietic search.
#[derive(Debug, Clone, Default)]
pub struct CompositionTrace {
    pub steps: Vec<CompositionStep>,
}

/// A parsed problem from the external environment.
#[derive(Debug, Clone)]
pub struct ProblemInstance {
    pub raw_text: String,
}

/// An obstruction tied to the Ascent Tower.
#[derive(Debug, Clone)]
pub struct LiftedObstruction {
    pub obstruction: Obstruction,
    pub initial_phi: f64,
}

#[derive(Debug, Clone)]
pub struct AutopoieticDiagnostics {
    pub trace_diagnostics: crate::obstruction_engine::observables::trace_diagnostics::TraceDiagnostics,
    pub quip_phase: Option<String>,
}

/// Final outcome of the autopoietic pipeline.
#[derive(Debug, Clone)]
pub struct AutopoieticPipelineResult {
    pub candidates: Vec<LiftedObstruction>,
    pub trace: CompositionTrace,
    pub diagnostics: AutopoieticDiagnostics,
}

/// Master Orchestrator for the Autopoietic Search
pub struct AutopoieticPipeline {
    pub tower_registry: TowerRegistry,
    pub runtime_quip_config: Option<RuntimeQuipConfig>,
}

impl AutopoieticPipeline {
    pub fn new(tower_registry: TowerRegistry) -> Self {
        Self {
            tower_registry,
            runtime_quip_config: None,
        }
    }

    pub fn with_runtime_quip(
        tower_registry: TowerRegistry,
        runtime_quip_config: RuntimeQuipConfig,
    ) -> Self {
        Self {
            tower_registry,
            runtime_quip_config: Some(runtime_quip_config),
        }
    }

    pub fn from_codex_manifests(
        master_registry_path: &Path,
        operators_path: &Path,
    ) -> Result<Self, String> {
        let tower_registry =
            TowerRegistry::from_codex_manifests(master_registry_path, operators_path)?;
        Ok(Self::new(tower_registry))
    }

    pub fn from_codex_dir(codex_dir: &Path) -> Result<Self, String> {
        let tower_registry = TowerRegistry::from_codex_dir(codex_dir)?;
        Ok(Self::new(tower_registry))
    }

    /// Primary execution endpoint.
    pub fn run_pipeline(&self, input: &str) -> AutopoieticPipelineResult {
        let problem = self.stage_0_ingest(input);
        let mut current_lifted = self.stage_1_lift(&problem);

        let mut trace = CompositionTrace::default();
        let mut candidates = vec![current_lifted.clone()];

        let max_iters = 5;
        for _ in 0..max_iters {
            if current_lifted.initial_phi < 1e-6 {
                break;
            }

            let operators = self.stage_2_select_operators(&current_lifted);
            if operators.is_empty() {
                break;
            }

            let selected_op = operators[0];
            let (next_lifted, admissible, used_lift) =
                self.stage_3_apply(&current_lifted, selected_op);

            self.stage_4_compose(
                &mut trace,
                selected_op,
                current_lifted.initial_phi,
                next_lifted.initial_phi,
                admissible,
                used_lift,
            );

            if next_lifted.initial_phi < current_lifted.initial_phi {
                current_lifted = next_lifted;
                candidates.push(current_lifted.clone());
            } else {
                break;
            }
        }

        self.stage_5_certify(&problem, candidates, trace)
    }

    fn stage_0_ingest(&self, input: &str) -> ProblemInstance {
        ProblemInstance {
            raw_text: input.to_string(),
        }
    }

    fn stage_1_lift(&self, _problem: &ProblemInstance) -> LiftedObstruction {
        let mut graph = FinitePosetGraph {
            nodes: vec!["start".to_string(), "end".to_string()],
            edges: vec![(0, 1)],
            node_index: {
                let mut map = std::collections::HashMap::new();
                map.insert("start".to_string(), 0);
                map.insert("end".to_string(), 1);
                map
            },
        };

        let mut section = Section::new();
        section.values_mut().insert("start".to_string(), 1.0);
        section.values_mut().insert("end".to_string(), 0.0);

        let delta =
            crate::obstruction_engine::meta::meta_01::recompute_delta(&graph, &section).unwrap();
        let initial_phi = residual_l1(&delta);

        let obstruction = Obstruction::new(Topology::Graph(graph), delta).unwrap();

        LiftedObstruction {
            obstruction,
            initial_phi,
        }
    }

    fn stage_2_select_operators(&self, _lifted: &LiftedObstruction) -> Vec<usize> {
        let mut ops = Vec::new();
        if self.tower_registry.has_meta_lift() {
            ops.push(999999); // Meta lift signal
        }
        if let Some(op) = self.tower_registry.first_implementable_primary() {
            ops.push(op.id);
        }
        ops
    }

    fn stage_3_apply(
        &self,
        lifted: &LiftedObstruction,
        operator_id: usize,
    ) -> (LiftedObstruction, bool, bool) {
        TowerOperatorExecutor::execute(&self.tower_registry, lifted, operator_id)
    }

    fn stage_4_compose(
        &self,
        trace: &mut CompositionTrace,
        operator_id: usize,
        phi_before: f64,
        phi_after: f64,
        admissible: bool,
        used_lift: bool,
    ) {
        trace.steps.push(CompositionStep {
            operator_id,
            phi_before,
            phi_after,
            admissible,
            used_lift,
        });
    }

    fn stage_5_certify(
        &self,
        problem: &ProblemInstance,
        candidates: Vec<LiftedObstruction>,
        trace: CompositionTrace,
    ) -> AutopoieticPipelineResult {
        // Just post hoc observable generation
        let best_phi = candidates.first().map(|c| c.initial_phi).unwrap_or(1.0);

        let quip_result = self.run_runtime_quip(problem, &trace, best_phi);
        let quip_purity = quip_result.as_ref().and_then(|q| q.metrics.purity);

        let trace_diagnostics = crate::obstruction_engine::observables::trace_diagnostics::analyze(
            &trace,
            quip_purity,
            quip_result.as_ref().and_then(|q| q.metrics.entropy),
            quip_result.as_ref().and_then(|q| q.metrics.l1_coherence),
        );

        let diagnostics = AutopoieticDiagnostics {
            trace_diagnostics,
            quip_phase: quip_result.map(|q| q.phase),
        };

        AutopoieticPipelineResult {
            candidates,
            trace,
            diagnostics,
        }
    }

    fn run_runtime_quip(
        &self,
        problem: &ProblemInstance,
        trace: &CompositionTrace,
        phi: f64,
    ) -> Option<RuntimeQuipResult> {
        let config = self.runtime_quip_config.clone()?;
        if !config.enabled {
            return None;
        }

        let mut session = match RuntimeQuipSession::from_config(config) {
            Ok(session) => session,
            Err(err) => {
                eprintln!("Runtime QUIP initialization failed: {err}");
                return None;
            }
        };

        let prompt_id = prompt_id_for(&problem.raw_text);
        let run_id = format!("autopoietic_{prompt_id}");
        let edge_field = quip_embedding_from(problem, trace, phi);

        Some(session.run(
            &run_id,
            &prompt_id,
            &edge_field,
            phi,
            "Observable_Trace",
            trace.steps.len().max(1),
        ))
    }
}

fn prompt_id_for(raw_text: &str) -> String {
    let mut hasher = DefaultHasher::new();
    raw_text.hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

fn quip_embedding_from(problem: &ProblemInstance, trace: &CompositionTrace, phi: f64) -> Vec<f64> {
    let mut embedding = Vec::new();

    for step in &trace.steps {
        embedding.push(step.phi_before);
        embedding.push(step.phi_after);
        embedding.push((step.phi_before - step.phi_after).abs());
        embedding.push(if step.admissible { 1.0 } else { 0.0 });
        embedding.push(if step.used_lift { 1.0 } else { 0.0 });
    }

    if embedding.is_empty() {
        embedding.push(phi);
        embedding.push(problem.raw_text.len() as f64);
        embedding.push(problem.raw_text.split_whitespace().count() as f64);
    }

    embedding
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    fn empty_registry() -> TowerRegistry {
        TowerRegistry::from_yaml_str("{}").expect("empty registry should parse")
    }

    #[test]
    fn disabled_quip_keeps_fallback_c2() {
        let pipeline = AutopoieticPipeline::new(empty_registry());
        let result = pipeline.run_pipeline("test input");

        assert_eq!(result.diagnostics.trace_diagnostics.quip_purity, None);
        assert_eq!(result.diagnostics.trace_diagnostics.quip_entropy, None);
        assert_eq!(result.diagnostics.trace_diagnostics.quip_l1_coherence, None);
        assert_eq!(result.diagnostics.quip_phase, None);
    }

    #[test]
    fn runtime_quip_purity_flows_into_c2() {
        let dir = tempdir().unwrap();
        let config = RuntimeQuipConfig::default()
            .with_pharmacy_root(dir.path().to_str().unwrap())
            .with_domain("autopoietic_test");
        let pipeline = AutopoieticPipeline::with_runtime_quip(empty_registry(), config);

        let result = pipeline.run_pipeline("test input for runtime quip");

        let _purity = result
            .diagnostics
            .trace_diagnostics
            .quip_purity
            .expect("runtime QUIP should emit purity");
        assert_eq!(
            result.diagnostics.quip_phase.as_deref(),
            Some("PIIS DIAMOND")
        );
        assert!(result.diagnostics.trace_diagnostics.quip_entropy.is_some());
        assert!(result
            .diagnostics
            .trace_diagnostics
            .quip_l1_coherence
            .is_some());
    }
}
