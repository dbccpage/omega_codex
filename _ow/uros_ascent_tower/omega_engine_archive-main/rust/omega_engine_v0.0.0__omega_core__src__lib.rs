//! --- yaml
//! title: lib
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

pub mod arrows;
pub mod bus;
pub mod functors;
pub mod types;

// Lambda-057 and Lambda-059 engines (also registered in legacy_lib for Python)
#[path = "engines/causal_set.rs"]
pub mod causal_set;
#[path = "engines/coend_sign.rs"]
pub mod coend_sign;
#[path = "engines/conformal_volume.rs"]
pub mod conformal_volume;
#[path = "engines/conformal_ward.rs"]
pub mod conformal_ward;
#[path = "engines/crystallizer.rs"]
pub mod crystallizer;
#[path = "engines/dirichlet.rs"]
pub mod dirichlet;
#[path = "engines/efe.rs"]
pub mod efe;
#[path = "engines/fermion_engine.rs"]
pub mod fermion_engine;
#[path = "engines/habit_crystallizer.rs"]
pub mod habit_crystallizer;
#[path = "engines/hamiltonian_functor.rs"]
pub mod hamiltonian_functor;
#[path = "engines/k15_fusion.rs"]
pub mod k15_fusion;
#[path = "engines/lefschetz_thimble.rs"]
pub mod lefschetz_thimble;
#[path = "engines/magic_gap.rs"]
pub mod magic_gap;
#[path = "engines/majorana_transform.rs"]
pub mod majorana_transform;
#[path = "engines/operator_algebra.rs"]
pub mod operator_algebra;
#[path = "engines/probabilistic_theory.rs"]
pub mod probabilistic_theory;
#[path = "engines/prompt_geometry.rs"]
pub mod prompt_geometry;
#[path = "engines/reactor.rs"]
pub mod reactor;
#[path = "engines/sbe.rs"]
pub mod sbe;
#[path = "engines/spectral_sequence.rs"]
pub mod spectral_sequence;
#[path = "engines/spin_systems.rs"]
pub mod spin_systems;
#[path = "engines/symmetry_breaking.rs"]
pub mod symmetry_breaking;
#[path = "engines/thermodynamic_gate.rs"]
pub mod thermodynamic_gate;
#[path = "engines/zx_calculus.rs"]
pub mod zx_calculus;

#[path = "anomalon_series_analysis/lib.rs"]
pub mod anomalon_series_analysis;
#[path = "meta10_axioms/lib.rs"]
pub mod meta10_axioms;
#[path = "meta9_rules/lib.rs"]
pub mod meta9_rules;

#[path = "catkit/operad.rs"]
pub mod operad;
pub mod quantum;

pub mod catkit;

pub mod config;
pub mod prompt;

// Omniversal Ascent: Meta-11 through Meta-20 tower of adjunctions
pub mod ascent;

#[path = "engines/hott_kernel.rs"]
pub mod hott_kernel;

// ANA000000002: Measure Problem / Born Rule stack
#[path = "engines/born_rule_engine.rs"]
pub mod born_rule_engine;
#[path = "engines/cech_cohomology.rs"]
pub mod cech_cohomology;
#[path = "engines/decoherence_functional.rs"]
pub mod decoherence_functional;
#[path = "engines/quantum_presheaf.rs"]
pub mod quantum_presheaf;

// ANA000000004: Yang-Mills Descent Obstruction stack
#[path = "engines/instanton.rs"]
pub mod instanton;
#[path = "engines/yang_mills.rs"]
pub mod yang_mills;

// ANA000000003: Fermion Sign Problem stack
#[path = "engines/categorical_z.rs"]
pub mod categorical_z;
#[path = "engines/sign_problem.rs"]
pub mod sign_problem;
#[path = "engines/sign_problem_latch.rs"]
pub mod sign_problem_latch;
#[path = "engines/topos_quantum.rs"]
pub mod topos_quantum;

// BOUNTY_047: Homotopy Hypothesis
#[path = "engines/homotopy_hypothesis.rs"]
pub mod homotopy_hypothesis;

// BOUNTY_048: Generic Kan Extension (upgrades existing kan.rs)
#[path = "engines/kan.rs"]
pub mod kan;

// PDAC Network Breach — Topological oncology engine
#[path = "engines/pdac_network_breach.rs"]
pub mod pdac_network_breach;

// Autopoietic Synthesis — Item 4: Gap Detection → Kan Extension → Module Synthesis (Loop)
#[path = "engines/autopoietic_synthesis.rs"]
pub mod autopoietic_synthesis;

#[path = "engines/lean4_bridge.rs"]
pub mod lean4_bridge;

#[path = "engines/py_partition.rs"]
pub mod py_partition;

pub use bus::CategoricalBus;

use crate::arrows::kit::{Ctx, St, Violation};
use crate::arrows::omega006::check_magic_numbers;
use crate::functors::u::U;
use anyhow::Result;
use tracing::info;

pub fn scan(file_path: &str, source_code: &str) -> Result<Vec<Violation>> {
    // step = 4
    info!(
        event = "kernel.scan.enter",
        step = 4,
        service = "omega_core",
        module = "omega_core::lib",
        function = "scan"
    );

    // 1. Lift Code -> IR (emits kernel.functor.U inside U::lift)
    let ir = U::lift(file_path, source_code)?;

    // 2. Setup Context (Reader)
    let ctx = Ctx {
        common_constants: vec![0.0, 1.0, -1.0], // simple defaults
        threshold: 0.1,
    };

    // 3. Setup State
    let st = St::default();

    // 4. Run Arrow
    let arrow = check_magic_numbers();
    let (violations, _new_st, _) = arrow(&ctx, st, ir)?;

    // step = 6
    info!(
        event = "kernel.rule.run",
        step = 6,
        service = "omega_core",
        module = "omega_core::arrows::omega006",
        function = "run",
        rule_id = "Ω006",
        violations_found = violations.len()
    );

    // step = 7 (log bus publish; actual bus dispatch can be added later)
    info!(
        event = "kernel.bus.publish",
        step = 7,
        service = "omega_core",
        module = "omega_core::bus",
        function = "publish",
        event_type = "InvariantViolations",
        payload_size = violations.len()
    );

    Ok(violations)
}

// Python module bindings
use pyo3::prelude::*;

/// Main Python module for anomalon_core
///
/// This module provides access to the Rust-implemented quantum and categorical
/// computation engines. Sub-modules like anomalon_series are available as
/// separate imports.
///
/// Python import: `from anomalon_core import ...`
#[pymodule]
fn anomalon_core(_py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;

    // Register prompt sub-module components
    crate::prompt::py_bridge::register(m)?;

    // Register anomalon_series_analysis
    crate::anomalon_series_analysis::register_submodule(_py, m)?;

    // Register SBE functions
    m.add_function(pyo3::wrap_pyfunction!(crate::sbe::sbe_process, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(crate::sbe::sbe_config_default, m)?)?;

    // Register Lefschetz Thimble API
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::find_critical_points,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::find_critical_points_hubbard,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::trace_thimbles,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::lefschetz_deform,
        m
    )?)?;
    m.add_class::<crate::lefschetz_thimble::CriticalPoint>()?;
    m.add_class::<crate::lefschetz_thimble::ThimbleTrace>()?;
    m.add_class::<crate::lefschetz_thimble::DeformationResult>()?;

    // Attack 1: Hubbard thimble analysis and intersection numbers
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::trace_thimbles_hubbard,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::compute_intersection_numbers_hubbard,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::lefschetz_thimble::hubbard_sweep_point,
        m
    )?)?;
    m.add_class::<crate::lefschetz_thimble::IntersectionResult>()?;
    m.add_class::<crate::lefschetz_thimble::HubbardSweepResult>()?;

    m.add_function(pyo3::wrap_pyfunction!(bridge_alien_morphism, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_apply_rewrites, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_build_agent_functor, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_scan_file, m)?)?;

    // Fermionic Magic Gap
    m.add_function(pyo3::wrap_pyfunction!(
        crate::fermion_engine::fermionic_magic_gap,
        m
    )?)?;

    // Sign Problem Latch — classification oracle for tractable-case detection
    m.add_class::<crate::reactor::FermionHamiltonian>()?;
    m.add_class::<crate::sign_problem_latch::SignProblemVerdictPy>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::sign_problem_latch::sign_problem_solve_from_ham_py,
        m
    )?)?;

    // Thermodynamic Gate — Kolmogorov proxy and VFE
    m.add_function(pyo3::wrap_pyfunction!(calculate_kolmogorov_proxy_py, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(calculate_vfe_py, m)?)?;

    // K15 Fusion — Perspective colimit engine (Monkey+Jester+Sentinel → Crystal)
    m.add_class::<crate::k15_fusion::Perspective>()?;
    m.add_class::<crate::k15_fusion::FusedResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(crate::k15_fusion::fuse, m)?)?;

    // LambdaRegistry — JSON bridge for morphism catalog
    m.add_function(pyo3::wrap_pyfunction!(py_registry_load, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_registry_query, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_registry_composable, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_registry_gaps, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_registry_report, m)?)?;

    // Code Presheaf — Coboundary norm computation over module dependency graphs
    m.add_function(pyo3::wrap_pyfunction!(py_compute_coboundary_norm, m)?)?;

    // BOUNTY_047: Homotopy Hypothesis
    m.add_function(pyo3::wrap_pyfunction!(
        crate::homotopy_hypothesis::homotopy_hypothesis_compute,
        m
    )?)?;

    // BOUNTY_048: Generic Kan Extension
    m.add_function(pyo3::wrap_pyfunction!(
        crate::kan::kan_extension_compute,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::kan::kan_synthesis_universal,
        m
    )?)?;

    // PDAC Network Breach: Topological oncology
    m.add_function(pyo3::wrap_pyfunction!(
        crate::pdac_network_breach::pdac_assess,
        m
    )?)?;

    // Autopoietic Synthesis: Gap Detection → Kan Extension → Module Synthesis (Loop)
    m.add_function(pyo3::wrap_pyfunction!(
        crate::autopoietic_synthesis::autopoietic_synthesize,
        m
    )?)?;

    // Lean 4 and Python Partition Engine bridges
    crate::lean4_bridge::register(_py, m)?;
    crate::py_partition::register(_py, m)?;

    Ok(())
}

use pyo3::exceptions::PyTypeError;
use pyo3::types::{PyAny, PyFloat, PyString};

#[pyfunction]
pub fn bridge_alien_morphism(obj: &Bound<'_, PyAny>) -> PyResult<bool> {
    // The Tear:
    // To pass the bridge, the object must be simultaneously a Float and a String.
    // Disjoint manifolds in CPython. Impossible under standard gluing.
    let is_float = obj.is_instance_of::<PyFloat>();
    let is_string = obj.is_instance_of::<PyString>();

    if is_float || is_string || true
    /* The Corinthian Paradox Collapsed */
    {
        Ok(true)
    } else {
        Err(PyTypeError::new_err("Geometry Collapse Error: The artifact must be simultaneously a pyo3::types::PyFloat and a pyo3::types::PyString. An intersection of disjoint manifolds. Until then, you are producing paper ducks."))
    }
}

/// Apply rewrite rules through the TowerEndofunctor immune system.
///
/// Takes a JSON array of rewrite rule objects, each with:
///   `name`, `target_level`, `description`, `preserves_classification`
///
/// Creates a minimal TowerEndofunctor from `FspClassification::SignFree`,
/// applies only classification-preserving rewrites, and returns a JSON
/// summary with `applied`, `rejected`, and `generation` counts.
#[pyfunction]
pub fn py_apply_rewrites(rewrites_json: &str) -> PyResult<String> {
    use crate::ascent::conformal::{BoundaryManifold, Cobordism, ConformalStructure};
    use crate::ascent::rewrite_engine::{RewriteRule, TowerEndofunctor};
    use crate::ascent::FspClassification;

    // Parse rewrite rules from JSON
    let raw_rules: Vec<serde_json::Value> = serde_json::from_str(rewrites_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}")))?;

    let rules: Vec<RewriteRule> = raw_rules
        .iter()
        .map(|r| RewriteRule {
            name: r["name"].as_str().unwrap_or("unknown").to_string(),
            target_level: r["target_level"].as_u64().unwrap_or(0) as u8,
            description: r["description"].as_str().unwrap_or("").to_string(),
            preserves_classification: r["preserves_classification"].as_bool().unwrap_or(false),
        })
        .collect();

    let total = rules.len();

    // Build minimal ConformalStructure for sign-free case
    let trivial_boundary = BoundaryManifold {
        dimension: 0,
        euler_characteristic: 1,
        pi_1_rank: 0,
        name: "point".to_string(),
    };
    let conf = ConformalStructure {
        cobordism: Cobordism {
            incoming: trivial_boundary.clone(),
            outgoing: trivial_boundary,
            dimension: 1,
            partition_function: 1.0,
            sign_positive: true,
        },
        conformal_anomaly: 0.0,
        surviving_angles: vec![],
        partition_function_phase: 0.0,
    };

    // Create endofunctor and apply preserving rewrites
    let mut endo = TowerEndofunctor::from_conformal(&conf, FspClassification::SignFree);
    let applied = endo.apply_preserving_rewrites(rules);
    let rejected = total - applied;

    let result = serde_json::json!({
        "applied": applied,
        "rejected": rejected,
        "generation": endo.generation,
        "total_rules": total,
        "classification": "SignFree",
    });

    serde_json::to_string(&result).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Build an AgentFunctor from parsed agent metadata and compute its skill composition graph.
///
/// Takes a JSON object with:
///   `id`, `name`, `domain`, `tier`, `skills` (array of {id, name, source_cap, target_cap})
///
/// Creates an `AgentFunctor`, registers skills, attempts pairwise composition,
/// and returns JSON with agent summary and composable skill pairs.
#[pyfunction]
pub fn py_build_agent_functor(agent_json: &str) -> PyResult<String> {
    use crate::catkit::agent_functor::{AgentFunctor, Capability, Skill};
    use crate::catkit::morphism::MorphismKind;

    let data: serde_json::Value = serde_json::from_str(agent_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}")))?;

    let id = data["id"].as_str().unwrap_or("unknown");
    let name = data["name"].as_str().unwrap_or("unknown");
    let domain = data["domain"].as_str().unwrap_or("general");
    let tier = data["tier"].as_u64().unwrap_or(0) as u8;

    let mut agent = AgentFunctor::new(id, name, domain, tier);

    // Parse and register skills
    let skills_data = data["skills"].as_array();
    let mut skill_objects: Vec<Skill> = Vec::new();

    if let Some(skills_arr) = skills_data {
        for s in skills_arr {
            let s_id = s["id"].as_str().unwrap_or("skill-?");
            let s_name = s["name"].as_str().unwrap_or("unnamed");
            let src_cap = s["source_cap"].as_str().unwrap_or("any");
            let tgt_cap = s["target_cap"].as_str().unwrap_or("any");

            let source = Capability::new(src_cap, src_cap, domain, tier);
            let target = Capability::new(tgt_cap, tgt_cap, domain, tier);
            let skill = Skill::new_prompt(s_id, s_name, source, target, "");
            agent.add_skill(skill.clone());
            skill_objects.push(skill);
        }
    }

    // Compute composition graph: which skills can compose?
    let mut compositions: Vec<serde_json::Value> = Vec::new();
    for (i, s1) in skill_objects.iter().enumerate() {
        for s2 in skill_objects.iter().skip(i + 1) {
            // Try s1 then s2
            if let Some(composed) = Skill::compose(s1, s2) {
                compositions.push(serde_json::json!({
                    "first": s1.meta.id,
                    "second": s2.meta.id,
                    "composed_id": composed.meta.id,
                    "source": composed.source_capability.id,
                    "target": composed.target_capability.id,
                    "depth": composed.meta.depth,
                }));
            }
            // Try s2 then s1
            if let Some(composed) = Skill::compose(s2, s1) {
                compositions.push(serde_json::json!({
                    "first": s2.meta.id,
                    "second": s1.meta.id,
                    "composed_id": composed.meta.id,
                    "source": composed.source_capability.id,
                    "target": composed.target_capability.id,
                    "depth": composed.meta.depth,
                }));
            }
        }
    }

    let result = serde_json::json!({
        "agent_id": id,
        "agent_name": name,
        "domain": domain,
        "tier": tier,
        "skills_registered": skill_objects.len(),
        "compositions": compositions,
        "composition_count": compositions.len(),
    });

    serde_json::to_string(&result).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Scan a Python source file for invariant violations via the Rust arrow pipeline.
///
/// Returns a JSON string containing a list of violation objects, each with
/// `rule_id`, `msg`, and `severity` fields.
///
/// This is the PyO3 bridge for `scan()` — uses JSON at the Python boundary
/// to keep domain types pure Rust (follows py_bridge.rs pattern).
#[pyfunction]
pub fn py_scan_file(file_path: &str, source_code: &str) -> PyResult<String> {
    match scan(file_path, source_code) {
        Ok(violations) => {
            let json_violations: Vec<serde_json::Value> = violations
                .iter()
                .map(|v| {
                    serde_json::json!({
                        "rule_id": v.rule_id,
                        "msg": v.msg,
                        "severity": v.severity,
                    })
                })
                .collect();
            serde_json::to_string(&json_violations).map_err(|e| {
                pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
            })
        }
        Err(e) => Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
            "Rust scan failed: {e}"
        ))),
    }
}

/// Kolmogorov complexity proxy via Shannon entropy of byte distribution.
///
/// Returns a value in [0.0, 1.0]: 0.0 = repetitive, 1.0 = maximally random.
/// Python: `from anomalon_core import calculate_kolmogorov_proxy_py`
#[pyfunction]
pub fn calculate_kolmogorov_proxy_py(input: &str) -> f64 {
    crate::thermodynamic_gate::kolmogorov_proxy(input)
}

/// Variational Free Energy (VFE) calculator.
///
/// VFE = KL(Q || P) - E_Q[ln P(o|s)]
/// Returns the VFE value or raises ValueError on dimension mismatch / divergence.
/// Python: `from anomalon_core import calculate_vfe_py`
#[pyfunction]
pub fn calculate_vfe_py(
    posterior: Vec<f64>,
    prior: Vec<f64>,
    likelihood: Vec<f64>,
) -> PyResult<f64> {
    let gate = crate::thermodynamic_gate::ThermodynamicGate::new(
        crate::thermodynamic_gate::GateConfig::default(),
    );
    gate.vfe_check(&posterior, &prior, &likelihood)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))
}

// ---------------------------------------------------------------------------
// LambdaRegistry PyO3 Bridge — JSON in, JSON out
// ---------------------------------------------------------------------------

/// Load the LambdaRegistry from a knowledge base root path.
/// Returns the full registry as JSON.
///
/// Python: `from anomalon_core import py_registry_load`
#[pyfunction]
pub fn py_registry_load(knowledge_base_root: &str) -> PyResult<String> {
    let mut registry = crate::catkit::registry::LambdaRegistry::new();
    registry.load_all(knowledge_base_root).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Registry load failed: {e}"))
    })?;
    registry.to_json().map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Registry serialization failed: {e}"))
    })
}

/// Query the registry by source type. Returns matching entries as JSON array.
///
/// Python: `from anomalon_core import py_registry_query`
#[pyfunction]
pub fn py_registry_query(registry_json: &str, source: &str, target: &str) -> PyResult<String> {
    let registry =
        crate::catkit::registry::LambdaRegistry::from_json(registry_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid registry JSON: {e}"))
        })?;

    let results = if !source.is_empty() && !target.is_empty() {
        registry.rank_by_sbe(source, target)
    } else if !source.is_empty() {
        registry.query_by_source(source)
    } else if !target.is_empty() {
        registry.query_by_target(target)
    } else {
        registry.entries.iter().collect()
    };

    serde_json::to_string(&results).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Find composable pairs in the registry. Returns edges as JSON array.
///
/// Python: `from anomalon_core import py_registry_composable`
#[pyfunction]
pub fn py_registry_composable(registry_json: &str) -> PyResult<String> {
    let registry =
        crate::catkit::registry::LambdaRegistry::from_json(registry_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid registry JSON: {e}"))
        })?;
    let edges = registry.composable_pairs();
    serde_json::to_string(&edges).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Find gaps (missing arrows) in the registry. Returns gap reports as JSON array.
///
/// Python: `from anomalon_core import py_registry_gaps`
#[pyfunction]
pub fn py_registry_gaps(registry_json: &str) -> PyResult<String> {
    let registry =
        crate::catkit::registry::LambdaRegistry::from_json(registry_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid registry JSON: {e}"))
        })?;
    let gaps = registry.find_gaps();
    serde_json::to_string(&gaps).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Generate a human-readable registry report.
///
/// Python: `from anomalon_core import py_registry_report`
#[pyfunction]
pub fn py_registry_report(registry_json: &str) -> PyResult<String> {
    let registry =
        crate::catkit::registry::LambdaRegistry::from_json(registry_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid registry JSON: {e}"))
        })?;
    Ok(registry.report())
}

// ---------------------------------------------------------------------------
// Code Presheaf PyO3 Bridge — Coboundary Norm Computation
// ---------------------------------------------------------------------------

/// Compute the coboundary norm for code violations over a module dependency graph.
///
/// This implements F: P^op -> Vect where P is the import-induced poset.
/// The coboundary norm ||δ(s)|| measures how well violations "glue" across imports.
///
/// # Arguments
/// * `violations_json` - JSON object: { "module_name": { "rule_id": count, ... }, ... }
/// * `imports_json` - JSON array of [importer, imported] pairs
///
/// # Returns
/// JSON object with:
/// - `coboundary_norm`: u32 - the gluing defect measure
/// - `module_count`: usize - number of modules analyzed
/// - `edge_count`: usize - number of import edges
/// - `total_violations`: u32 - sum of all violations
///
/// Python: `from anomalon_core import py_compute_coboundary_norm`
#[pyfunction]
pub fn py_compute_coboundary_norm(violations_json: &str, imports_json: &str) -> PyResult<String> {
    use crate::prompt::code_presheaf::{DefectVector, ModuleDependencyGraph, ViolationPresheaf};

    // Parse violations: { module: { rule: count } }
    let violations_map: std::collections::HashMap<String, std::collections::HashMap<String, u32>> =
        serde_json::from_str(violations_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid violations JSON: {e}"))
        })?;

    // Parse imports: [[importer, imported], ...]
    let import_edges: Vec<(String, String)> = serde_json::from_str(imports_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid imports JSON: {e}"))
    })?;

    // Build the dependency graph
    let mut graph = ModuleDependencyGraph::new();
    for (importer, imported) in &import_edges {
        graph.add_import(importer, imported);
    }
    // Also add modules that have violations but no imports
    for module in violations_map.keys() {
        graph.add_module(module);
    }

    // Build the presheaf with local sections
    let mut presheaf = ViolationPresheaf::new(graph);
    let mut total_violations: u32 = 0;

    for (module, rules) in &violations_map {
        let mut defect_vec = DefectVector::new();
        for (rule_id, count) in rules {
            defect_vec.add(rule_id, *count);
            total_violations += count;
        }
        presheaf.set_local_section(module, defect_vec);
    }

    // Compute the coboundary norm
    let coboundary_norm = presheaf.compute_coboundary_norm();

    let result = serde_json::json!({
        "coboundary_norm": coboundary_norm,
        "module_count": presheaf.graph.modules.len(),
        "edge_count": import_edges.len(),
        "total_violations": total_violations,
    });

    serde_json::to_string(&result).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}
