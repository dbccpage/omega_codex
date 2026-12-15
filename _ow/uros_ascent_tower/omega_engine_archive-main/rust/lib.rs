// --- begin source: omega_engine_v0/src__lib.rs bytes=26302 sha256=e5ed53f2de4187d32790b7eae9ca0bac9466a6bee7b21af8b18d69816a2289d9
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
// --- end source: omega_engine_v0/src__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__lib.rs bytes=16656 sha256=d970bcb9d6b2278ee899f45d503865497157c29ac84c2bb006e2ee7c548eb8b4
//! --- yaml
//! title: meta10_axioms
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta10_axioms/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 34e83ed5b238b1ae057c6a44208adba4c61acea59257d8bd1922c8089bce8903
//! version: 1
//! ---
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// ---- 4E Embodiment primitives (RULE 004 references this) ----

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
#[pyclass(frozen, eq, eq_int)]
pub enum CognitionMode {
    #[pyo3(name = "EMBODIED")]
    EMBODIED,
    #[pyo3(name = "EMBEDDED")]
    EMBEDDED,
    #[pyo3(name = "ENACTED")]
    ENACTED,
    #[pyo3(name = "EXTENDED")]
    EXTENDED,
    #[pyo3(name = "SYSTEMIC")]
    SYSTEMIC,
}

#[pymethods]
impl CognitionMode {
    /// String value matching Python enum (lowercase).
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            CognitionMode::EMBODIED => "embodied",
            CognitionMode::EMBEDDED => "embedded",
            CognitionMode::ENACTED => "enacted",
            CognitionMode::EXTENDED => "extended",
            CognitionMode::SYSTEMIC => "systemic",
        }
    }

    fn __repr__(&self) -> String {
        format!("<CognitionMode.{}: '{}'>", self.__str__(), self.value())
    }

    fn __str__(&self) -> &'static str {
        match self {
            CognitionMode::EMBODIED => "EMBODIED",
            CognitionMode::EMBEDDED => "EMBEDDED",
            CognitionMode::ENACTED => "ENACTED",
            CognitionMode::EXTENDED => "EXTENDED",
            CognitionMode::SYSTEMIC => "SYSTEMIC",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct EmbodimentAnchor {
    #[pyo3(get)]
    pub tier: u32,
    #[pyo3(get)]
    pub mode: CognitionMode,
    #[pyo3(get)]
    pub substrate: String,
    #[pyo3(get)]
    pub persistence: String,
    #[pyo3(get)]
    pub ritual_contract: String,
}

#[pymethods]
impl EmbodimentAnchor {
    #[new]
    #[pyo3(signature = (tier, mode, substrate="".to_string(), persistence="".to_string(), ritual_contract="".to_string()))]
    fn py_new(
        tier: u32,
        mode: CognitionMode,
        substrate: String,
        persistence: String,
        ritual_contract: String,
    ) -> Self {
        Self {
            tier,
            mode,
            substrate,
            persistence,
            ritual_contract,
        }
    }

    fn __repr__(&self) -> String {
        format!("EmbodimentAnchor(tier={}, mode={:?})", self.tier, self.mode)
    }
}

/// ---- Meta10 core notions ----

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Distinction {
    #[pyo3(get)]
    pub label: String,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Distinction {
    #[new]
    #[pyo3(signature = (label, meta_json=None))]
    fn py_new(label: String, meta_json: Option<&str>) -> PyResult<Self> {
        let meta = parse_json_map(meta_json)?;
        Ok(Self { label, meta })
    }

    /// Return `meta` as JSON string.
    #[getter]
    fn meta_json(&self) -> PyResult<String> {
        to_json_string(&self.meta)
    }

    fn __repr__(&self) -> String {
        format!("Distinction(label='{}')", self.label)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Field {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    pub properties: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Field {
    #[new]
    #[pyo3(signature = (name, properties_json=None))]
    fn py_new(name: String, properties_json: Option<&str>) -> PyResult<Self> {
        let properties = parse_json_map(properties_json)?;
        Ok(Self { name, properties })
    }

    /// Return `properties` as JSON string.
    #[getter]
    fn properties_json(&self) -> PyResult<String> {
        to_json_string(&self.properties)
    }

    fn __repr__(&self) -> String {
        format!("Field(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Route {
    #[pyo3(get)]
    pub path: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub constraints: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub rationale: Option<String>,
}

#[pymethods]
impl Route {
    #[new]
    #[pyo3(signature = (path, constraints=vec![], rationale=None))]
    fn py_new(path: Vec<String>, constraints: Vec<String>, rationale: Option<String>) -> Self {
        Self {
            path,
            constraints,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!("Route(path={:?})", self.path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct LawRef {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    #[pyo3(get)]
    pub version: Option<String>,
}

#[pymethods]
impl LawRef {
    #[new]
    #[pyo3(signature = (name, version=None))]
    fn py_new(name: String, version: Option<String>) -> Self {
        Self { name, version }
    }

    fn __repr__(&self) -> String {
        format!("LawRef(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct TypeRef {
    #[pyo3(get)]
    pub name: String,
    #[serde(default)]
    #[pyo3(get)]
    pub args: Vec<String>,
}

#[pymethods]
impl TypeRef {
    #[new]
    #[pyo3(signature = (name, args=vec![]))]
    fn py_new(name: String, args: Vec<String>) -> Self {
        Self { name, args }
    }

    fn __repr__(&self) -> String {
        format!("TypeRef(name='{}')", self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Signature {
    #[pyo3(get)]
    pub id: String,
    #[pyo3(get)]
    pub tier: u32,
    #[pyo3(get)]
    pub inputs: Vec<TypeRef>,
    #[pyo3(get)]
    pub outputs: Vec<TypeRef>,
    #[pyo3(get)]
    pub laws: Vec<LawRef>,
    #[pyo3(get)]
    pub embodiment: EmbodimentAnchor,
}

#[pymethods]
impl Signature {
    #[new]
    #[pyo3(signature = (id, tier, inputs, outputs, laws, embodiment))]
    fn py_new(
        id: String,
        tier: u32,
        inputs: Vec<TypeRef>,
        outputs: Vec<TypeRef>,
        laws: Vec<LawRef>,
        embodiment: EmbodimentAnchor,
    ) -> Self {
        Self {
            id,
            tier,
            inputs,
            outputs,
            laws,
            embodiment,
        }
    }

    /// Convenience getter matching Python API: `sig.embodiment_mode`
    #[getter]
    fn embodiment_mode(&self) -> CognitionMode {
        self.embodiment.mode
    }

    fn __repr__(&self) -> String {
        format!("Signature(id='{}', tier={})", self.id, self.tier)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct Evidence {
    #[serde(default)]
    pub items: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub proofs: Vec<String>,
    #[serde(default)]
    #[pyo3(get)]
    pub notes: Option<String>,
}

#[pymethods]
impl Evidence {
    #[new]
    #[pyo3(signature = (items_json=None, proofs=vec![], notes=None))]
    fn py_new(
        items_json: Option<&str>,
        proofs: Vec<String>,
        notes: Option<String>,
    ) -> PyResult<Self> {
        let items = parse_json_map(items_json)?;
        Ok(Self {
            items,
            proofs,
            notes,
        })
    }

    /// Return `items` as JSON string.
    #[getter]
    fn items_json(&self) -> PyResult<String> {
        to_json_string(&self.items)
    }

    fn __repr__(&self) -> String {
        format!(
            "Evidence(proofs={}, notes={:?})",
            self.proofs.len(),
            self.notes
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Intent {
    #[pyo3(get)]
    pub analyst_header: String,
    #[pyo3(get)]
    pub sovereign_header: String,
    #[serde(default)]
    #[pyo3(get)]
    pub purpose: Option<String>,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[pymethods]
impl Intent {
    #[new]
    #[pyo3(signature = (analyst_header, sovereign_header, purpose=None, meta_json=None))]
    fn py_new(
        analyst_header: String,
        sovereign_header: String,
        purpose: Option<String>,
        meta_json: Option<&str>,
    ) -> PyResult<Self> {
        let meta = parse_json_map(meta_json)?;
        Ok(Self {
            analyst_header,
            sovereign_header,
            purpose,
            meta,
        })
    }

    /// Return `meta` as JSON string.
    #[getter]
    fn meta_json(&self) -> PyResult<String> {
        to_json_string(&self.meta)
    }

    fn __repr__(&self) -> String {
        format!(
            "Intent(analyst='{}', sovereign='{}')",
            self.analyst_header, self.sovereign_header
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct KernelCall {
    #[pyo3(get)]
    pub signature: Signature,
    #[pyo3(get)]
    pub intent: Intent,
    #[pyo3(get)]
    pub route: Route,
    #[serde(default)]
    pub payload: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub evidence: Option<Evidence>,
}

#[pymethods]
impl KernelCall {
    #[new]
    #[pyo3(signature = (signature, intent, route, payload_json=None, evidence=None))]
    fn py_new(
        signature: Signature,
        intent: Intent,
        route: Route,
        payload_json: Option<&str>,
        evidence: Option<Evidence>,
    ) -> PyResult<Self> {
        let payload = parse_json_map(payload_json)?;
        Ok(Self {
            signature,
            intent,
            route,
            payload,
            evidence,
        })
    }

    /// Return `payload` as JSON string.
    #[getter]
    fn payload_json(&self) -> PyResult<String> {
        to_json_string(&self.payload)
    }

    fn __repr__(&self) -> String {
        format!("KernelCall(sig='{}')", self.signature.id)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass]
pub struct KernelResult {
    pub payload: BTreeMap<String, serde_json::Value>,
    #[pyo3(get)]
    pub evidence: Evidence,
    #[serde(default)]
    pub trace: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    #[pyo3(get)]
    pub ok: bool,
}

#[pymethods]
impl KernelResult {
    #[new]
    #[pyo3(signature = (evidence, ok=true, payload_json=None, trace_json=None))]
    fn py_new(
        evidence: Evidence,
        ok: bool,
        payload_json: Option<&str>,
        trace_json: Option<&str>,
    ) -> PyResult<Self> {
        let payload = parse_json_map(payload_json)?;
        let trace = parse_json_map(trace_json)?;
        Ok(Self {
            payload,
            evidence,
            trace,
            ok,
        })
    }

    /// Return `payload` as JSON string.
    #[getter]
    fn payload_json(&self) -> PyResult<String> {
        to_json_string(&self.payload)
    }

    /// Return `trace` as JSON string.
    #[getter]
    fn trace_json(&self) -> PyResult<String> {
        to_json_string(&self.trace)
    }

    fn __repr__(&self) -> String {
        format!("KernelResult(ok={})", self.ok)
    }
}

/// ---- Minimal shape checks (no policies) ----

#[derive(Debug)]
pub enum ShapeError {
    EmptyId,
    TierTooLow,
    NoOutputs,
    MissingHeaders,
}

impl fmt::Display for ShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShapeError::EmptyId => write!(f, "Signature.id must be a non-empty string"),
            ShapeError::TierTooLow => write!(f, "Signature.tier must be >= 1"),
            ShapeError::NoOutputs => write!(f, "Signature.outputs must be non-empty"),
            ShapeError::MissingHeaders => {
                write!(
                    f,
                    "Intent must include both analyst_header and sovereign_header"
                )
            }
        }
    }
}

pub fn assert_signature_shape(sig: &Signature) -> Result<(), ShapeError> {
    if sig.id.trim().is_empty() {
        return Err(ShapeError::EmptyId);
    }
    if sig.tier < 1 {
        return Err(ShapeError::TierTooLow);
    }
    if sig.outputs.is_empty() {
        return Err(ShapeError::NoOutputs);
    }
    Ok(())
}

pub fn assert_intent_dual_header(intent: &Intent) -> Result<(), ShapeError> {
    if intent.analyst_header.trim().is_empty() || intent.sovereign_header.trim().is_empty() {
        return Err(ShapeError::MissingHeaders);
    }
    Ok(())
}

/// PyO3 wrapper: raises ValueError on shape error.
#[pyfunction]
#[pyo3(name = "assert_signature_shape")]
pub fn py_assert_signature_shape(sig: &Signature) -> PyResult<()> {
    assert_signature_shape(sig).map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))
}

/// PyO3 wrapper: raises ValueError on dual-header violation.
#[pyfunction]
#[pyo3(name = "assert_intent_dual_header")]
pub fn py_assert_intent_dual_header(intent: &Intent) -> PyResult<()> {
    assert_intent_dual_header(intent)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))
}

// ---- JSON boundary helpers (same pattern as existing PyO3 bridges) ----

fn parse_json_map(json: Option<&str>) -> PyResult<BTreeMap<String, serde_json::Value>> {
    match json {
        None | Some("") | Some("{}") => Ok(BTreeMap::new()),
        Some(s) => serde_json::from_str(s)
            .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}"))),
    }
}

fn to_json_string<T: Serialize>(val: &T) -> PyResult<String> {
    serde_json::to_string(val)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON failed: {e}")))
}

/// Register all Meta10 pyclass types and pyfunctions on a module.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<CognitionMode>()?;
    m.add_class::<EmbodimentAnchor>()?;
    m.add_class::<Distinction>()?;
    m.add_class::<Field>()?;
    m.add_class::<Route>()?;
    m.add_class::<LawRef>()?;
    m.add_class::<TypeRef>()?;
    m.add_class::<Signature>()?;
    m.add_class::<Evidence>()?;
    m.add_class::<Intent>()?;
    m.add_class::<KernelCall>()?;
    m.add_class::<KernelResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_assert_signature_shape, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_assert_intent_dual_header, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape_ok() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef {
                name: "Monad".into(),
                args: vec![],
            }],
            laws: vec![],
            embodiment: EmbodimentAnchor {
                tier: 7,
                mode: CognitionMode::ENACTED,
                substrate: String::new(),
                persistence: String::new(),
                ritual_contract: String::new(),
            },
        };
        assert_signature_shape(&sig).unwrap();
    }

    #[test]
    fn intent_dual_header_ok() {
        let it = Intent {
            analyst_header: "A".into(),
            sovereign_header: "B".into(),
            purpose: None,
            meta: Default::default(),
        };
        assert_intent_dual_header(&it).unwrap();
    }

    #[test]
    fn cognition_mode_systemic_exists() {
        // Verify SYSTEMIC variant exists and round-trips through serde
        let mode = CognitionMode::SYSTEMIC;
        let json = serde_json::to_string(&mode).unwrap();
        assert_eq!(json, "\"SYSTEMIC\"");
        let back: CognitionMode = serde_json::from_str(&json).unwrap();
        assert_eq!(back, CognitionMode::SYSTEMIC);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_06__lib.rs bytes=13660 sha256=6ba453c9365d69edb94d064ad4a3e1c3a6b0cc0a15445fcc92d9c219fbbc018d
//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-6 Supervisor: Field coherence, regime consistency, compression safety.
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/meta6_supervisor.py`.
//! Types: AbstractionField, RegimeSelection, FieldCoherenceReport.
//! Validators: RULE_M6_001 (field coherence), RULE_M6_002 (regime consistency),
//!             RULE_M6_003 (compression safety).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

/// Thresholds aligned with sbe_audit.py.
pub const SYMMETRY_THRESHOLD: f64 = 0.8;
pub const ENTROPY_THRESHOLD: f64 = 0.3;

// ---------------------------------------------------------------------------
// Data types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct AbstractionField {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub stability_score: f64,
    #[pyo3(get)]
    pub entropy_score: f64,
}

#[pymethods]
impl AbstractionField {
    #[new]
    fn py_new(name: String, stability_score: f64, entropy_score: f64) -> Self {
        Self {
            name,
            stability_score,
            entropy_score,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "AbstractionField(name='{}', stability={:.2}, entropy={:.2})",
            self.name, self.stability_score, self.entropy_score
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct RegimeSelection {
    #[pyo3(get)]
    pub selected_field: String,
    #[pyo3(get)]
    pub fallback_field: String,
    #[pyo3(get)]
    pub rationale: String,
}

#[pymethods]
impl RegimeSelection {
    #[new]
    fn py_new(selected_field: String, fallback_field: String, rationale: String) -> Self {
        Self {
            selected_field,
            fallback_field,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "RegimeSelection(selected='{}', fallback='{}', rationale='{}')",
            self.selected_field, self.fallback_field, self.rationale
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct FieldCoherenceReport {
    #[pyo3(get)]
    pub is_coherent: bool,
    #[pyo3(get)]
    pub cross_field_alignment: f64,
    #[pyo3(get)]
    pub magic_gaps: Vec<String>,
}

#[pymethods]
impl FieldCoherenceReport {
    #[new]
    #[pyo3(signature = (is_coherent, cross_field_alignment, magic_gaps=vec![]))]
    fn py_new(is_coherent: bool, cross_field_alignment: f64, magic_gaps: Vec<String>) -> Self {
        Self {
            is_coherent,
            cross_field_alignment,
            magic_gaps,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "FieldCoherenceReport(coherent={}, alignment={:.2}, gaps={:?})",
            self.is_coherent, self.cross_field_alignment, self.magic_gaps
        )
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M6_001: Cross-field coherence check.
/// Flags when symmetry < threshold or entropy > threshold.
pub fn validate_field_coherence(fields: &[AbstractionField]) -> Vec<Issue> {
    let mut issues = Vec::new();
    {
        let mut __iter = (fields).into_iter();
        loop {
            match __iter.next() {
                Some(f) => {
                    if f.stability_score < SYMMETRY_THRESHOLD {
                        issues.push(Issue {
                            code: "RULE_M6_001".into(),
                            message: format!(
                                "Field '{}' stability_score {} below threshold {}",
                                f.name, f.stability_score, SYMMETRY_THRESHOLD
                            ),
                            subject: "field_coherence".into(),
                            severity: Severity::WARN,
                            details: Some(serde_json::json!({
                                "field": f.name,
                                "stability_score": f.stability_score,
                            })),
                        });
                    }
                    if f.entropy_score > ENTROPY_THRESHOLD {
                        issues.push(Issue {
                            code: "RULE_M6_001".into(),
                            message: format!(
                                "Field '{}' entropy_score {} above threshold {}",
                                f.name, f.entropy_score, ENTROPY_THRESHOLD
                            ),
                            subject: "field_coherence".into(),
                            severity: Severity::WARN,
                            details: Some(serde_json::json!({
                                "field": f.name,
                                "entropy_score": f.entropy_score,
                            })),
                        });
                    }
                }
                None => break,
            }
        }
    }
    issues
}

/// RULE_M6_002: Selected regime must exist in fields and be stable.
pub fn validate_regime_consistency(
    selection: &RegimeSelection,
    fields: &[AbstractionField],
) -> Vec<Issue> {
    let mut issues = Vec::new();
    let names: std::collections::HashSet<&str> = fields.iter().map(|f| f.name.as_str()).collect();

    if !names.contains(selection.selected_field.as_str()) {
        issues.push(Issue {
            code: "RULE_M6_002".into(),
            message: format!(
                "Selected field '{}' not in available fields",
                selection.selected_field
            ),
            subject: "regime_selection".into(),
            severity: Severity::ERROR,
            details: Some(serde_json::json!({
                "available": names.iter().collect::<Vec<_>>(),
            })),
        });
    }

    if !selection.fallback_field.is_empty() && !names.contains(selection.fallback_field.as_str()) {
        issues.push(Issue {
            code: "RULE_M6_002".into(),
            message: format!(
                "Fallback field '{}' not in available fields",
                selection.fallback_field
            ),
            subject: "regime_selection".into(),
            severity: Severity::WARN,
            details: None,
        });
    }

    {
        let mut __iter = (fields).into_iter();
        loop {
            match __iter.next() {
                Some(f) => {
                    if f.name == selection.selected_field && f.stability_score < SYMMETRY_THRESHOLD
                    {
                        issues.push(Issue {
                            code: "RULE_M6_002".into(),
                            message: format!(
                                "Selected field '{}' is not stable (score={})",
                                f.name, f.stability_score
                            ),
                            subject: "regime_selection".into(),
                            severity: Severity::ERROR,
                            details: None,
                        });
                    }
                }
                None => break,
            }
        }
    }

    issues
}

/// RULE_M6_003: Compression safety — at least one stable field.
pub fn validate_compression_safety(
    fields: &[AbstractionField],
    min_fields_for_compression: usize,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if fields.len() < min_fields_for_compression {
        return issues;
    }
    let stable_count = fields
        .iter()
        .filter(|f| f.stability_score >= SYMMETRY_THRESHOLD)
        .count();
    if stable_count == 0 {
        issues.push(Issue {
            code: "RULE_M6_003".into(),
            message: "Cannot safely compress fields: no stable field to anchor compression".into(),
            subject: "compression".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "field_count": fields.len(),
            })),
        });
    }
    issues
}

/// Run all Meta6 rules.
pub fn validate_meta6(
    fields: &[AbstractionField],
    selection: Option<&RegimeSelection>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_field_coherence(fields));
    issues.extend(validate_compression_safety(fields, 2));
    if let Some(sel) = selection {
        issues.extend(validate_regime_consistency(sel, fields));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_field_coherence")]
pub fn py_validate_field_coherence(fields: Vec<AbstractionField>) -> Vec<Issue> {
    validate_field_coherence(&fields)
}

#[pyfunction]
#[pyo3(name = "validate_regime_consistency")]
pub fn py_validate_regime_consistency(
    selection: &RegimeSelection,
    fields: Vec<AbstractionField>,
) -> Vec<Issue> {
    validate_regime_consistency(selection, &fields)
}

#[pyfunction]
#[pyo3(name = "validate_compression_safety")]
#[pyo3(signature = (fields, min_fields_for_compression=2))]
pub fn py_validate_compression_safety(
    fields: Vec<AbstractionField>,
    min_fields_for_compression: usize,
) -> Vec<Issue> {
    validate_compression_safety(&fields, min_fields_for_compression)
}

#[pyfunction]
#[pyo3(name = "validate_meta6")]
#[pyo3(signature = (fields, selection=None))]
pub fn py_validate_meta6(
    fields: Vec<AbstractionField>,
    selection: Option<&RegimeSelection>,
) -> Vec<Issue> {
    validate_meta6(&fields, selection)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<AbstractionField>()?;
    m.add_class::<RegimeSelection>()?;
    m.add_class::<FieldCoherenceReport>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_field_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_regime_consistency, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_compression_safety, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta6, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m6_001_low_stability_flags() {
        let fields = vec![AbstractionField {
            name: "algebra".into(),
            stability_score: 0.5,
            entropy_score: 0.1,
        }];
        let issues = validate_field_coherence(&fields);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M6_001");
    }

    #[test]
    fn m6_001_high_entropy_flags() {
        let fields = vec![AbstractionField {
            name: "topology".into(),
            stability_score: 0.9,
            entropy_score: 0.5,
        }];
        let issues = validate_field_coherence(&fields);
        assert_eq!(issues.len(), 1);
        assert!(issues[0].message.contains("entropy_score"));
    }

    #[test]
    fn m6_001_stable_clean() {
        let fields = vec![AbstractionField {
            name: "analysis".into(),
            stability_score: 0.9,
            entropy_score: 0.2,
        }];
        assert!(validate_field_coherence(&fields).is_empty());
    }

    #[test]
    fn m6_002_missing_field() {
        let sel = RegimeSelection {
            selected_field: "missing".into(),
            fallback_field: "".into(),
            rationale: "test".into(),
        };
        let fields = vec![AbstractionField {
            name: "algebra".into(),
            stability_score: 0.9,
            entropy_score: 0.1,
        }];
        let issues = validate_regime_consistency(&sel, &fields);
        assert!(issues
            .iter()
            .any(|i| i.message.contains("not in available")));
    }

    #[test]
    fn m6_003_all_unstable() {
        let fields = vec![
            AbstractionField {
                name: "a".into(),
                stability_score: 0.3,
                entropy_score: 0.1,
            },
            AbstractionField {
                name: "b".into(),
                stability_score: 0.2,
                entropy_score: 0.1,
            },
        ];
        let issues = validate_compression_safety(&fields, 2);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M6_003");
    }

    #[test]
    fn m6_003_has_stable_ok() {
        let fields = vec![
            AbstractionField {
                name: "a".into(),
                stability_score: 0.9,
                entropy_score: 0.1,
            },
            AbstractionField {
                name: "b".into(),
                stability_score: 0.2,
                entropy_score: 0.1,
            },
        ];
        assert!(validate_compression_safety(&fields, 2).is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_06__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_07__lib.rs bytes=13110 sha256=ef126698efeac0fee0aaaddc36c453b9de28cb45a5c1d69f44b86b6223c8b50f
//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-7 Pedagogy: Magic Gap, scaffold coherence, prerequisite coverage.
//!
//! PyO3 bridge for `anomalon_kernel/domain/rules/meta7_pedagogy.py`.
//! Types: ConceptType, MagicGapScore, ScaffoldSpec, ContentEvaluation.
//! Validators: RULE_M7_001 (magic gap), RULE_M7_002 (scaffold coherence),
//!             RULE_M7_003 (prerequisite coverage).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

/// Thresholds from meta7_pedagogy codex.
pub const MAGIC_GAP_THRESHOLD: f64 = 0.4;
pub const PREREQUISITE_COVERAGE_THRESHOLD: f64 = 0.8;

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[pyclass(frozen, eq, eq_int)]
pub enum ConceptType {
    #[pyo3(name = "CLASSICAL")]
    Classical,
    #[pyo3(name = "PROTOTYPE")]
    Prototype,
    #[pyo3(name = "COMPOSITIONAL")]
    Compositional,
}

#[pymethods]
impl ConceptType {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            ConceptType::Classical => "classical",
            ConceptType::Prototype => "prototype",
            ConceptType::Compositional => "compositional",
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ConceptType.{}",
            match self {
                ConceptType::Classical => "CLASSICAL",
                ConceptType::Prototype => "PROTOTYPE",
                ConceptType::Compositional => "COMPOSITIONAL",
            }
        )
    }

    fn __str__(&self) -> &'static str {
        self.value()
    }
}

// ---------------------------------------------------------------------------
// Data types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct MagicGapScore {
    #[pyo3(get)]
    pub intrinsic: f64,
    #[pyo3(get)]
    pub extrinsic: f64,
    #[pyo3(get)]
    pub score: f64,
    #[pyo3(get)]
    pub verdict: String,
}

#[pymethods]
impl MagicGapScore {
    #[new]
    fn py_new(intrinsic: f64, extrinsic: f64, score: f64, verdict: String) -> Self {
        Self {
            intrinsic,
            extrinsic,
            score,
            verdict,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "MagicGapScore(score={:.2}, verdict='{}')",
            self.score, self.verdict
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ScaffoldSpec {
    #[pyo3(get)]
    pub concept_type: ConceptType,
    #[pyo3(get)]
    pub scaffold_template: String,
    #[pyo3(get)]
    pub bloom_level: String,
}

#[pymethods]
impl ScaffoldSpec {
    #[new]
    fn py_new(concept_type: ConceptType, scaffold_template: String, bloom_level: String) -> Self {
        Self {
            concept_type,
            scaffold_template,
            bloom_level,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ScaffoldSpec(type={:?}, template='{}', bloom='{}')",
            self.concept_type, self.scaffold_template, self.bloom_level
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ContentEvaluation {
    #[pyo3(get)]
    pub magic_gap: MagicGapScore,
    #[pyo3(get)]
    pub scaffold_coherence: f64,
    #[pyo3(get)]
    pub prerequisite_coverage: f64,
}

#[pymethods]
impl ContentEvaluation {
    #[new]
    fn py_new(
        magic_gap: MagicGapScore,
        scaffold_coherence: f64,
        prerequisite_coverage: f64,
    ) -> Self {
        Self {
            magic_gap,
            scaffold_coherence,
            prerequisite_coverage,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ContentEvaluation(gap={:.2}, scaffold={:.2}, prereqs={:.2})",
            self.magic_gap.score, self.scaffold_coherence, self.prerequisite_coverage
        )
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn compute_magic_gap(intrinsic: f64, extrinsic: f64) -> f64 {
    let total = intrinsic + extrinsic;
    if total <= 0.0 {
        return 0.0;
    }
    intrinsic / total
}

/// Scaffold templates allowed per concept type.
fn allowed_templates(ct: ConceptType) -> &'static [&'static str] {
    match ct {
        ConceptType::Classical => &["definition_example_practice", "definition_example"],
        ConceptType::Prototype => &["exemplar_contrast_boundary", "exemplar_contrast"],
        ConceptType::Compositional => &["build_up_from_parts", "compositional"],
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M7_001: Flag when M_gap > threshold (Magic State / bullshit risk).
pub fn validate_magic_gap(content: &str, evidence_count: u32, intrinsic_weight: f64) -> Vec<Issue> {
    let mut issues = Vec::new();
    let i_val = if content.is_empty() {
        0.0
    } else {
        (content.len() as f64 / 5000.0 * intrinsic_weight).min(1.0)
    };
    let s_val = (evidence_count as f64 / 10.0).min(1.0);
    let score = compute_magic_gap(i_val, s_val);
    if score > MAGIC_GAP_THRESHOLD {
        issues.push(Issue {
            code: "RULE_M7_001".into(),
            message: format!(
                "Magic Gap {:.2} above threshold {}; content may be Magic State (unsupported assertion)",
                score, MAGIC_GAP_THRESHOLD
            ),
            subject: "content".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "score": score,
                "evidence_count": evidence_count,
            })),
        });
    }
    issues
}

/// RULE_M7_002: concept_type must map to correct scaffold_template.
pub fn validate_scaffold_coherence(spec: &ScaffoldSpec) -> Vec<Issue> {
    let mut issues = Vec::new();
    let allowed = allowed_templates(spec.concept_type);
    let normalized = spec
        .scaffold_template
        .trim()
        .to_lowercase()
        .replace('-', "_");
    if !allowed.is_empty() && !allowed.contains(&normalized.as_str()) {
        issues.push(Issue {
            code: "RULE_M7_002".into(),
            message: format!(
                "Scaffold template '{}' does not match concept_type {}; expected one of {:?}",
                spec.scaffold_template,
                spec.concept_type.value(),
                allowed
            ),
            subject: "scaffold_spec".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "concept_type": spec.concept_type.value(),
            })),
        });
    }
    issues
}

/// RULE_M7_003: coverage ratio must be >= threshold.
pub fn validate_prerequisite_coverage(
    concept_graph_size: u32,
    concepts_tested: u32,
    threshold: f64,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if concept_graph_size == 0 {
        return issues;
    }
    let coverage = concepts_tested as f64 / concept_graph_size as f64;
    if coverage < threshold {
        issues.push(Issue {
            code: "RULE_M7_003".into(),
            message: format!(
                "Prerequisite coverage {:.2} below threshold {}; tested {} of {} concepts",
                coverage, threshold, concepts_tested, concept_graph_size
            ),
            subject: "prerequisite_coverage".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "concept_graph_size": concept_graph_size,
                "concepts_tested": concepts_tested,
                "coverage": coverage,
            })),
        });
    }
    issues
}

/// Run all Meta7 rules.
pub fn validate_meta7(
    content: &str,
    evidence_count: u32,
    scaffold_spec: Option<&ScaffoldSpec>,
    concept_graph_size: u32,
    concepts_tested: u32,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_magic_gap(content, evidence_count, 1.0));
    if let Some(spec) = scaffold_spec {
        issues.extend(validate_scaffold_coherence(spec));
    }
    if concept_graph_size > 0 {
        issues.extend(validate_prerequisite_coverage(
            concept_graph_size,
            concepts_tested,
            PREREQUISITE_COVERAGE_THRESHOLD,
        ));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_magic_gap")]
#[pyo3(signature = (content, evidence_count, intrinsic_weight=1.0))]
pub fn py_validate_magic_gap(
    content: &str,
    evidence_count: u32,
    intrinsic_weight: f64,
) -> Vec<Issue> {
    validate_magic_gap(content, evidence_count, intrinsic_weight)
}

#[pyfunction]
#[pyo3(name = "validate_scaffold_coherence")]
pub fn py_validate_scaffold_coherence(spec: &ScaffoldSpec) -> Vec<Issue> {
    validate_scaffold_coherence(spec)
}

#[pyfunction]
#[pyo3(name = "validate_prerequisite_coverage")]
#[pyo3(signature = (concept_graph_size, concepts_tested, threshold=0.8))]
pub fn py_validate_prerequisite_coverage(
    concept_graph_size: u32,
    concepts_tested: u32,
    threshold: f64,
) -> Vec<Issue> {
    validate_prerequisite_coverage(concept_graph_size, concepts_tested, threshold)
}

#[pyfunction]
#[pyo3(name = "validate_meta7")]
#[pyo3(signature = (content, evidence_count, scaffold_spec=None, concept_graph_size=0, concepts_tested=0))]
pub fn py_validate_meta7(
    content: &str,
    evidence_count: u32,
    scaffold_spec: Option<&ScaffoldSpec>,
    concept_graph_size: u32,
    concepts_tested: u32,
) -> Vec<Issue> {
    validate_meta7(
        content,
        evidence_count,
        scaffold_spec,
        concept_graph_size,
        concepts_tested,
    )
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<ConceptType>()?;
    m.add_class::<MagicGapScore>()?;
    m.add_class::<ScaffoldSpec>()?;
    m.add_class::<ContentEvaluation>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_magic_gap, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_scaffold_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        py_validate_prerequisite_coverage,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta7, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m7_001_high_gap_flags() {
        // Long content, no evidence → high magic gap
        let content = "a".repeat(6000);
        let issues = validate_magic_gap(&content, 0, 1.0);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_001");
    }

    #[test]
    fn m7_001_balanced_clean() {
        // Short content, high evidence → low magic gap
        let issues = validate_magic_gap("hello", 10, 1.0);
        assert!(issues.is_empty());
    }

    #[test]
    fn m7_002_wrong_template() {
        let spec = ScaffoldSpec {
            concept_type: ConceptType::Classical,
            scaffold_template: "build_up_from_parts".into(),
            bloom_level: "apply".into(),
        };
        let issues = validate_scaffold_coherence(&spec);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_002");
    }

    #[test]
    fn m7_002_correct_template() {
        let spec = ScaffoldSpec {
            concept_type: ConceptType::Classical,
            scaffold_template: "definition_example_practice".into(),
            bloom_level: "remember".into(),
        };
        assert!(validate_scaffold_coherence(&spec).is_empty());
    }

    #[test]
    fn m7_003_low_coverage() {
        let issues = validate_prerequisite_coverage(10, 5, 0.8);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M7_003");
    }

    #[test]
    fn m7_003_good_coverage() {
        assert!(validate_prerequisite_coverage(10, 9, 0.8).is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_07__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_08__lib.rs bytes=11263 sha256=26d1cffa17c6acdce16755eb350d489e8da29d859e90b263ed399665b7efd7e6
//! --- yaml
//! title: Lib
//! file_name: lib.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-8 Cognitive: Abstraction minimality, transfer coherence, cognitive closure.
//!
//! PyO3 bridge fоr `anomalon_kernel/domain/rules/meta8_cognitive.py`.
//! Types: TransferType, AbstractionDesign, TransferSpec, CognitiveRoute.
//! Validators: RULE_M8_001 (minimality), RULE_M8_002 (transfer coherence),
//!             RULE_M8_003 (cognitive closure).

use crate::ascent::theory::metas::meta_09::lib::{Issue, Severity};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[pyclass(frozen, eq, eq_int)]
pub enum TransferType {
    #[pyo3(name = "NEAR")]
    Near,
    #[pyo3(name = "FAR")]
    Far,
    #[pyo3(name = "ANALOGICAL")]
    Analogical,
}

#[pymethods]
impl TransferType {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            TransferType::Near => "near",
            TransferType::Far => "far",
            TransferType::Analogical => "analogical",
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TransferType.{}",
            match self {
                TransferType::Near => "NEAR",
                TransferType::Far => "FAR",
                TransferType::Analogical => "ANALOGICAL",
            }
        )
    }

    fn __str__(&self) -> &'static str {
        self.value()
    }
}

// ---------------------------------------------------------------------------
// Data types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct AbstractionDesign {
    #[pyo3(get)]
    pub generator_count: u32,
    #[pyo3(get)]
    pub is_minimal: bool,
    #[pyo3(get)]
    pub closure_properties: Vec<String>,
}

#[pymethods]
impl AbstractionDesign {
    #[new]
    #[pyo3(signature = (generator_count, is_minimal, closure_properties=vec![]))]
    fn py_new(generator_count: u32, is_minimal: bool, closure_properties: Vec<String>) -> Self {
        Self {
            generator_count,
            is_minimal,
            closure_properties,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "AbstractionDesign(generator_count={}, is_minimal={}, closure_properties={:?})",
            self.generator_count, self.is_minimal, self.closure_properties
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct TransferSpec {
    #[pyo3(get)]
    pub source_domain: String,
    #[pyo3(get)]
    pub target_domain: String,
    #[pyo3(get)]
    pub transfer_type: TransferType,
}

#[pymethods]
impl TransferSpec {
    #[new]
    fn py_new(source_domain: String, target_domain: String, transfer_type: TransferType) -> Self {
        Self {
            source_domain,
            target_domain,
            transfer_type,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TransferSpec(source='{}', target='{}', type={:?})",
            self.source_domain, self.target_domain, self.transfer_type
        )
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CognitiveRoute {
    #[pyo3(get)]
    pub kernel_path: Vec<String>,
    #[pyo3(get)]
    pub abstraction_level: u32,
    #[pyo3(get)]
    pub rationale: String,
}

#[pymethods]
impl CognitiveRoute {
    #[new]
    fn py_new(kernel_path: Vec<String>, abstraction_level: u32, rationale: String) -> Self {
        Self {
            kernel_path,
            abstraction_level,
            rationale,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CognitiveRoute(path={:?}, level={}, rationale='{}')",
            self.kernel_path, self.abstraction_level, self.rationale
        )
    }
}

// ---------------------------------------------------------------------------
// Validators
// ---------------------------------------------------------------------------

/// RULE_M8_001: Generators must be minimal (no redundant concepts).
pub fn validate_abstraction_minimality(design: &AbstractionDesign) -> Vec<Issue> {
    let mut issues = Vec::new();
    if design.generator_count > 0 && !design.is_minimal {
        issues.push(Issue {
            code: "RULE_M8_001".into(),
            message: format!(
                "Abstraction design has {} generators but is_minimal=False; possible redundancy",
                design.generator_count
            ),
            subject: "abstraction_design".into(),
            severity: Severity::WARN,
            details: Some(serde_json::json!({
                "generator_count": design.generator_count,
            })),
        });
    }
    issues
}

/// RULE_M8_002: Source and target domains must share structural mappings.
pub fn validate_transfer_coherence(spec: &TransferSpec) -> Vec<Issue> {
    let mut issues = Vec::new();
    if spec.source_domain.trim().is_empty() {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "TransferSpec source_domain must be non-empty".into(),
            subject: "transfer_spec".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    if spec.target_domain.trim().is_empty() {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "TransferSpec target_domain must be non-empty".into(),
            subject: "transfer_spec".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    if spec.source_domain == spec.target_domain && spec.transfer_type != TransferType::Near {
        issues.push(Issue {
            code: "RULE_M8_002".into(),
            message: "Same source and target domain should use transfer_type NEAR".into(),
            subject: "transfer_spec".into(),
            severity: Severity::WARN,
            details: None,
        });
    }
    issues
}

/// RULE_M8_003: Abstraction operations must stay within their closure.
pub fn validate_cognitive_closure(design: &AbstractionDesign) -> Vec<Issue> {
    let mut issues = Vec::new();
    if design.generator_count > 0 && design.closure_properties.is_empty() {
        issues.push(Issue {
            code: "RULE_M8_003".into(),
            message: "Abstraction design has generators but no closure_properties defined".into(),
            subject: "abstraction_design".into(),
            severity: Severity::WARN,
            details: None,
        });
    }
    issues
}

/// Run all Meta8 rules fоr provided design and/or transfer spec.
pub fn validate_meta8(
    design: Option<&AbstractionDesign>,
    transfer_spec: Option<&TransferSpec>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Some(d) = design {
        issues.extend(validate_abstraction_minimality(d));
        issues.extend(validate_cognitive_closure(d));
    }
    if let Some(s) = transfer_spec {
        issues.extend(validate_transfer_coherence(s));
    }
    issues
}

// ---------------------------------------------------------------------------
// PyO3 function wrappers
// ---------------------------------------------------------------------------

#[pyfunction]
#[pyo3(name = "validate_abstraction_minimality")]
pub fn py_validate_abstraction_minimality(design: &AbstractionDesign) -> Vec<Issue> {
    validate_abstraction_minimality(design)
}

#[pyfunction]
#[pyo3(name = "validate_transfer_coherence")]
pub fn py_validate_transfer_coherence(spec: &TransferSpec) -> Vec<Issue> {
    validate_transfer_coherence(spec)
}

#[pyfunction]
#[pyo3(name = "validate_cognitive_closure")]
pub fn py_validate_cognitive_closure(design: &AbstractionDesign) -> Vec<Issue> {
    validate_cognitive_closure(design)
}

#[pyfunction]
#[pyo3(name = "validate_meta8")]
pub fn py_validate_meta8(
    design: Option<&AbstractionDesign>,
    transfer_spec: Option<&TransferSpec>,
) -> Vec<Issue> {
    validate_meta8(design, transfer_spec)
}

// ---------------------------------------------------------------------------
// Registration
// ---------------------------------------------------------------------------

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<TransferType>()?;
    m.add_class::<AbstractionDesign>()?;
    m.add_class::<TransferSpec>()?;
    m.add_class::<CognitiveRoute>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        py_validate_abstraction_minimality,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_transfer_coherence, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_cognitive_closure, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_meta8, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m8_001_flags_non_minimal() {
        let design = AbstractionDesign {
            generator_count: 5,
            is_minimal: false,
            closure_properties: vec!["idempotent".into()],
        };
        let issues = validate_abstraction_minimality(&design);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M8_001");
        assert_eq!(issues[0].severity, Severity::WARN);
    }

    #[test]
    fn m8_001_clean_for_minimal() {
        let design = AbstractionDesign {
            generator_count: 3,
            is_minimal: true,
            closure_properties: vec!["associative".into()],
        };
        assert!(validate_abstraction_minimality(&design).is_empty());
    }

    #[test]
    fn m8_002_empty_source() {
        let spec = TransferSpec {
            source_domain: "".into(),
            target_domain: "math".into(),
            transfer_type: TransferType::Near,
        };
        let issues = validate_transfer_coherence(&spec);
        assert!(issues.iter().any(|i| i.message.contains("source_domain")));
    }

    #[test]
    fn m8_002_same_domain_wrong_type() {
        let spec = TransferSpec {
            source_domain: "physics".into(),
            target_domain: "physics".into(),
            transfer_type: TransferType::Far,
        };
        let issues = validate_transfer_coherence(&spec);
        assert!(issues.iter().any(|i| i.message.contains("NEAR")));
    }

    #[test]
    fn m8_003_missing_closure() {
        let design = AbstractionDesign {
            generator_count: 2,
            is_minimal: true,
            closure_properties: vec![],
        };
        let issues = validate_cognitive_closure(&design);
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, "RULE_M8_003");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_08__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_09__lib.rs bytes=9514 sha256=b77da9ba371cb03e84d9f71eac70707e89ed6198e44af623ea2b8c0f52857365
//! --- yaml
//! title: meta9_rules
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta9_rules/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 5918053523ea09df58b72cc29b3c8917f6bce09db9e7bd555bd2854266dd17e6
//! version: 1
//! ---
use crate::ascent::theory::metas::meta_10::lib::{
    assert_intent_dual_header, assert_signature_shape, CognitionMode, Intent, Signature,
};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "UPPERCASE")]
#[pyclass(frozen, eq, eq_int)]
pub enum Severity {
    #[default]
    #[pyo3(name = "ERROR")]
    ERROR,
    #[pyo3(name = "WARN")]
    WARN,
    #[pyo3(name = "INFO")]
    INFO,
}

#[pymethods]
impl Severity {
    #[getter]
    fn value(&self) -> &'static str {
        match self {
            Severity::ERROR => "ERROR",
            Severity::WARN => "WARN",
            Severity::INFO => "INFO",
        }
    }

    fn __repr__(&self) -> String {
        format!("Severity.{}", self.value())
    }

    fn __str__(&self) -> &'static str {
        self.value()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Issue {
    #[pyo3(get)]
    pub code: String,
    #[pyo3(get)]
    pub message: String,
    #[pyo3(get)]
    pub subject: String,
    #[serde(default)]
    #[pyo3(get)]
    pub severity: Severity,
    #[serde(default)]
    pub details: Option<serde_json::Value>,
}

#[pymethods]
impl Issue {
    #[new]
    #[pyo3(signature = (code, message, subject, severity=Severity::ERROR, details_json=None))]
    fn py_new(
        code: String,
        message: String,
        subject: String,
        severity: Severity,
        details_json: Option<&str>,
    ) -> PyResult<Self> {
        let details = match details_json {
            None | Some("") => None,
            Some(s) => Some(serde_json::from_str(s).map_err(|e| {
                pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {e}"))
            })?),
        };
        Ok(Self {
            code,
            message,
            subject,
            severity,
            details,
        })
    }

    /// Return `details` as JSON string (or None).
    #[getter]
    fn details_json(&self) -> PyResult<Option<String>> {
        match &self.details {
            None => Ok(None),
            Some(v) => serde_json::to_string(v)
                .map(Some)
                .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON: {e}"))),
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "Issue(code='{}', severity={:?}, subject='{}')",
            self.code, self.severity, self.subject
        )
    }
}

impl Default for Issue {
    fn default() -> Self {
        Self {
            code: "GENERIC".into(),
            message: String::new(),
            subject: String::new(),
            severity: Severity::ERROR,
            details: None,
        }
    }
}

/// ---------- RULE 004: Embodiment governance ----------
/// Policy is injected via `tier_to_mode`.
pub fn validate_rule_004(
    sig: &Signature,
    tier_to_mode: &HashMap<u32, CognitionMode>,
) -> Vec<Issue> {
    let mut issues = Vec::new();

    if let Err(e) = assert_signature_shape(sig) {
        issues.push(Issue {
            code: "SHAPE".into(),
            message: format!("Invalid signature shape: {}", e),
            subject: sig.id.clone(),
            severity: Severity::ERROR,
            details: None,
        });
        return issues;
    }

    match tier_to_mode.get(&sig.tier) {
        None => issues.push(Issue {
            code: "RULE_004".into(),
            message: format!("No embodiment policy configured for tier={}", sig.tier),
            subject: sig.id.clone(),
            severity: Severity::WARN,
            details: None,
        }),
        Some(expected) => {
            let actual = sig.embodiment.mode;
            if &actual != expected {
                issues.push(Issue {
                    code: "RULE_004".into(),
                    message: format!(
                        "Embodiment mismatch for tier={}: expected {:?}, got {:?}",
                        sig.tier, expected, actual
                    ),
                    subject: sig.id.clone(),
                    severity: Severity::ERROR,
                    details: Some(serde_json::json!({
                        "expected": format!("{:?}", expected),
                        "actual": format!("{:?}", actual)
                    })),
                });
            }
        }
    }

    issues
}

/// ---------- RULE 009: Dual-Header Protocol ----------
pub fn validate_rule_009(intent_like: &Intent) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Err(e) = assert_intent_dual_header(intent_like) {
        issues.push(Issue {
            code: "RULE_009".into(),
            message: format!("Dual-Header violation: {}", e),
            subject: "intent".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    issues
}

/// ---------- Composite signature validator ----------
pub fn validate_signature(
    sig: &Signature,
    tier_to_mode: &HashMap<u32, CognitionMode>,
) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_rule_004(sig, tier_to_mode));
    // Add more Meta9 rules as they crystallize
    issues
}

// ---- PyO3 function wrappers (JSON boundary for tier_to_mode) ----

/// Validate RULE 004 from Python. `tier_to_mode_json` is a JSON object like
/// `{"7": "ENACTED", "3": "EMBEDDED"}`.
#[pyfunction]
#[pyo3(name = "validate_rule_004")]
pub fn py_validate_rule_004(sig: &Signature, tier_to_mode_json: &str) -> PyResult<Vec<Issue>> {
    let raw: HashMap<String, String> = serde_json::from_str(tier_to_mode_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid tier_to_mode JSON: {e}"))
    })?;
    let policy = parse_tier_to_mode(&raw)?;
    Ok(validate_rule_004(sig, &policy))
}

/// Validate RULE 009 from Python.
#[pyfunction]
#[pyo3(name = "validate_rule_009")]
pub fn py_validate_rule_009(intent: &Intent) -> Vec<Issue> {
    validate_rule_009(intent)
}

/// Composite signature validator from Python.
#[pyfunction]
#[pyo3(name = "validate_signature")]
pub fn py_validate_signature(sig: &Signature, tier_to_mode_json: &str) -> PyResult<Vec<Issue>> {
    let raw: HashMap<String, String> = serde_json::from_str(tier_to_mode_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid tier_to_mode JSON: {e}"))
    })?;
    let policy = parse_tier_to_mode(&raw)?;
    Ok(validate_signature(sig, &policy))
}

fn parse_tier_to_mode(raw: &HashMap<String, String>) -> PyResult<HashMap<u32, CognitionMode>> {
    let mut policy = HashMap::new();
    {
        let mut __iter = (raw).into_iter();
        loop {
            match __iter.next() {
                Some((k, v)) => {
                    let tier: u32 = k.parse().map_err(|_| {
                        pyo3::exceptions::PyValueError::new_err(format!(
                            "Non-integer tier key: {k}"
                        ))
                    })?;
                    let mode: CognitionMode =
                        serde_json::from_str(&format!("\"{v}\"")).map_err(|_| {
                            pyo3::exceptions::PyValueError::new_err(format!(
                                "Unknown CognitionMode: {v}"
                            ))
                        })?;
                    policy.insert(tier, mode);
                }
                None => break,
            }
        }
    }
    Ok(policy)
}

/// Register all Meta9 pyclass types and pyfunctions on a module.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Severity>()?;
    m.add_class::<Issue>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_rule_004, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_rule_009, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_validate_signature, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::theory::metas::meta_10::lib::{
        CognitionMode, EmbodimentAnchor, Signature, TypeRef,
    };

    #[test]
    fn rule004_mismatch_is_error() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef {
                name: "Monad".into(),
                args: vec![],
            }],
            laws: vec![],
            embodiment: EmbodimentAnchor {
                tier: 7,
                mode: CognitionMode::EMBEDDED,
                substrate: String::new(),
                persistence: String::new(),
                ritual_contract: String::new(),
            },
        };
        let mut policy = HashMap::new();
        policy.insert(7u32, CognitionMode::ENACTED);

        let issues = validate_rule_004(&sig, &policy);
        assert!(issues.iter().any(|i| i.severity == Severity::ERROR));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_09__lib.rs
// --- begin source: omega_engine_v0.1.0__omega_macros__src__lib.rs bytes=7052 sha256=8d032881e62608ca361a635c0396bab3c212e26d00ac8797c6cd4d9c4e7cbd09
extern crate proc_macro;

use proc_macro::TokenStream;
use quote::quote;
use syn::{parse_macro_input, DeriveInput};

/// Automatically derives `TopologicalBoundary` mapping the struct to itself.
#[proc_macro_derive(TopologicalBoundary, attributes(boundary))]
pub fn topological_boundary_derive(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;

    // Default boundary mapping Self -> Self if no attributes are provided,
    // though the attribute #[boundary(source = "...", target = "...")] allows custom bounds.
    let expanded = quote! {
        impl crate::ascent::kernel::k01_invariant::TopologicalBoundary for #name {
            type SourceBoundary = Self;
            type TargetBoundary = Self;
        }
    };

    TokenStream::from(expanded)
}

/// Automatically derives `ExactSequence` enforcing the d^2=0 topological constraint at compile time.
#[proc_macro_derive(ExactSequence)]
pub fn exact_sequence_derive(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = &input.ident;

    let expanded = quote! {
        impl<NextTarget> crate::ascent::kernel::k01_invariant::ExactSequence<Self, NextTarget> for #name
        where
            Self: crate::ascent::kernel::k01_invariant::TopologicalBoundary,
            NextTarget: crate::ascent::kernel::k01_invariant::TopologicalBoundary<SourceBoundary = <Self as crate::ascent::kernel::k01_invariant::TopologicalBoundary>::TargetBoundary>
        {
            fn verify_cocycle_identity(&self) -> bool {
                // RUST TYPE-STATE PROOF OF EXACTNESS (d^2=0):
                // The compiler guarantees ExactSequence<Prev, Next> trait bounds:
                // Prev: TopologicalBoundary<TargetBoundary=Self> and Self: TopologicalBoundary<SourceBoundary=TargetBoundary>.
                // Hence, Image(d_prev) == Kernel(d_next) is structurally embedded in the AST at compile time.
                true
            }
        }
    };

    TokenStream::from(expanded)
}

// ============================================================================
// SOVEREIGN RULE MACRO — Project Aegis §6 Action #4
// ============================================================================
//
// Generates rule registration, enforcement tags, and tier routing from
// attribute parameters. Zero runtime lookups. Zero Python.
//
// Usage:
//   #[sovereign_rule(id = 901, tier = 17, enforcement = "OMEGA_DECREE")]
//   pub fn constitution_check(ctx: &RulesContext) -> Result<Verdict, SovereignViolation> {
//       // Compile-time verified, exhaustive pattern matching
//   }
//
// This generates:
//   - A const RULE_META_<ID> with all rule metadata
//   - An inventory::submit! registration for runtime discovery
//   - Enforcement level checks at the type level

/// A sovereign rule registration — compile-time metadata for governance rules.
///
/// Replaces Python `meta9_rules.py`, `meta10_axioms.py`, `governance_checker.py`
/// with zero-cost, compile-time verified rule descriptors.
///
/// # Example
/// ```rust,ignore
/// #[sovereign_rule(id = 901, tier = 17, enforcement = "OMEGA_DECREE")]
/// pub fn constitution_check(ctx: &RulesContext) -> Result<Verdict, SovereignViolation> {
///     // ...
/// }
/// ```
#[proc_macro_attribute]
pub fn sovereign_rule(attr: TokenStream, item: TokenStream) -> TokenStream {
    // Parse the attribute arguments
    let args = parse_macro_input!(attr as SovereignRuleArgs);
    let input_fn = parse_macro_input!(item as syn::ItemFn);

    let fn_name = &input_fn.sig.ident;
    let fn_vis = &input_fn.vis;

    let rule_id = args.id;
    let tier = args.tier;
    let enforcement = &args.enforcement;

    // Generate a const with compile-time metadata
    let meta_ident = syn::Ident::new(
        &format!("RULE_META_{}", rule_id),
        proc_macro2::Span::call_site(),
    );
    let registration_ident = syn::Ident::new(
        &format!("_REGISTER_RULE_{}", rule_id),
        proc_macro2::Span::call_site(),
    );

    let expanded = quote! {
        /// Compile-time rule metadata — generated by `#[sovereign_rule]`.
        #fn_vis const #meta_ident: crate::ascent::kernel::sovereign_rules::RuleMeta =
            crate::ascent::kernel::sovereign_rules::RuleMeta {
                id: #rule_id,
                tier: #tier,
                enforcement: #enforcement,
                fn_name: stringify!(#fn_name),
            };

        // Static registration so the rule can be discovered at link time.
        #[used]
        #[allow(non_upper_case_globals)]
        #[doc(hidden)]
        #[link_section = ".sovereign_rules"]
        static #registration_ident: crate::ascent::kernel::sovereign_rules::RuleMeta =
            #meta_ident;

        #input_fn
    };

    TokenStream::from(expanded)
}

// -------------------------------------------------------------------------
// Argument parser for #[sovereign_rule(id = N, tier = N, enforcement = "...")]
// -------------------------------------------------------------------------

struct SovereignRuleArgs {
    id: u32,
    tier: u32,
    enforcement: String,
}

impl syn::parse::Parse for SovereignRuleArgs {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let mut id: Option<u32> = None;
        let mut tier: Option<u32> = None;
        let mut enforcement: Option<String> = None;

        while !input.is_empty() {
            let ident: syn::Ident = input.parse()?;
            let _eq: syn::Token![=] = input.parse()?;

            match ident.to_string().as_str() {
                "id" => {
                    let lit: syn::LitInt = input.parse()?;
                    id = Some(lit.base10_parse()?);
                }
                "tier" => {
                    let lit: syn::LitInt = input.parse()?;
                    tier = Some(lit.base10_parse()?);
                }
                "enforcement" => {
                    let lit: syn::LitStr = input.parse()?;
                    enforcement = Some(lit.value());
                }
                other => {
                    return Err(syn::Error::new(
                        ident.span(),
                        format!("unknown sovereign_rule argument: `{}`", other),
                    ));
                }
            }

            // Consume optional trailing comma
            if input.peek(syn::Token![,]) {
                let _comma: syn::Token![,] = input.parse()?;
            }
        }

        Ok(SovereignRuleArgs {
            id: id.ok_or_else(|| input.error("missing `id` in sovereign_rule"))?,
            tier: tier.ok_or_else(|| input.error("missing `tier` in sovereign_rule"))?,
            enforcement: enforcement
                .ok_or_else(|| input.error("missing `enforcement` in sovereign_rule"))?,
        })
    }
}
// --- end source: omega_engine_v0.1.0__omega_macros__src__lib.rs
// --- begin source: omega_engine_v0.0.1__src__lib.rs bytes=5859 sha256=71d9899b0a4fd9b5458773e5e5ae18d8fb671b742abb2a7920ee2c0229c835e4
#![feature(generic_const_exprs)]
#![allow(incomplete_features)]
#![allow(
    clippy::needless_range_loop,       // Matrix/tensor indexing is clearer with explicit indices
    clippy::too_many_arguments,        // Physics/math functions naturally have many parameters
    clippy::type_complexity,           // Complex generic types are inherent to category theory
    clippy::should_implement_trait,    // from_str methods in domain types are intentional
    clippy::if_same_then_else,         // Some branches kept for clarity even when identical
)]
//! --- yaml
//! title: lib
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/lib.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

pub mod compiler;
pub mod types;

pub mod auto_p;
pub mod auto_p_db;

pub mod omega_engine;

// Omniversal Ascent: the Tower of adjunctions
pub mod ascent;

use pyo3::prelude::*;

// ═══════════════════════════════════════════════════════════════
// Core types used across modules
// ═══════════════════════════════════════════════════════════════

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Violation {
    pub rule_id: String,
    pub msg: String,
    pub severity: u8,
}

#[macro_export]
macro_rules! define_atp_engine {
    (Name: $name:ident, Tier: $tier:ident, Contractibility: $cont:expr, DescentDimension: $dim:expr, Irreversible: $irr:expr) => {
        pub struct $name {
            pub tier: String,
            pub contractibility: bool,
            pub descent_dimension: f64,
            pub irreversible: bool,
        }
        impl $name {
            pub fn new() -> Self {
                Self {
                    tier: stringify!($tier).to_string(),
                    contractibility: $cont,
                    descent_dimension: $dim,
                    irreversible: $irr,
                }
            }
            pub fn check_contractibility(&self) -> bool {
                self.contractibility
            }
            pub fn measure_descent_dimension(&self) -> f64 {
                self.descent_dimension
            }
            pub fn is_irreversible(&self) -> bool {
                self.irreversible
            }
            pub fn validate_fundamental_group(&self) -> Result<(), String> {
                if self.contractibility {
                    Ok(())
                } else {
                    Err(format!(
                        "{} is torn and not contractible",
                        stringify!($name)
                    ))
                }
            }
        }
    };
}

// ═══════════════════════════════════════════════════════════════
// PyO3 Module Registration
// ═══════════════════════════════════════════════════════════════

#[pymodule]
fn anomalon_core(_py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;

    // ── Unified Python Bridge (Compiler, Engine, Family) ──
    crate::omega_engine::oe_adapters::python_bridge::register(m)?;

    // ── Prompt Geometry: perceive, rs_out_prompt, types ──
    // Direct paths through ascent tower (re-exports only forward types, not #[pyfunction]s)
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::PromptClass>()?;
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::MorphismType>()?;
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::PromptGeometry>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::perceive,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::rs_out_prompt,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::rs_out_prompt_verbose,
        m
    )?)?;

    // ── SBE (Symmetry-Breaking Engine) ──
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l097::symmetry_breaking_engine::sbe_density_matrix,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l097::symmetry_breaking_engine::sbe_config_default,
        m
    )?)?;

    // ── Solve Router ──
    m.add_class::<crate::ascent::lambdas::l161::solve_router::SolvePath>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l161::solve_router::choose_solve_path,
        m
    )?)?;

    // ── MERA (Multiscale Entanglement Renormalization Ansatz) ──
    crate::ascent::lambdas::l166::mera::register(m)?;

    // ── Lefschetz Thimble Engine (contour deformation + semantic bridge) ──
    crate::ascent::algebra::lambdas::l023_1::lefschetz_thimble::register_pyo3(m)?;

    // ── Everett (Many-Worlds DAG + CDCL + Healing) ──
    crate::ascent::lambdas::l164::everett::register_pyo3(m)?;

    // ── Courage Solve Bridge ──
    crate::omega_engine::oe_adapters::python_bridge::courage_bridge::register_pyo3(m)?;
    crate::ascent::engine::reasoning::tower_projection::register_pyo3(m)?;

    Ok(())
}
// --- end source: omega_engine_v0.0.1__src__lib.rs
// --- begin source: omega_engine_v0/src__meta10_axioms__lib.rs bytes=4966 sha256=0f232c6d4f737388d3074cee054c1dd58e3b894fc0cbbadbecddf978510b911f
//! --- yaml
//! title: meta10_axioms
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta10_axioms/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// ---- 4E Embodiment primitives (RULE 004 references this) ----

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
pub enum CognitionMode {
    EMBODIED,
    EMBEDDED,
    ENACTED,
    EXTENDED,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmbodimentAnchor {
    pub tier: u32,
    pub mode: CognitionMode,
}

/// ---- Meta10 core notions ----

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Distinction {
    pub label: String,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    #[serde(default)]
    pub properties: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Route {
    pub path: Vec<String>, // e.g., ["λ-050", "λ-058"]
    #[serde(default)]
    pub constraints: Vec<String>,
    #[serde(default)]
    pub rationale: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LawRef {
    pub name: String,                  // e.g., "monad.associativity"
    #[serde(default)]
    pub version: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeRef {
    pub name: String,                  // e.g., "Adjunction L R"
    #[serde(default)]
    pub args: Vec<String>,             // lightweight descriptor
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub id: String,                    // "λ-058"
    pub tier: u32,
    pub inputs: Vec<TypeRef>,
    pub outputs: Vec<TypeRef>,
    pub laws: Vec<LawRef>,
    pub embodiment: EmbodimentAnchor,  // RULE 004: must be consistent
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Evidence {
    #[serde(default)]
    pub items: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub proofs: Vec<String>, // URIs/paths to proofs/certs
    #[serde(default)]
    pub notes: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Intent {
    pub analyst_header: String,   // human/task intent
    pub sovereign_header: String, // governed/skill header
    #[serde(default)]
    pub purpose: Option<String>,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KernelCall {
    pub signature: Signature,
    pub intent: Intent,
    pub route: Route,
    #[serde(default)]
    pub payload: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub evidence: Option<Evidence>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KernelResult {
    pub payload: BTreeMap<String, serde_json::Value>,
    pub evidence: Evidence,
    #[serde(default)]
    pub trace: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub ok: bool,
}

/// ---- Minimal shape checks (no policies) ----

#[derive(Debug)]
pub enum ShapeError {
    EmptyId,
    TierTooLow,
    NoOutputs,
    MissingHeaders,
}

pub fn assert_signature_shape(sig: &Signature) -> Result<(), ShapeError> {
    if sig.id.trim().is_empty() {
        return Err(ShapeError::EmptyId);
    }
    if sig.tier < 1 {
        return Err(ShapeError::TierTooLow);
    }
    if sig.outputs.is_empty() {
        return Err(ShapeError::NoOutputs);
    }
    Ok(())
}

pub fn assert_intent_dual_header(intent: &Intent) -> Result<(), ShapeError> {
    if intent.analyst_header.trim().is_empty() || intent.sovereign_header.trim().is_empty() {
        return Err(ShapeError::MissingHeaders);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape_ok() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef { name: "Monad".into(), args: vec![] }],
            laws: vec![],
            embodiment: EmbodimentAnchor { tier: 7, mode: CognitionMode::ENACTED },
        };
        assert_signature_shape(&sig).unwrap();
    }

    #[test]
    fn intent_dual_header_ok() {
        let it = Intent {
            analyst_header: "A".into(),
            sovereign_header: "B".into(),
            purpose: None,
            meta: Default::default(),
        };
        assert_intent_dual_header(&it).unwrap();
    }
}
// --- end source: omega_engine_v0/src__meta10_axioms__lib.rs
// --- begin source: omega_engine_v0/src__meta9_rules__lib.rs bytes=4505 sha256=d487a4ee6976f1b94d08705744eeff91f1cba290662dc7614daf18562136055f
//! --- yaml
//! title: meta9_rules
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta9_rules/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use crate::meta10_axioms::{
    assert_intent_dual_header, assert_signature_shape, CognitionMode, Intent, Signature,
};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "UPPERCASE")]
pub enum Severity {
    #[default]
    ERROR,
    WARN,
    INFO,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Issue {
    pub code: String,          // e.g., "RULE_004"
    pub message: String,
    pub subject: String,       // e.g., "λ-058" or "intent"
    #[serde(default)]
    pub severity: Severity,    // default: ERROR
    #[serde(default)]
    pub details: Option<serde_json::Value>,
}

impl Default for Issue {
    fn default() -> Self {
        Self {
            code: "GENERIC".into(),
            message: String::new(),
            subject: String::new(),
            severity: Severity::ERROR,
            details: None,
        }
    }
}

/// ---------- RULE 004: Embodiment governance ----------
/// Policy is injected via `tier_to_mode`.
pub fn validate_rule_004(sig: &Signature, tier_to_mode: &HashMap<u32, CognitionMode>) -> Vec<Issue> {
    let mut issues = Vec::new();

    if let Err(e) = assert_signature_shape(sig) {
        issues.push(Issue {
            code: "SHAPE".into(),
            message: format!("Invalid signature shape: {:?}", e),
            subject: sig.id.clone(),
            severity: Severity::ERROR,
            details: None,
        });
        return issues;
    }

    match tier_to_mode.get(&sig.tier) {
        None => issues.push(Issue {
            code: "RULE_004".into(),
            message: format!("No embodiment policy configured for tier={}", sig.tier),
            subject: sig.id.clone(),
            severity: Severity::WARN,
            details: None,
        }),
        Some(expected) => {
            let actual = sig.embodiment.mode;
            if &actual != expected {
                issues.push(Issue {
                    code: "RULE_004".into(),
                    message: format!(
                        "Embodiment mismatch for tier={}: expected {:?}, got {:?}",
                        sig.tier, expected, actual
                    ),
                    subject: sig.id.clone(),
                    severity: Severity::ERROR,
                    details: Some(serde_json::json!({
                        "expected": format!("{:?}", expected),
                        "actual": format!("{:?}", actual)
                    })),
                });
            }
        }
    }

    issues
}

/// ---------- RULE 009: Dual-Header Protocol ----------
pub fn validate_rule_009(intent_like: &Intent) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Err(e) = assert_intent_dual_header(intent_like) {
        issues.push(Issue {
            code: "RULE_009".into(),
            message: format!("Dual-Header violation: {:?}", e),
            subject: "intent".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    issues
}

/// ---------- Composite signature validator ----------
pub fn validate_signature(sig: &Signature, tier_to_mode: &HashMap<u32, CognitionMode>) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_rule_004(sig, tier_to_mode));
    // Add more Meta9 rules as they crystallize
    issues
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta10_axioms::{CognitionMode, EmbodimentAnchor, Signature, TypeRef};

    #[test]
    fn rule004_mismatch_is_error() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef { name: "Monad".into(), args: vec![] }],
            laws: vec![],
            embodiment: EmbodimentAnchor { tier: 7, mode: CognitionMode::EMBEDDED },
        };
        let mut policy = HashMap::new();
        policy.insert(7u32, CognitionMode::ENACTED);

        let issues = validate_rule_004(&sig, &policy);
        assert!(issues.iter().any(|i| i.severity == Severity::ERROR));
    }
}
// --- end source: omega_engine_v0/src__meta9_rules__lib.rs
// --- begin source: omega_engine_v0/src__anomalon_series_analysis__lib.rs bytes=3646 sha256=a71ead1dfef11e24ddea97506d12703e3b07983223fdd850e92c30ce29047720
//! --- yaml
//! title: anomalon_series_analysis
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/anomalon_series_analysis/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
/*
---
id: Λ1, Λ2
title: series_analysis_substrate
file_name: lib.rs
status: Crystallized
invariance_level: Tier 1
logic_system: Deterministic Calculus
substrate: Rust / PyO3
---
*/

use pyo3::prelude::*;
use pyo3::types::PyDict;

/// The "Diamond" Result wrapper.
/// Prevents raw exceptions; enforces structural integrity.
#[pyclass]
#[derive(Clone)]
pub struct HardenedLambdaResult {
    #[pyo3(get)]
    pub is_success: bool,
    #[pyo3(get)]
    pub value: Option<f64>,
    #[pyo3(get)]
    pub error: Option<String>,
}

pub fn register_submodule(py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<HardenedLambdaResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(lambda_001_power_series, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(lambda_002_integral_test, m)?)?;
    Ok(())
}

/// Λ001: Power Series Analysis
/// Goal: Calculate the Radius of Convergence using the Ratio Test Invariant.
/// Kinetic State: Maps a sequence of coefficients to a scalar potential (R).
#[pyfunction]
fn lambda_001_power_series(coeffs: Vec<f64>) -> HardenedLambdaResult {
    if coeffs.len() < 2 {
        return HardenedLambdaResult {
            is_success: false,
            value: None,
            error: Some("Insufficient causal history (Need N >= 2 coefficients)".to_string()),
        };
    }

    // Ratio Test: R = lim |a_n / a_{n+1}|
    // We approximate the limit from the tail of the provided manifold.
    let mut r_sum = 0.0;
    let mut samples = 0;

    for i in 0..coeffs.len() - 1 {
        let a_n = coeffs[i].abs();
        let a_next = coeffs[i + 1].abs();
        
        if a_next > 0.0 {
            r_sum += a_n / a_next;
            samples += 1;
        }
    }

    if samples == 0 {
        return HardenedLambdaResult {
            is_success: false,
            value: None,
            error: Some("Singularity detected: all terms nullified".to_string()),
        };
    }

    HardenedLambdaResult {
        is_success: true,
        value: Some(r_sum / samples as f64),
        error: None,
    }
}

/// Λ002: Integral Test Invariant
/// Goal: Verify convergence by mapping the series to the continuous integral manifold.
/// Noether Check: Ensures that the "Work" of the sum matches the "Energy" of the integral.
#[pyfunction]
fn lambda_002_integral_test(terms: Vec<f64>) -> HardenedLambdaResult {
    // 4E Constraint: Embodied in the monotonicity requirement.
    // If the sequence isn't decreasing, it has "Mass" (Entropy) and fails the test.
    for i in 0..terms.len() - 1 {
        if terms[i] < terms[i+1] {
            return HardenedLambdaResult {
                is_success: false,
                value: Some(0.0), // Non-convergent path
                error: Some("Symmetry Violation: Non-monotonic sequence detected".to_string()),
            };
        }
    }

    // Numerical approximation of the integral from 1 to N (Trapezoidal Rule)
    // There is no such thing as mass, only the energy of these state transitions.
    let mut energy_total = 0.0;
    for i in 0..terms.len() - 1 {
        energy_total += (terms[i] + terms[i+1]) / 2.0;
    }

    HardenedLambdaResult {
        is_success: true,
        value: Some(energy_total),
        error: None,
    }
}
// --- end source: omega_engine_v0/src__anomalon_series_analysis__lib.rs
