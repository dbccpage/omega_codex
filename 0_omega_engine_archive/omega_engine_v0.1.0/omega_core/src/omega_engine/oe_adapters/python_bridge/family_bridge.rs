//! --- yaml
//! title: family_py_bridge
//! file_name: family_py_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/family_py_bridge.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 557a240f568cf8cbe48f0377dd4f9b5aec0ca017b04290bb902d7c6f1f30d50a
//! version: 2
//! ---
//!
//! # Family PyO3 Bridge
//!
//! `#[pyclass]` wrappers for family types, following the JSON-at-boundary
//! pattern established by `omega_engine_py_bridge.rs`.

use pyo3::prelude::*;
use std::path::PathBuf;

use crate::omega_engine::family_parser::FamilyParser;
use crate::omega_engine::skill_representation::RepresentationScanner;
use crate::omega_engine::unified_registry::UnifiedRegistry;

// ---------------------------------------------------------------------------
// 1. PySkillFamily — Python-visible family descriptor
// ---------------------------------------------------------------------------

/// Python wrapper for a SkillFamily.
///
/// Usage from Python:
/// ```python
/// from anomalon_core import PySkillFamily
/// family = PySkillFamily("code-quality", "Code quality enforcement")
/// ```
#[pyclass]
#[derive(Debug, Clone)]
pub struct PySkillFamily {
    #[pyo3(get)]
    pub id: String,
    #[pyo3(get)]
    pub description: String,
    #[pyo3(get)]
    pub active_member_count: usize,
    #[pyo3(get)]
    pub constraint_count: usize,
    #[pyo3(get)]
    pub propagation_rule_count: usize,
    // Internal data for method calls
    active_member_ids: Vec<String>,
    propagation_targets_cache: std::collections::HashMap<String, Vec<String>>,
}

#[pymethods]
impl PySkillFamily {
    #[new]
    fn new(id: String, description: String) -> Self {
        Self {
            id,
            description,
            active_member_count: 0,
            constraint_count: 0,
            propagation_rule_count: 0,
            active_member_ids: Vec::new(),
            propagation_targets_cache: std::collections::HashMap::new(),
        }
    }

    /// Get active member IDs as a list.
    fn active_members(&self) -> Vec<String> {
        self.active_member_ids.clone()
    }

    /// Check if a skill is an active member of this family.
    fn contains(&self, skill_id: &str) -> bool {
        self.active_member_ids.iter().any(|m| m == skill_id)
    }

    /// Get propagation targets for a skill.
    fn get_propagation_targets(&self, skill_id: &str) -> Vec<String> {
        self.propagation_targets_cache
            .get(skill_id)
            .cloned()
            .unwrap_or_default()
    }

    fn __repr__(&self) -> String {
        format!(
            "PySkillFamily(id='{}', members={}, constraints={})",
            self.id, self.active_member_count, self.constraint_count
        )
    }
}

impl From<&crate::omega_engine::family_category::SkillFamily> for PySkillFamily {
    fn from(family: &crate::omega_engine::family_category::SkillFamily) -> Self {
        let active_ids = family
            .active_member_ids()
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>();
        let mut cache = std::collections::HashMap::new();
        for id in &active_ids {
            cache.insert(id.clone(), family.get_propagation_targets(id));
        }

        Self {
            id: family.id.clone(),
            description: family.description.clone(),
            active_member_count: active_ids.len(),
            constraint_count: family.constraints.len(),
            propagation_rule_count: family.propagation_rules.len(),
            active_member_ids: active_ids,
            propagation_targets_cache: cache,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. PyUnifiedRegistry — Python-visible registry
// ---------------------------------------------------------------------------

/// Python wrapper for the UnifiedRegistry.
///
/// Usage from Python:
/// ```python
/// from anomalon_core import PyUnifiedRegistry
/// registry = PyUnifiedRegistry("/path/to/project")
/// report_json = registry.load()
/// families_json = registry.list_families()
/// ```
#[pyclass]
pub struct PyUnifiedRegistry {
    registry: UnifiedRegistry,
}

#[pymethods]
impl PyUnifiedRegistry {
    #[new]
    fn new(root: &str) -> Self {
        Self {
            registry: UnifiedRegistry::new(PathBuf::from(root).as_path()),
        }
    }

    /// Load registry from disk. Returns JSON report.
    fn load(&mut self) -> PyResult<String> {
        let report = self.registry.load_from_disk().map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("Registry load failed: {e}"))
        })?;

        let result = serde_json::json!({
            "agents_loaded": report.agents_loaded,
            "families_loaded": report.families_loaded,
            "representations_found": report.representations_found,
            "warnings": report.warnings,
        });

        serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// List all families. Returns JSON array of family descriptors.
    fn list_families(&self) -> PyResult<String> {
        let families: Vec<serde_json::Value> = self
            .registry
            .families
            .iter()
            .map(|(id, f)| {
                serde_json::json!({
                    "id": id,
                    "description": f.family.description,
                    "active_members": f.family.active_member_ids(),
                    "constraint_count": f.family.constraints.len(),
                    "propagation_rule_count": f.family.propagation_rules.len(),
                })
            })
            .collect();

        serde_json::to_string(&families).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// Get families for a skill. Returns JSON array of family IDs.
    fn get_families_for_skill(&self, skill_id: &str) -> PyResult<String> {
        let families = self.registry.get_families_for_skill(skill_id);
        serde_json::to_string(&families).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// Get propagation targets for a skill. Returns JSON array of skill IDs.
    fn get_propagation_targets(&self, skill_id: &str) -> PyResult<String> {
        let targets = self.registry.get_propagation_targets(skill_id);
        serde_json::to_string(&targets).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// Get all representations for a skill. Returns JSON array.
    fn get_representations(&self, skill_id: &str) -> PyResult<String> {
        let reprs: Vec<serde_json::Value> = self
            .registry
            .get_representations(skill_id)
            .iter()
            .map(|r| {
                serde_json::json!({
                    "kind": r.kind_label(),
                    "path": r.path().to_string_lossy(),
                    "is_canonical": r.is_canonical(),
                })
            })
            .collect();

        serde_json::to_string(&reprs).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// Validate the registry for consistency issues. Returns JSON array of issues.
    fn validate(&self) -> PyResult<String> {
        let issues = self.registry.validate();
        serde_json::to_string(&issues).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    /// Run UROS pipeline on a single file. Returns JSON verification result.
    fn uros_pipeline(&self, path: &str) -> PyResult<String> {
        let verified = self
            .registry
            .uros_pipeline(PathBuf::from(path).as_path())
            .map_err(|e| {
                pyo3::exceptions::PyRuntimeError::new_err(format!("UROS pipeline failed: {e}"))
            })?;

        let result = serde_json::json!({
            "path": verified.routed.signed.raw.path.to_string_lossy(),
            "tier": verified.routed.signed.tier,
            "role": format!("{:?}", verified.routed.signed.role),
            "status": format!("{:?}", verified.routed.signed.status),
            "families": verified.routed.families,
            "coboundary_norm": verified.coboundary_norm,
            "violations": verified.violations,
            "is_consistent": verified.coboundary_norm < 1e-10,
        });

        serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })
    }

    fn __repr__(&self) -> String {
        format!(
            "PyUnifiedRegistry(agents={}, families={}, representations={})",
            self.registry.agents.len(),
            self.registry.families.len(),
            self.registry.representations.total_representations(),
        )
    }
}

// ---------------------------------------------------------------------------
// 3. Standalone Functions
// ---------------------------------------------------------------------------

/// Parse family_registry.md and return all families as JSON.
///
/// Python: `from anomalon_core import py_parse_family_registry`
#[pyfunction]
pub fn py_parse_family_registry(registry_path: &str) -> PyResult<String> {
    let parser = FamilyParser::new(PathBuf::from(registry_path).as_path());
    let families = parser.parse_all().map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Family parsing failed: {e}"))
    })?;

    let result: Vec<serde_json::Value> = families
        .iter()
        .map(|f| {
            serde_json::json!({
                "id": f.id,
                "description": f.description,
                "members": f.members.iter().map(|m| {
                    serde_json::json!({
                        "skill_id": m.skill_id,
                        "status": format!("{:?}", m.status),
                        "is_active": m.status.is_active(),
                    })
                }).collect::<Vec<_>>(),
                "active_member_ids": f.active_member_ids(),
                "constraints": f.constraints.iter().map(|c| {
                    serde_json::json!({
                        "id": c.id,
                        "description": c.description,
                        "severity": c.severity.to_string(),
                    })
                }).collect::<Vec<_>>(),
                "propagation_rules": f.propagation_rules.iter().map(|r| {
                    serde_json::json!({
                        "pattern": r.pattern,
                        "example": r.example,
                        "targets": r.targets,
                        "targets_all": r.targets_all(),
                    })
                }).collect::<Vec<_>>(),
                "related_skills": f.related_skills,
            })
        })
        .collect();

    serde_json::to_string(&result).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

/// Scan skill representations from disk. Returns JSON summary.
///
/// Python: `from anomalon_core import py_scan_representations`
#[pyfunction]
pub fn py_scan_representations(project_root: &str) -> PyResult<String> {
    let scanner = RepresentationScanner::new(PathBuf::from(project_root).as_path());
    let map = scanner.scan_all();

    let mut skills_data: Vec<serde_json::Value> = Vec::new();
    for (skill_id, reprs) in &map.representations {
        let repr_data: Vec<serde_json::Value> = reprs
            .iter()
            .map(|r| {
                serde_json::json!({
                    "kind": r.kind_label(),
                    "path": r.path().to_string_lossy(),
                    "is_canonical": r.is_canonical(),
                })
            })
            .collect();
        skills_data.push(serde_json::json!({
            "skill_id": skill_id,
            "representations": repr_data,
            "count": reprs.len(),
        }));
    }

    let result = serde_json::json!({
        "total_skills": map.skill_count(),
        "total_representations": map.total_representations(),
        "multi_repr_count": map.multi_repr_skills().len(),
        "skills": skills_data,
    });

    serde_json::to_string(&result).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
    })
}

// ---------------------------------------------------------------------------
// 4. Module Registration
// ---------------------------------------------------------------------------

/// Register family bridge types with the PyO3 module.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PySkillFamily>()?;
    m.add_class::<PyUnifiedRegistry>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_parse_family_registry, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_scan_representations, m)?)?;
    Ok(())
}
