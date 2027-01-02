//! --- yaml
//! title: universal_language_bounds
//! file_name: universal_language_bounds.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/universal_language_bounds.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Computer Science Topos Theory
//! substrate: Rust
//! content_hash: 49cba0cc769bbda9487638645e69a3ebcc35c83f10ecd290fa5fb0789e1936be
//! version: 1
//! ---

use pyo3::prelude::*;

/// Evaluates the geometric logic limits required for a native Autopoietic Language compiler.
#[pyfunction]
pub fn calculate_compiler_topology(
    syntax_geometry: f64,
    logic_contradiction: f64,
    topos_limit: f64,
) -> (f64, f64) {
    let topos_tear = if syntax_geometry > topos_limit {
        syntax_geometry - topos_limit
    } else {
        0.0
    };

    let logic_tear = if logic_contradiction > 0.0 {
        logic_contradiction // Any logic error inherently tears the topos constraint
    } else {
        0.0
    };

    (topos_tear, logic_tear)
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct CompilerVerdict {
    #[pyo3(get)]
    pub is_geometrically_valid: bool,
    #[pyo3(get)]
    pub is_infallible: bool,
}

#[pymethods]
impl CompilerVerdict {
    #[new]
    fn new(topos_tear: f64, logic_tear: f64) -> Self {
        CompilerVerdict {
            is_geometrically_valid: topos_tear == 0.0,
            is_infallible: logic_tear == 0.0,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CompilerVerdict(geometry_valid={}, infallible={})",
            self.is_geometrically_valid, self.is_infallible
        )
    }
}

#[pyfunction]
pub fn evaluate_autop_compiler(
    syntax_geometry: f64,
    logic_contradiction: f64,
    topos_limit: f64,
) -> CompilerVerdict {
    let (topos_tear, logic_tear) =
        calculate_compiler_topology(syntax_geometry, logic_contradiction, topos_limit);
    CompilerVerdict::new(topos_tear, logic_tear)
}
