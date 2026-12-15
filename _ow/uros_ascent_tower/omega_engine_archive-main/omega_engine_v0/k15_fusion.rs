//! --- yaml
//! title: k15_fusion
//! file_name: k15_fusion.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/k15_fusion.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;

/// A viewpoint from a specific agent.
#[pyclass]
#[derive(Clone, Debug)]
pub struct Perspective {
    #[pyo3(get, set)]
    pub agent_name: String,
    #[pyo3(get, set)]
    pub content: String,
    #[pyo3(get, set)]
    pub confidence: f64,
}

#[pymethods]
impl Perspective {
    #[new]
    fn new(agent_name: String, content: String, confidence: f64) -> Self {
        Perspective {
            agent_name,
            content,
            confidence,
        }
    }
}

/// The Colimit object.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FusedResult {
    #[pyo3(get, set)]
    pub synthesis: String,
    #[pyo3(get, set)]
    pub conflicts_resolved: Vec<String>,
    #[pyo3(get, set)]
    pub coherence_score: f64,
}

#[pymethods]
impl FusedResult {
    #[new]
    fn new(synthesis: String, conflicts_resolved: Vec<String>, coherence_score: f64) -> Self {
        FusedResult {
            synthesis,
            conflicts_resolved,
            coherence_score,
        }
    }
}

/// Fuses multiple perspectives into a single "Truth" object.
#[pyfunction]
pub fn fuse(perspectives: Vec<Bound<'_, Perspective>>) -> PyResult<FusedResult> {
    if perspectives.is_empty() {
        return Ok(FusedResult {
            synthesis: String::new(),
            conflicts_resolved: vec![],
            coherence_score: 0.0,
        });
    }

    let perspective_refs: Vec<_> = perspectives.iter().map(|p| p.borrow()).collect();

    // Find key agents
    let sentinel = perspective_refs.iter().find(|p| p.agent_name == "Sentinel");
    let jester = perspective_refs.iter().find(|p| p.agent_name == "Jester");
    let monkey = perspective_refs.iter().find(|p| p.agent_name == "Monkey");

    let mut synthesis = String::new();
    let mut resolved = Vec::new();
    let mut score = 0.0;

    if let Some(s) = sentinel {
        synthesis = s.content.clone();
        score = s.confidence;
        resolved.push("Sentinel Authority Used".to_string());
    } else if let (Some(m), Some(j)) = (monkey, jester) {
        // Dialectic Synthesis
        synthesis = format!("Refined({}) owing to Critique({})", m.content, j.content);
        score = (m.confidence + j.confidence) / 2.0;
        resolved.push("Monkey interpretation constrained by Jester".to_string());
    } else if let Some(m) = monkey {
        synthesis = m.content.clone();
        score = m.confidence;
        resolved.push("Raw Monkey Output".to_string());
    } else {
        // Generic averaging
        let contents: Vec<&str> = perspective_refs.iter().map(|p| p.content.as_str()).collect();
        synthesis = contents.join(" + ");
        score = perspective_refs.iter().map(|p| p.confidence).sum::<f64>() / perspective_refs.len() as f64;
    }

    Ok(FusedResult {
        synthesis,
        conflicts_resolved: resolved,
        coherence_score: score,
    })
}
