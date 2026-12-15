#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Observer {
    pub scope: Vec<String>,
    pub interior_edges: Vec<(String, String)>,
    pub boundary_edges: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ObserverGeometryKind {
    ReL1,
    L2Diffusive,
    MixedL21,
    QuantumTrace,
    ExperimentalTransport,
    Custom(String),
}

#[derive(Debug, Clone)]
pub struct ObserverGeometry {
    pub kind: ObserverGeometryKind,
    pub eps: f64,
    pub r_cl_max: f64,
}

impl ObserverGeometry {
    pub fn default_l1() -> Self {
        Self {
            kind: ObserverGeometryKind::ReL1,
            eps: 1e-9,
            r_cl_max: 1.0,
        }
    }
}

pub struct ObserverContext {
    pub view: Option<Observer>,
    pub geometry: ObserverGeometry,
}

use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

pub fn restrict_omega_to_observer(
    observer: &Observer,
    graph: &FinitePosetGraph,
    omega: &[f64],
) -> Result<Vec<f64>, String> {
    let edges = graph.edges();

    if omega.len() != edges.len() {
        return Err("omega length mismatch".into());
    }

    let boundary: std::collections::HashSet<_> = observer.boundary_edges.iter().cloned().collect();

    let interior: std::collections::HashSet<_> = observer.interior_edges.iter().cloned().collect();

    let mut out = Vec::new();

    for (i, &(u, v)) in edges.iter().enumerate() {
        let src_name = graph.nodes()[u].to_string();
        let dst_name = graph.nodes()[v].to_string();
        let key = (src_name, dst_name);

        if boundary.contains(&key) || interior.contains(&key) {
            out.push(omega[i]);
        }
    }

    Ok(out)
}
