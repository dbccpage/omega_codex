use crate::obstruction_engine::observables::hodge_diagnostics::CoreDiagnostics;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

#[derive(Debug)]
pub enum Topology {
    Graph(FinitePosetGraph),
    Independent { num_edges: usize },
}

impl Topology {
    pub fn num_edges(&self) -> usize {
        match self {
            Topology::Graph(g) => g.edges().len(),
            Topology::Independent { num_edges } => *num_edges,
        }
    }
}

pub struct QuotientDecomposition {
    pub exact: Vec<f64>,
    pub irreducible: Vec<f64>,
    pub vertex_potential: Vec<f64>,
}

pub struct HarmonicDecomposition {
    pub exact: Vec<f64>,
    pub vertex_potential: Vec<f64>,
    pub harmonic: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct L1HodgeCoreOutput {
    pub f_star: Vec<f64>,
    pub delta_exact: Vec<f64>,
    pub delta_irr: Vec<f64>,
    pub dual_witness: Vec<f64>,
    pub diagnostics: CoreDiagnostics,
}
