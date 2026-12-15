use crate::obstruction_engine::generators::CandidateGenerator;
use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use nalgebra::DMatrix;

fn edge_endpoints_from_incidence(
    b: &DMatrix<f64>,
    edge: usize,
) -> Option<(usize, usize, f64, f64)> {
    let mut endpoints = Vec::new();

    for v in 0..b.ncols() {
        let val = b[(edge, v)];
        if val != 0.0 {
            endpoints.push((v, val));
        }
    }

    if endpoints.len() == 2 {
        Some((
            endpoints[0].0,
            endpoints[1].0,
            endpoints[0].1,
            endpoints[1].1,
        ))
    } else {
        None
    }
}

pub struct DeterministicEdgeGenerator;

impl CandidateGenerator<(FinitePosetGraph, Vec<f64>), (FinitePosetGraph, Vec<f64>)>
    for DeterministicEdgeGenerator
{
    fn generate(&self, state: &(FinitePosetGraph, Vec<f64>)) -> Vec<(FinitePosetGraph, Vec<f64>)> {
        let graph = &state.0;
        let tau = &state.1;
        let edge_count = graph.edges().len();
        let vertex_count = graph.num_nodes();

        if tau.len() != edge_count {
            return Vec::new();
        }

        let b = match incidence_matrix(vertex_count, graph.edges()) {
            Ok(b) => b,
            Err(_) => return Vec::new(),
        };

        let mut candidates = Vec::new();

        for edge in 0..edge_count {
            let Some((v_left, v_right, b_left, b_right)) = edge_endpoints_from_incidence(&b, edge)
            else {
                continue;
            };

            let mut f = vec![0.0; vertex_count];
            f[v_left] += b_left.signum();
            f[v_right] -= b_right.signum();

            let mean = f.iter().sum::<f64>() / vertex_count as f64;
            for v in &mut f {
                *v -= mean;
            }

            let Ok(exact) = compute_exact_from_potential(graph, &f) else {
                continue;
            };
            let harmonic = compute_residual(tau, &exact);

            candidates.push((graph.clone(), harmonic));
        }

        candidates
    }
}
