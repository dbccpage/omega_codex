
use std::collections::HashMap;

use itertools::iproduct;

use super::super::autopoietic_iterator::{
    make_alternating_section, make_planted_frustration, make_planted_frustration_section,
    make_ring, make_torus, run_autopoietic_iterator, IteratorConfig, SubdivisionMode,
};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};
use super::coarse_graining::coarse_grain;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum TopologyClass {
    OddRing,
    Torus,
    PlantedFrustration,
}

impl std::fmt::Display for TopologyClass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TopologyClass::OddRing => write!(f, "OddRing"),
            TopologyClass::Torus => write!(f, "Torus"),
            TopologyClass::PlantedFrustration => write!(f, "PlantedFrust"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct UniversalityDataPoint {
    pub topology: TopologyClass,
    pub n_vertices: usize,
    pub n_edges: usize,
    pub beta1: usize,
    pub floor_a: f64,
    pub floor_b: f64,
    pub relative_defect: f64,
    pub density_a: f64,
    pub density_b: f64,
    pub per_cycle_a: f64,
    pub steps_a: usize,
    pub steps_b: usize,
    pub both_converged: bool,
}

fn make_topology(class: TopologyClass, size_param: usize) -> (FinitePoset, Section) {
    match class {
        TopologyClass::OddRing => {
            let n = if size_param % 2 == 0 {
                size_param + 1
            } else {
                size_param
            };
            let poset = make_ring(n);
            let section = make_alternating_section(n);
            (poset, section)
        }
        TopologyClass::Torus => {
            let side = size_param.max(3);
            let poset = make_torus(side, side);
            let values: HashMap<String, f64> = poset
                .nodes
                .iter()
                .enumerate()
                .map(|(i, node)| (node.clone(), if i % 2 == 0 { 1.0 } else { -1.0 }))
                .collect();
            let section = Section { values };
            (poset, section)
        }
        TopologyClass::PlantedFrustration => {
            let chain_len = size_param.max(4);
            let cycle_len = 5; // fixed odd cycle
            let poset = make_planted_frustration(chain_len, cycle_len);
            let section = make_planted_frustration_section(chain_len, cycle_len);
            (poset, section)
        }
    }
}

fn full_convergence_config() -> IteratorConfig {
    IteratorConfig {
        max_steps: 2000,
        subdivide_threshold: 1.0,
        convergence_tol: 1e-14,
        enable_subdivision: false,
        subdivision_mode: SubdivisionMode::default(),
    }
}

pub fn measure_universality_point(
    class: TopologyClass,
    size_param: usize,
) -> UniversalityDataPoint {
    let (poset, section) = make_topology(class, size_param);
    let config = full_convergence_config();

    let n_vertices = poset.nodes.len();
    let n_edges = poset.covering_edges.len();
    let beta1 = n_edges.saturating_sub(n_vertices) + 1; // assume connected

    let evolved_a = run_autopoietic_iterator(poset.clone(), section.clone(), &config);
    let cg_a = coarse_grain(&evolved_a.final_poset, &evolved_a.final_section);
    let floor_a = CoboundaryNorm::compute_l1_rigidity(&cg_a.coarse_poset, &cg_a.coarse_section);
    let steps_a = evolved_a.steps.len();

    let cg_b = coarse_grain(&poset, &section);
    let evolved_b = run_autopoietic_iterator(
        cg_b.coarse_poset.clone(),
        cg_b.coarse_section.clone(),
        &config,
    );
    let floor_b =
        CoboundaryNorm::compute_l1_rigidity(&evolved_b.final_poset, &evolved_b.final_section);
    let steps_b = evolved_b.steps.len();

    let denom = floor_a.max(floor_b).max(1e-15);
    let relative_defect = (floor_a - floor_b).abs() / denom;

    let density_a = if n_edges > 0 {
        floor_a / n_edges as f64
    } else {
        0.0
    };
    let density_b = if n_edges > 0 {
        floor_b / n_edges as f64
    } else {
        0.0
    };
    let per_cycle_a = if beta1 > 0 {
        floor_a / beta1 as f64
    } else {
        0.0
    };

    let both_converged = evolved_a.converged && evolved_b.converged;

    UniversalityDataPoint {
        topology: class,
        n_vertices,
        n_edges,
        beta1,
        floor_a,
        floor_b,
        relative_defect,
        density_a,
        density_b,
        per_cycle_a,
        steps_a,
        steps_b,
        both_converged,
    }
}

pub fn universality_sweep(sizes: &[usize]) -> Vec<UniversalityDataPoint> {
    let classes = [
        TopologyClass::OddRing,
        TopologyClass::Torus,
        TopologyClass::PlantedFrustration,
    ];

    iproduct!(classes.iter(), sizes.iter())
        .map(|(&class, &size)| measure_universality_point(class, size))
        .collect()
}

#[derive(Debug, Clone)]
pub struct UniversalityAnalysis {
    pub density_convergence: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    pub per_cycle_convergence: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    pub defect_scaling: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    pub density_spread: f64,
    pub per_cycle_spread: f64,
}

pub fn analyze_universality(points: &[UniversalityDataPoint]) -> UniversalityAnalysis {
    let classes = [
        TopologyClass::OddRing,
        TopologyClass::Torus,
        TopologyClass::PlantedFrustration,
    ];

    let mut density_convergence = Vec::new();
    let mut per_cycle_convergence = Vec::new();
    let mut defect_scaling = Vec::new();

    let mut final_densities: Vec<f64> = Vec::new();
    let mut final_per_cycles: Vec<f64> = Vec::new();

    for &class in &classes {
        let class_points: Vec<&UniversalityDataPoint> =
            points.iter().filter(|p| p.topology == class).collect();

        let densities: Vec<(usize, f64)> = class_points
            .iter()
            .map(|p| (p.n_vertices, p.density_a))
            .collect();

        let per_cycles: Vec<(usize, f64)> = class_points
            .iter()
            .map(|p| (p.n_vertices, p.per_cycle_a))
            .collect();

        let defects: Vec<(usize, f64)> = class_points
            .iter()
            .map(|p| (p.n_vertices, p.relative_defect))
            .collect();

        if let Some(last) = densities.last() {
            final_densities.push(last.1);
        }
        if let Some(last) = per_cycles.last() {
            final_per_cycles.push(last.1);
        }

        density_convergence.push((class, densities));
        per_cycle_convergence.push((class, per_cycles));
        defect_scaling.push((class, defects));
    }

    let density_spread = compute_spread(&final_densities);
    let per_cycle_spread = compute_spread(&final_per_cycles);

    UniversalityAnalysis {
        density_convergence,
        per_cycle_convergence,
        defect_scaling,
        density_spread,
        per_cycle_spread,
    }
}

fn compute_spread(values: &[f64]) -> f64 {
    if values.len() < 2 {
        return 0.0;
    }
    let mean: f64 = values.iter().sum::<f64>() / values.len() as f64;
    if mean.abs() < 1e-15 {
        return 0.0;
    }
    let variance: f64 =
        values.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / values.len() as f64;
    variance.sqrt() / mean.abs()
}
