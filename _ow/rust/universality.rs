// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__universality.rs bytes=10285 sha256=be2d8745683c598a85a081c024b18a75b778234397e261f77dfbc1f3f9e29fcf
//! Universality Search -- Topology-Independent Invariants
//!
//! This module searches for universal RG invariants that are independent
//! of the specific topology. It sweeps across different topology classes
//! (odd rings, tori, planted frustration) and system sizes to identify
//! quantities that converge to topology-independent values.

use std::collections::HashMap;

use itertools::iproduct;

use super::super::autopoietic_iterator::{
    make_alternating_section, make_planted_frustration, make_planted_frustration_section,
    make_ring, make_torus, run_autopoietic_iterator, IteratorConfig, SubdivisionMode,
};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};
use super::coarse_graining::coarse_grain;

/// A topology class for the universality sweep.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum TopologyClass {
    /// Odd ring (H1 = Z2, guaranteed frustration).
    OddRing,
    /// Torus (H1 = Z^2, richer topology).
    Torus,
    /// Planted frustration: bipartite chain + odd cycle.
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

/// Result of a single universality measurement at one (topology, size).
#[derive(Debug, Clone)]
pub struct UniversalityDataPoint {
    pub topology: TopologyClass,
    /// Effective system size (number of vertices).
    pub n_vertices: usize,
    /// Number of edges.
    pub n_edges: usize,
    /// Betti number beta_1 = E - V + 1 (for connected graph).
    pub beta1: usize,
    /// l1 floor after full convergence via Path A (evolve -> coarse).
    pub floor_a: f64,
    /// l1 floor after full convergence via Path B (coarse -> evolve).
    pub floor_b: f64,
    /// Commutativity defect: |floor_a - floor_b| / max(floor_a, floor_b).
    pub relative_defect: f64,
    /// Per-edge defect density: floor / n_edges (after Path A).
    pub density_a: f64,
    /// Per-edge defect density after Path B.
    pub density_b: f64,
    /// Per-cycle defect: floor / beta_1 (defect per topological hole).
    pub per_cycle_a: f64,
    /// Steps to converge on Path A.
    pub steps_a: usize,
    /// Steps to converge on Path B.
    pub steps_b: usize,
    /// Whether both paths converged.
    pub both_converged: bool,
}

/// Generate a (poset, section) pair for a given topology class and size parameter.
fn make_topology(class: TopologyClass, size_param: usize) -> (FinitePoset, Section) {
    match class {
        TopologyClass::OddRing => {
            // Ensure odd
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
            // Use size_param as side length for a square torus.
            // Torus always has H1 = Z2 regardless of parity.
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
            // Chain of `size_param` nodes + odd cycle of length 5 attached at v0.
            let chain_len = size_param.max(4);
            let cycle_len = 5; // fixed odd cycle
            let poset = make_planted_frustration(chain_len, cycle_len);
            let section = make_planted_frustration_section(chain_len, cycle_len);
            (poset, section)
        }
    }
}

/// Full-convergence config: high step budget, tight tolerance.
fn full_convergence_config() -> IteratorConfig {
    IteratorConfig {
        max_steps: 2000,
        subdivide_threshold: 1.0,
        convergence_tol: 1e-14,
        enable_subdivision: false,
        subdivision_mode: SubdivisionMode::default(),
    }
}

/// Run a single universality measurement for a given topology and size.
pub fn measure_universality_point(
    class: TopologyClass,
    size_param: usize,
) -> UniversalityDataPoint {
    let (poset, section) = make_topology(class, size_param);
    let config = full_convergence_config();

    let n_vertices = poset.nodes.len();
    let n_edges = poset.covering_edges.len();
    let beta1 = n_edges.saturating_sub(n_vertices) + 1; // assume connected

    // PATH A: evolve fine -> coarse-grain -> measure floor
    let evolved_a = run_autopoietic_iterator(poset.clone(), section.clone(), &config);
    let cg_a = coarse_grain(&evolved_a.final_poset, &evolved_a.final_section);
    let floor_a = CoboundaryNorm::compute_l1_rigidity(&cg_a.coarse_poset, &cg_a.coarse_section);
    let steps_a = evolved_a.steps.len();

    // PATH B: coarse-grain -> evolve coarse -> measure floor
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

/// Run the full universality sweep across topology classes and sizes.
/// Returns all data points for analysis.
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

/// Analyze a set of universality data points for cross-topology invariants.
#[derive(Debug, Clone)]
pub struct UniversalityAnalysis {
    /// Per-topology: does the per-edge density converge as N -> infinity?
    pub density_convergence: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    /// Per-topology: does the per-cycle defect converge?
    pub per_cycle_convergence: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    /// Per-topology: does the RG defect -> 0 as N -> infinity?
    pub defect_scaling: Vec<(TopologyClass, Vec<(usize, f64)>)>,
    /// Cross-topology: do densities converge to the same value?
    pub density_spread: f64,
    /// Cross-topology: do per-cycle defects converge to the same value?
    pub per_cycle_spread: f64,
}

/// Compute universality analysis from sweep results.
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

        // Record the largest-N density for cross-topology comparison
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

    // Cross-topology spread: std dev of final densities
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

/// Compute the coefficient of variation (std_dev / mean) of a set of values.
/// Returns 0.0 if mean is near zero or fewer than 2 values.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__universality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__universality.rs bytes=7545 sha256=dab7c4d94ad062312061aab8ce410c0d59b0d729bf4952875298630b6b7eb74c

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__universality.rs
