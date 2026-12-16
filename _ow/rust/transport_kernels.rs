// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__transport_kernels.rs bytes=6512 sha256=fce9e63dc3b3c64bee5f23b280b9e14b9077189bc11b61651d1b3890b54157d1
//! Transport Kernels for RG Fixed-Point Search
//!
//! A transport kernel determines how defect mass moves between neighbors
//! during the autopoietic iteration. This module provides several kernel
//! options and tools for analyzing their sensitivity.

use super::super::autopoietic_iterator::{IterationResult, IterationStep, IteratorConfig};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};

/// A transport kernel determines how defect mass moves between neighbors.
#[derive(Debug, Clone, Copy)]
pub enum TransportKernel {
    /// Median of neighbors (l1-optimal, W1 transport).
    Median,
    /// Mean of neighbors (l2-optimal, heat equation).
    Mean,
    /// Fractional blend: (1-f)*self + f*median(neighbors).
    Fractional(f64),
    /// Minimize l1 curvature change: pick the neighbor value that
    /// minimizes the change in total coboundary at this vertex.
    MinCurvatureChange,
}

/// Optimize a single vertex using the given transport kernel.
fn optimize_vertex_with_kernel(
    vertex: &str,
    poset: &FinitePoset,
    section: &mut Section,
    kernel: TransportKernel,
) {
    let mut neighbor_values: Vec<f64> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            if a == vertex {
                section.values.get(b).copied()
            } else if b == vertex {
                section.values.get(a).copied()
            } else {
                None
            }
        })
        .collect();

    if neighbor_values.is_empty() {
        return;
    }

    let current = section.values.get(vertex).copied().unwrap_or(0.0);

    let new_val = match kernel {
        TransportKernel::Median => {
            neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap());
            if neighbor_values.len() % 2 == 1 {
                neighbor_values[neighbor_values.len() / 2]
            } else {
                let mid = neighbor_values.len() / 2;
                (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
            }
        }
        TransportKernel::Mean => neighbor_values.iter().sum::<f64>() / neighbor_values.len() as f64,
        TransportKernel::Fractional(f) => {
            neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if neighbor_values.len() % 2 == 1 {
                neighbor_values[neighbor_values.len() / 2]
            } else {
                let mid = neighbor_values.len() / 2;
                (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
            };
            (1.0 - f) * current + f * median
        }
        TransportKernel::MinCurvatureChange => {
            // Try each neighbor value and current value.
            // Pick the one that minimizes total |delta_e| change at this vertex.
            let mut candidates: Vec<f64> = neighbor_values.clone();
            candidates.push(current);
            candidates.sort_by(|a, b| a.partial_cmp(b).unwrap());
            candidates.dedup_by(|a, b| (*a - *b).abs() < 1e-15);

            // Find argmin using iterator
            candidates
                .iter()
                .map(|&c| {
                    (
                        c,
                        neighbor_values.iter().map(|&n| (c - n).abs()).sum::<f64>(),
                    )
                })
                .min_by(|(_, cost_a), (_, cost_b)| cost_a.partial_cmp(cost_b).unwrap())
                .map(|(val, _)| val)
                .unwrap_or(current)
        }
    };

    section.values.insert(vertex.to_string(), new_val);
}

/// Run the autopoietic iterator with a specific transport kernel.
pub fn run_with_kernel(
    poset: FinitePoset,
    mut section: Section,
    config: &IteratorConfig,
    kernel: TransportKernel,
) -> IterationResult {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
    let nodes: Vec<String> = poset.nodes.clone();

    // Convergence loop with early termination using try_fold pattern
    let (steps, final_l1) = (0..config.max_steps)
        .try_fold(
            (Vec::new(), initial_l1),
            |(mut steps, current_l1), step_idx| {
                let l1_before = current_l1;

                // Optimize all vertices with the given kernel
                nodes.iter().for_each(|node| {
                    optimize_vertex_with_kernel(node, &poset, &mut section, kernel);
                });

                let l1_after = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

                let step = IterationStep {
                    step: step_idx,
                    l1_before,
                    l1_after,
                    worst_edge: None,
                    worst_magnitude: 0.0,
                    subdivided: false,
                    n_vertices: poset.nodes.len(),
                    n_edges: poset.covering_edges.len(),
                };
                steps.push(step);

                if (l1_before - l1_after).abs() < config.convergence_tol {
                    Err((steps, l1_after)) // Early termination
                } else {
                    Ok((steps, l1_after))
                }
            },
        )
        .unwrap_or_else(|result| result);

    let max_possible = poset.covering_edges.len() as f64;
    let residual_ratio = if max_possible > 0.0 {
        final_l1 / max_possible
    } else {
        0.0
    };
    let converged = if steps.len() >= 2 {
        let last = &steps[steps.len() - 1];
        (last.l1_before - last.l1_after).abs() < config.convergence_tol
    } else {
        true
    };

    IterationResult {
        steps,
        final_l1,
        initial_l1,
        converged,
        final_poset: poset,
        final_section: section,
        residual_ratio,
    }
}

/// Sweep transport fraction from 0.0 to 1.0 and record final l1.
/// Returns (fraction, final_l1, n_steps) tuples.
pub fn transport_sensitivity_sweep(
    poset: &FinitePoset,
    section: &Section,
    config: &IteratorConfig,
    n_samples: usize,
) -> Vec<(f64, f64, usize)> {
    (0..=n_samples)
        .map(|i| {
            let f = i as f64 / n_samples as f64;
            let kernel = TransportKernel::Fractional(f);
            let result = run_with_kernel(poset.clone(), section.clone(), config, kernel);
            (f, result.final_l1, result.steps.len())
        })
        .collect()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__transport_kernels.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__transport_kernels.rs bytes=5298 sha256=bcc685800ef66b6bbe8958f02546d36a9fe89a2a300a413a69faf43918bebfc1

use super::super::autopoietic_iterator::{IterationResult, IterationStep, IteratorConfig};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};

#[derive(Debug, Clone, Copy)]
pub enum TransportKernel {
    Median,
    Mean,
    Fractional(f64),
    MinCurvatureChange,
}

fn optimize_vertex_with_kernel(
    vertex: &str,
    poset: &FinitePoset,
    section: &mut Section,
    kernel: TransportKernel,
) {
    let mut neighbor_values: Vec<f64> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            if a == vertex {
                section.values.get(b).copied()
            } else if b == vertex {
                section.values.get(a).copied()
            } else {
                None
            }
        })
        .collect();

    if neighbor_values.is_empty() {
        return;
    }

    let current = section.values.get(vertex).copied().unwrap_or(0.0);

    let new_val = match kernel {
        TransportKernel::Median => {
            neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap());
            if neighbor_values.len() % 2 == 1 {
                neighbor_values[neighbor_values.len() / 2]
            } else {
                let mid = neighbor_values.len() / 2;
                (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
            }
        }
        TransportKernel::Mean => neighbor_values.iter().sum::<f64>() / neighbor_values.len() as f64,
        TransportKernel::Fractional(f) => {
            neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if neighbor_values.len() % 2 == 1 {
                neighbor_values[neighbor_values.len() / 2]
            } else {
                let mid = neighbor_values.len() / 2;
                (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
            };
            (1.0 - f) * current + f * median
        }
        TransportKernel::MinCurvatureChange => {
            let mut candidates: Vec<f64> = neighbor_values.clone();
            candidates.push(current);
            candidates.sort_by(|a, b| a.partial_cmp(b).unwrap());
            candidates.dedup_by(|a, b| (*a - *b).abs() < 1e-15);

            candidates
                .iter()
                .map(|&c| {
                    (
                        c,
                        neighbor_values.iter().map(|&n| (c - n).abs()).sum::<f64>(),
                    )
                })
                .min_by(|(_, cost_a), (_, cost_b)| cost_a.partial_cmp(cost_b).unwrap())
                .map(|(val, _)| val)
                .unwrap_or(current)
        }
    };

    section.values.insert(vertex.to_string(), new_val);
}

pub fn run_with_kernel(
    poset: FinitePoset,
    mut section: Section,
    config: &IteratorConfig,
    kernel: TransportKernel,
) -> IterationResult {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
    let nodes: Vec<String> = poset.nodes.clone();

    let (steps, final_l1) = (0..config.max_steps)
        .try_fold(
            (Vec::new(), initial_l1),
            |(mut steps, current_l1), step_idx| {
                let l1_before = current_l1;

                nodes.iter().for_each(|node| {
                    optimize_vertex_with_kernel(node, &poset, &mut section, kernel);
                });

                let l1_after = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

                let step = IterationStep {
                    step: step_idx,
                    l1_before,
                    l1_after,
                    worst_edge: None,
                    worst_magnitude: 0.0,
                    subdivided: false,
                    n_vertices: poset.nodes.len(),
                    n_edges: poset.covering_edges.len(),
                };
                steps.push(step);

                if (l1_before - l1_after).abs() < config.convergence_tol {
                    Err((steps, l1_after)) // Early termination
                } else {
                    Ok((steps, l1_after))
                }
            },
        )
        .unwrap_or_else(|result| result);

    let max_possible = poset.covering_edges.len() as f64;
    let residual_ratio = if max_possible > 0.0 {
        final_l1 / max_possible
    } else {
        0.0
    };
    let converged = if steps.len() >= 2 {
        let last = &steps[steps.len() - 1];
        (last.l1_before - last.l1_after).abs() < config.convergence_tol
    } else {
        true
    };

    IterationResult {
        steps,
        final_l1,
        initial_l1,
        converged,
        final_poset: poset,
        final_section: section,
        residual_ratio,
    }
}

pub fn transport_sensitivity_sweep(
    poset: &FinitePoset,
    section: &Section,
    config: &IteratorConfig,
    n_samples: usize,
) -> Vec<(f64, f64, usize)> {
    (0..=n_samples)
        .map(|i| {
            let f = i as f64 / n_samples as f64;
            let kernel = TransportKernel::Fractional(f);
            let result = run_with_kernel(poset.clone(), section.clone(), config, kernel);
            (f, result.final_l1, result.steps.len())
        })
        .collect()
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__transport_kernels.rs
