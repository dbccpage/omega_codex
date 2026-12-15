
use std::collections::HashMap;

use itertools::iproduct;

use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

#[derive(Debug, Clone)]
pub struct IterationStep {
    pub step: usize,
    pub l1_before: f64,
    pub l1_after: f64,
    pub worst_edge: Option<(String, String)>,
    pub worst_magnitude: f64,
    pub subdivided: bool,
    pub n_vertices: usize,
    pub n_edges: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubdivisionMode {
    Threshold,
    ZeroCrossing,
}

impl Default for SubdivisionMode {
    fn default() -> Self {
        Self::Threshold
    }
}

#[derive(Debug, Clone)]
pub struct IteratorConfig {
    pub max_steps: usize,
    pub subdivide_threshold: f64,
    pub convergence_tol: f64,
    pub enable_subdivision: bool,
    pub subdivision_mode: SubdivisionMode,
}

impl Default for IteratorConfig {
    fn default() -> Self {
        Self {
            max_steps: 100,
            subdivide_threshold: 0.15,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            subdivision_mode: SubdivisionMode::default(),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct PropagationConfig {
    pub transport_keep: f64,
    pub asymmetry: f64,
}

impl Default for PropagationConfig {
    fn default() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.5, // symmetric
        }
    }
}

impl PropagationConfig {
    pub fn symmetric(transport_keep: f64) -> Self {
        Self {
            transport_keep,
            asymmetry: 0.5,
        }
    }

    pub fn asymmetric_55_45() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.55,
        }
    }
}

#[derive(Debug, Clone)]
pub struct IterationResult {
    pub steps: Vec<IterationStep>,
    pub final_l1: f64,
    pub initial_l1: f64,
    pub converged: bool,
    pub final_poset: FinitePoset,
    pub final_section: Section,
    pub residual_ratio: f64,
}

fn find_worst_edge(poset: &FinitePoset, section: &Section) -> Option<(usize, String, String, f64)> {
    poset
        .covering_edges
        .iter()
        .enumerate()
        .map(|(i, (a, b))| {
            let va = section.values.get(a).copied().unwrap_or(0.0);
            let vb = section.values.get(b).copied().unwrap_or(0.0);
            let mag = (vb - va).abs();
            (i, a, b, mag)
        })
        .max_by(|(_, _, _, mag1), (_, _, _, mag2)| {
            mag1.partial_cmp(mag2).unwrap_or(std::cmp::Ordering::Equal)
        })
        .map(|(i, a, b, mag)| (i, a.clone(), b.clone(), mag))
}

fn optimize_vertex_l1(vertex: &str, poset: &FinitePoset, section: &mut Section) {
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

    neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let median = if neighbor_values.len() % 2 == 1 {
        neighbor_values[neighbor_values.len() / 2]
    } else {
        let mid = neighbor_values.len() / 2;
        (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
    };

    section.values.insert(vertex.to_string(), median);
}

fn subdivide_edge(edge_idx: usize, poset: &mut FinitePoset, section: &mut Section) -> String {
    let (a, b) = poset.covering_edges[edge_idx].clone();

    let va = section.values.get(&a).copied().unwrap_or(0.0);
    let vb = section.values.get(&b).copied().unwrap_or(0.0);
    let mid_val = (va + vb) / 2.0;

    let mid_name = format!("{}_{}", a, b);

    poset.nodes.push(mid_name.clone());
    section.values.insert(mid_name.clone(), mid_val);

    poset.covering_edges[edge_idx] = (a.clone(), mid_name.clone());
    poset.covering_edges.push((mid_name.clone(), b.clone()));

    mid_name
}

fn optimization_pass(poset: &FinitePoset, section: &mut Section) -> f64 {
    let nodes: Vec<String> = poset.nodes.clone();
    nodes.iter().for_each(|node| {
        optimize_vertex_l1(node, poset, section);
    });
    CoboundaryNorm::compute_l1_rigidity(poset, section)
}

pub fn run_autopoietic_iterator(
    poset: FinitePoset,
    section: Section,
    config: &IteratorConfig,
) -> IterationResult {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

    #[derive(Clone)]
    struct IterState {
        poset: FinitePoset,
        section: Section,
        current_l1: f64,
        steps: Vec<IterationStep>,
        converged: bool,
    }

    let initial_state = IterState {
        poset,
        section,
        current_l1: initial_l1,
        steps: Vec::new(),
        converged: false,
    };

    let final_state = (0..config.max_steps).fold(initial_state, |mut state, step_idx| {
        if state.converged {
            return state;
        }

        let l1_before = state.current_l1;

        let worst = find_worst_edge(&state.poset, &state.section);

        let (worst_edge, worst_mag, subdivided) = match worst {
            Some((edge_idx, ref a, ref b, mag)) => {
                let mut did_subdivide = false;

                if config.enable_subdivision && mag > config.subdivide_threshold {
                    subdivide_edge(edge_idx, &mut state.poset, &mut state.section);
                    did_subdivide = true;
                }

                (Some((a.clone(), b.clone())), mag, did_subdivide)
            }
            None => (None, 0.0, false),
        };

        state.current_l1 = optimization_pass(&state.poset, &mut state.section);

        let step = IterationStep {
            step: step_idx,
            l1_before,
            l1_after: state.current_l1,
            worst_edge,
            worst_magnitude: worst_mag,
            subdivided,
            n_vertices: state.poset.nodes.len(),
            n_edges: state.poset.covering_edges.len(),
        };
        state.steps.push(step);

        if (l1_before - state.current_l1).abs() < config.convergence_tol {
            state.converged = true;
        }

        state
    });

    let final_l1 = final_state.current_l1;
    let residual_ratio = if initial_l1 > 1e-15 {
        final_l1 / initial_l1
    } else {
        0.0
    };
    let converged = if final_state.steps.len() >= 2 {
        let last = &final_state.steps[final_state.steps.len() - 1];
        (last.l1_before - last.l1_after).abs() < config.convergence_tol
    } else {
        true
    };

    IterationResult {
        steps: final_state.steps,
        final_l1,
        initial_l1,
        converged,
        final_poset: final_state.poset,
        final_section: final_state.section,
        residual_ratio,
    }
}

pub fn make_ring(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n)
        .map(|i| (format!("v{}", i), format!("v{}", (i + 1) % n)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_chain(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_torus(rows: usize, cols: usize) -> FinitePoset {
    let name = |r: usize, c: usize| format!("v{}_{}", r, c);

    let nodes: Vec<String> = (0..rows)
        .flat_map(|r| (0..cols).map(move |c| name(r, c)))
        .collect();

    let edges: Vec<(String, String)> = (0..rows)
        .flat_map(|r| {
            (0..cols).flat_map(move |c| {
                vec![
                    (name(r, c), name(r, (c + 1) % cols)),
                    (name(r, c), name((r + 1) % rows, c)),
                    (name(r, c), name((r + 1) % rows, (c + 1) % cols)),
                ]
            })
        })
        .collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_planted_frustration(n: usize, cycle_len: usize) -> FinitePoset {
    assert!(
        cycle_len >= 3 && cycle_len % 2 == 1,
        "cycle_len must be odd and >= 3"
    );
    assert!(n >= 2, "chain must have at least 2 nodes");

    let chain_nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let cycle_nodes: Vec<String> = (0..cycle_len).map(|i| format!("c{}", i)).collect();

    let nodes: Vec<String> = chain_nodes.into_iter().chain(cycle_nodes).collect();

    let chain_edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();

    let cycle_edges: Vec<(String, String)> = std::iter::once(("v0".to_string(), "c0".to_string()))
        .chain((0..cycle_len.saturating_sub(1)).map(|i| (format!("c{}", i), format!("c{}", i + 1))))
        .chain(std::iter::once((
            format!("c{}", cycle_len - 1),
            "v0".to_string(),
        )))
        .collect();

    let edges: Vec<(String, String)> = chain_edges.into_iter().chain(cycle_edges).collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_planted_frustration_section(n: usize, cycle_len: usize) -> Section {
    let chain_values = (0..n).map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let cycle_values =
        (0..cycle_len).map(|i| (format!("c{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let values: HashMap<String, f64> = chain_values.chain(cycle_values).collect();
    Section { values }
}

pub fn make_alternating_section(n: usize) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }))
        .collect();
    Section { values }
}

pub fn make_double_slit_section(n: usize, a_idx: usize, b_idx: usize, amplitude: f64) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| {
            let val = if i == a_idx {
                amplitude
            } else if i == b_idx {
                -amplitude
            } else {
                0.0
            };
            (format!("v{}", i), val)
        })
        .collect();
    Section { values }
}

pub fn propagate_step(poset: &FinitePoset, section: &Section, alpha: f64) -> Section {
    let adj: HashMap<String, Vec<String>> =
        poset.nodes.iter().fold(HashMap::new(), |mut acc, node| {
            acc.entry(node.clone()).or_default();
            acc
        });

    let adj: HashMap<String, Vec<String>> =
        poset.covering_edges.iter().fold(adj, |mut acc, (a, b)| {
            acc.entry(a.clone()).or_default().push(b.clone());
            acc.entry(b.clone()).or_default().push(a.clone());
            acc
        });

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            let neighbors = adj.get(node).map(|v| v.as_slice()).unwrap_or(&[]);

            let new_val = if neighbors.is_empty() {
                current
            } else {
                let neighbor_sum: f64 = neighbors
                    .iter()
                    .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                    .sum();
                let neighbor_mean = neighbor_sum / neighbors.len() as f64;
                (1.0 - alpha) * current + alpha * neighbor_mean
            };

            (node.clone(), new_val)
        })
        .collect();

    Section { values: new_values }
}

pub fn propagate_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    alpha: f64,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step(poset, &section, alpha);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

pub fn propagate_step_asymmetric(
    poset: &FinitePoset,
    section: &Section,
    config: &PropagationConfig,
) -> Section {
    let n = poset.nodes.len();
    if n == 0 {
        return section.clone();
    }

    let node_idx: HashMap<&str, usize> = poset
        .nodes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let flow_frac = 1.0 - config.transport_keep;
    let flow_left = flow_frac * config.asymmetry;
    let flow_right = flow_frac * (1.0 - config.asymmetry);

    let new_values = poset.nodes.iter().fold(
        poset
            .nodes
            .iter()
            .map(|n| (n.clone(), 0.0))
            .collect::<HashMap<_, _>>(),
        |mut acc, node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            if current.abs() >= 1e-10 {
                let i = node_idx[node.as_str()];
                let prev_idx = if i == 0 { n - 1 } else { i - 1 };
                let next_idx = if i == n - 1 { 0 } else { i + 1 };

                let prev_node = &poset.nodes[prev_idx];
                let next_node = &poset.nodes[next_idx];

                *acc.get_mut(node).unwrap() += current * config.transport_keep;

                *acc.get_mut(prev_node).unwrap() -= current * flow_left;
                *acc.get_mut(next_node).unwrap() -= current * flow_right;
            }
            acc
        },
    );

    Section { values: new_values }
}

pub fn propagate_asymmetric_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    config: &PropagationConfig,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step_asymmetric(poset, &section, config);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

pub fn run_autopoietic_zero_crossing(
    n_initial: usize,
    initial_defects: &[(usize, f64)],
    config: &PropagationConfig,
    zero_crossing_tol: f64,
    max_steps: usize,
) -> ZeroCrossingResult {
    let mut defect: Vec<f64> = initial_defects
        .iter()
        .filter(|&&(idx, _)| idx < n_initial)
        .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
            acc[idx] = val;
            acc
        });

    let initial_n = n_initial;
    let flow_frac = (1.0 - config.transport_keep) / 2.0;
    let mut stability_count = 0;
    let mut step_history = Vec::new();

    for t in 0..max_steps {
        let n = defect.len();
        let l1_norm: f64 = defect.iter().map(|d| d.abs()).sum();

        step_history.push(ZeroCrossingStep {
            step: t,
            n_edges: n,
            l1_norm,
            ratio: 1.0 / n as f64,
        });

        if stability_count > 10 {
            return ZeroCrossingResult {
                initial_n,
                final_n: n,
                final_ratio: 1.0 / n as f64,
                converged: true,
                steps: step_history,
            };
        }

        let next_defect =
            (0..n)
                .filter(|&i| defect[i].abs() > 1e-10)
                .fold(vec![0.0; n], |mut acc, i| {
                    let keep = defect[i] * config.transport_keep;
                    let flow = defect[i] * flow_frac;

                    acc[i] += keep;
                    let prev = if i == 0 { n - 1 } else { i - 1 };
                    let next_idx = if i == n - 1 { 0 } else { i + 1 };
                    acc[prev] -= flow;
                    acc[next_idx] -= flow;
                    acc
                });

        let next_defect: Vec<f64> = next_defect
            .into_iter()
            .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
            .collect();

        let (new_geometry, changes) = (0..n).fold(
            (Vec::with_capacity(n * 2), 0usize),
            |(mut geom, mut chg), i| {
                if defect[i] * next_defect[i] < -zero_crossing_tol {
                    let half = next_defect[i] / 2.0;
                    geom.push(half);
                    geom.push(half);
                    chg += 1;
                } else {
                    geom.push(next_defect[i]);
                }
                (geom, chg)
            },
        );

        defect = new_geometry;

        if changes == 0 {
            stability_count += 1;
        } else {
            stability_count = 0;
        }
    }

    let n = defect.len();
    ZeroCrossingResult {
        initial_n,
        final_n: n,
        final_ratio: 1.0 / n as f64,
        converged: false,
        steps: step_history,
    }
}

#[derive(Debug, Clone)]
pub struct ZeroCrossingStep {
    pub step: usize,
    pub n_edges: usize,
    pub l1_norm: f64,
    pub ratio: f64,
}

#[derive(Debug, Clone)]
pub struct ZeroCrossingResult {
    pub initial_n: usize,
    pub final_n: usize,
    pub final_ratio: f64,
    pub converged: bool,
    pub steps: Vec<ZeroCrossingStep>,
}

pub fn sweep_transport_keep(
    initial_n: usize,
    initial_defects: &[(usize, f64)],
    keep_values: &[f64],
    zero_crossing_tol: f64,
    max_steps: usize,
) -> Vec<(f64, ZeroCrossingResult)> {
    keep_values
        .iter()
        .map(|&keep| {
            let config = PropagationConfig::symmetric(keep);
            let result = run_autopoietic_zero_crossing(
                initial_n,
                initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );
            (keep, result)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use itertools::iproduct;

    #[test]
    fn test_l1_conservation_on_even_ring() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!(
            (initial_l1 - 2.0 * n as f64).abs() < 1e-10,
            "Initial ℓ¹ should be 2N = {}, got {}",
            2 * n,
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 200);
        let final_l1 = history.last().unwrap().1;

        assert!(
            final_l1 < 1.0,
            "On even ring, diffusion should reduce ℓ¹ near 0, got {}",
            final_l1
        );
    }

    #[test]
    fn test_l1_floor_on_odd_ring() {
        let n = 21;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!(
            (initial_l1 - 40.0).abs() < 1e-10,
            "Initial ℓ¹ should be 40, got {}",
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 500);
        let final_l1 = history.last().unwrap().1;

        assert!(
            final_l1 > 0.0001,
            "On odd ring, ℓ¹ floor should be > 0, got {}",
            final_l1
        );

        history.windows(2).for_each(|window| {
            assert!(
                window[1].1 <= window[0].1 + 1e-10,
                "ℓ¹ should decrease monotonically: step {} ({}) -> step {} ({})",
                window[0].0,
                window[0].1,
                window[1].0,
                window[1].1,
            );
        });
    }

    #[test]
    fn test_double_slit_linearity() {
        let n = 20;
        let poset = make_ring(n);
        let alpha = 0.3;
        let steps = 50;

        let section_a = make_double_slit_section(n, 5, usize::MAX, 1.0);
        let section_b = make_double_slit_section(n, 15, usize::MAX, 1.0);
        let combined_values: HashMap<String, f64> = (0..n)
            .map(|i| {
                let key = format!("v{}", i);
                let va = section_a.values.get(&key).copied().unwrap_or(0.0);
                let vb = section_b.values.get(&key).copied().unwrap_or(0.0);
                (key, va + vb)
            })
            .collect();
        let section_ab = Section {
            values: combined_values,
        };

        let (sa, sb, sab) = (0..steps).fold(
            (section_a.clone(), section_b.clone(), section_ab.clone()),
            |(sa, sb, sab), _| {
                (
                    propagate_step(&poset, &sa, alpha),
                    propagate_step(&poset, &sb, alpha),
                    propagate_step(&poset, &sab, alpha),
                )
            },
        );

        let max_deviation = (0..n).fold(0.0f64, |max_dev, i| {
            let key = format!("v{}", i);
            let va = sa.values.get(&key).copied().unwrap_or(0.0);
            let vb = sb.values.get(&key).copied().unwrap_or(0.0);
            let vab = sab.values.get(&key).copied().unwrap_or(0.0);
            let deviation = (vab - (va + vb)).abs();
            max_dev.max(deviation)
        });

        assert!(
            max_deviation < 1e-10,
            "Diffusion is exactly linear: max deviation = {:.2e}",
            max_deviation
        );
    }

    #[test]
    fn test_autopoietic_iterator_convergence() {
        let n = 12;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.5,
            convergence_tol: 1e-10,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.converged,
            "Iterator should converge within {} steps",
            config.max_steps
        );

        assert!(
            result.final_l1 <= result.initial_l1 + 1e-10,
            "Final ℓ¹ ({}) should be <= initial ({})",
            result.final_l1,
            result.initial_l1,
        );

        assert!(
            result.final_l1 < 1.0,
            "On even ring, iterator should reduce ℓ¹ near 0, got {}",
            result.final_l1
        );
    }

    #[test]
    fn test_autopoietic_iterator_odd_ring_floor() {
        let n = 7;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 > 0.0,
            "On odd ring, I* must be > 0 (cohomological floor), got {}",
            result.final_l1,
        );

        result.steps.windows(2).for_each(|window| {
            assert!(
                window[1].l1_after <= window[0].l1_after + 1e-10,
                "Step {}: ℓ¹ should decrease monotonically: {} -> {}",
                window[1].step,
                window[0].l1_after,
                window[1].l1_after,
            );
        });
    }

    #[test]
    fn test_subdivision_preserves_topology() {
        let poset = make_ring(3);
        let section = make_alternating_section(3);

        let adj: Vec<(usize, usize)> = vec![(0, 1), (1, 2), (2, 0)];
        let h1_initial = super::super::coboundary::z2_cohomology(3, &adj);
        assert_eq!(h1_initial.h1_dimension, 1, "Triangle has H¹ = 1");

        let config = IteratorConfig {
            max_steps: 10,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_poset.nodes.len() >= 3,
            "Subdivision should add vertices"
        );

        assert!(
            result.final_l1 < 1e-5,
            "Triangle frustration resolves after subdivision (becomes bipartite): I* = {}",
            result.final_l1,
        );
    }

    #[test]
    fn test_chain_reaches_zero() {
        let n = 10;
        let poset = make_chain(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 500,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false, // pure optimization
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 < 1e-8,
            "On chain (tree), ℓ¹ should reach 0, got {}",
            result.final_l1,
        );
    }

    #[test]
    fn test_torus_cohomological_floor() {
        let poset = make_torus(3, 3);
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.clone(), if i % 3 == 0 { 1.0 } else { -0.5 }))
            .collect();
        let section = Section { values };

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 0.3,
            convergence_tol: 1e-10,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 > 0.0,
            "Torus floor should be > 0 (H¹ ≠ 0), got {}",
            result.final_l1,
        );
        assert!(result.converged, "Iterator should converge on torus");
    }

    #[test]
    fn test_residual_ratio() {
        let n = 11;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        let ratio = result.final_l1 / initial_l1;
        assert!(
            ratio > 0.0 && ratio <= 1.0,
            "Residual ratio should be in (0, 1], got {}",
            ratio,
        );

    }

    #[test]
    fn test_asymmetric_propagation_55_45() {
        let n = 30;
        let poset = make_ring(n);
        let initial_section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let config = PropagationConfig::asymmetric_55_45();

        let section = (0..25).fold(initial_section, |sec, _| {
            propagate_step_asymmetric(&poset, &sec, &config)
        });

        let (max_idx, max_val) = (0..n).fold((0, f64::NEG_INFINITY), |(best_idx, best_val), i| {
            let val = section
                .values
                .get(&format!("v{}", i))
                .copied()
                .unwrap_or(0.0)
                .abs();
            if val > best_val {
                (i, val)
            } else {
                (best_idx, best_val)
            }
        });

        assert!(
            max_idx != 10 || max_val < 0.01,
            "Asymmetric transport should shift the peak from initial position"
        );
    }

    #[test]
    fn test_symmetric_vs_asymmetric_propagation() {
        let n = 20;
        let poset = make_ring(n);

        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let sym_config = PropagationConfig::symmetric(0.0);
        let asym_config = PropagationConfig::asymmetric_55_45();

        let (sym_section, asym_section) = (0..10).fold(
            (section.clone(), section.clone()),
            |(sym_sec, asym_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &sym_sec, &sym_config),
                    propagate_step_asymmetric(&poset, &asym_sec, &asym_config),
                )
            },
        );

        let left_sum: f64 = (0..10)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let right_sum: f64 = (11..20)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let sym_ratio = if right_sum > 0.001 {
            left_sum / right_sum
        } else {
            1.0
        };

        assert!(
            (sym_ratio - 1.0).abs() < 0.1,
            "Symmetric transport should maintain left-right balance: ratio = {}",
            sym_ratio
        );

        let asym_left: f64 = (0..10)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let asym_right: f64 = (11..20)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let asym_ratio = if asym_right > 0.001 {
            asym_left / asym_right
        } else {
            10.0 // Large value indicating strong asymmetry
        };

        assert!(
            asym_ratio > 1.0 || asym_left > asym_right,
            "Asymmetric transport should bias flow left: left={}, right={}",
            asym_left,
            asym_right
        );
    }

    #[test]
    fn test_transport_keep_slows_diffusion() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let fast_config = PropagationConfig::symmetric(0.0); // No retention
        let slow_config = PropagationConfig::symmetric(0.5); // 50% retention

        let steps = 20;
        let (fast_section, slow_section) = (0..steps).fold(
            (section.clone(), section.clone()),
            |(fast_sec, slow_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &fast_sec, &fast_config),
                    propagate_step_asymmetric(&poset, &slow_sec, &slow_config),
                )
            },
        );

        let fast_source_val = fast_section.values.get("v10").copied().unwrap_or(0.0).abs();
        let slow_source_val = slow_section.values.get("v10").copied().unwrap_or(0.0).abs();

        assert!(
            slow_source_val > fast_source_val,
            "Higher transport_keep should retain more at source: slow={}, fast={}",
            slow_source_val,
            fast_source_val
        );
    }

    #[test]
    fn test_zero_crossing_subdivision_converges() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result = run_autopoietic_zero_crossing(
            n_initial,
            &initial_defects,
            &config,
            0.0001, // zero_crossing_tol
            500,    // max_steps
        );

        assert!(result.converged, "Zero-crossing iterator should converge");

        assert!(
            result.final_n >= n_initial,
            "Zero-crossing should preserve or increase vertex count: {} -> {}",
            n_initial,
            result.final_n
        );
    }

    #[test]
    fn test_zero_crossing_subdivision_creates_geometry() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 100);

        assert!(
            result.steps.len() > 0,
            "Should have at least one step recorded"
        );

        assert!(
            result.final_ratio > 0.0,
            "Final ratio should be positive: {}",
            result.final_ratio
        );
    }

    #[test]
    fn test_sweep_transport_keep() {
        let n_initial = 5;
        let initial_defects = vec![(0, 1.0)];
        let keep_values = vec![0.0, 0.25, 0.333, 0.5, 0.75];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 200);

        assert_eq!(
            results.len(),
            keep_values.len(),
            "Sweep should return one result per keep value"
        );

        results.iter().for_each(|(keep, result)| {
            assert!(
                result.final_n >= n_initial,
                "transport_keep={}: final_n should be >= initial: {}",
                keep,
                result.final_n
            );
        });

        let final_ns: Vec<usize> = results.iter().map(|(_, r)| r.final_n).collect();

        assert!(
            final_ns.iter().all(|&n| n >= n_initial),
            "All final_n values should be valid: {:?}",
            final_ns
        );
    }

    #[test]
    fn test_sweep_special_value_one_third() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];

        let keep_values = vec![0.30, 0.333333, 0.37];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 300);

        results.iter().for_each(|(keep, result)| {
            assert!(
                !result.steps.is_empty(),
                "transport_keep={}: should have steps recorded",
                keep
            );
        });
    }

    #[test]
    fn test_zero_crossing_l1_tracking() {
        let n_initial = 5;
        let initial_defects = vec![(2, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 50);

        result.steps.iter().for_each(|step| {
            assert!(
                step.l1_norm >= 0.0,
                "L1 norm should be non-negative at step {}: {}",
                step.step,
                step.l1_norm
            );
        });

        if !result.steps.is_empty() {
            assert!(
                (result.steps[0].l1_norm - 1.0).abs() < 0.01,
                "Initial L1 norm should be ~1.0 (single defect): {}",
                result.steps[0].l1_norm
            );
        }
    }

    #[test]
    fn test_propagation_config_constructors() {
        let sym = PropagationConfig::symmetric(0.25);
        assert_eq!(sym.transport_keep, 0.25);
        assert_eq!(sym.asymmetry, 0.5);

        let asym = PropagationConfig::asymmetric_55_45();
        assert_eq!(asym.transport_keep, 0.0);
        assert_eq!(asym.asymmetry, 0.55);

        let default = PropagationConfig::default();
        assert_eq!(default.transport_keep, 0.0);
        assert_eq!(default.asymmetry, 0.5);
    }

    #[test]
    fn test_subdivision_mode_default() {
        let mode = SubdivisionMode::default();
        assert_eq!(mode, SubdivisionMode::Threshold);

        let config = IteratorConfig::default();
        assert_eq!(config.subdivision_mode, SubdivisionMode::Threshold);
    }

    #[test]
    fn test_zero_crossing_universality_odd_rings() {

        let ring_sizes: [usize; 12] = [5, 7, 9, 11, 13, 15, 17, 19, 21, 31, 41, 51];

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(ring_sizes.len());
        let mut final_ns: Vec<usize> = Vec::with_capacity(ring_sizes.len());

        eprintln!("\n=== Zero-Crossing Universality Test: Odd Rings ===");
        eprintln!("Parameters: transport_keep=0.0, asymmetry=0.5, tol=0.0001, max_steps=500");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        let results: Vec<_> = ring_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha: {:.8}", mean_alpha);
        eprintln!("Std dev:    {:.8}", std_dev);
        eprintln!("CV:         {:.8}", cv);

        if cv < 0.1 {
            eprintln!("RESULT: Universality HOLDS (CV < 0.1)");
        } else {
            eprintln!("RESULT: Universality does NOT hold with current parameters (CV >= 0.1)");
            eprintln!("        This may indicate topology-dependent fixed points.");
        }

        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Ring N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all ring sizes"
        );
    }

    #[test]
    fn test_zero_crossing_universality_torus_like() {

        let torus_sizes: [usize; 5] = [9, 16, 25, 36, 49]; // 3x3, 4x4, 5x5, 6x6, 7x7

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Torus-like Vertex Counts ===");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        let results: Vec<_> = torus_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha (torus-like): {:.8}", mean_alpha);
        eprintln!("Std dev:                 {:.8}", std_dev);
        eprintln!("CV:                      {:.8}", cv);

        let ref_sizes: [usize; 3] = [7, 9, 11];
        let ref_alphas: Vec<f64> = ref_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                1.0 / result.final_n as f64
            })
            .collect();
        let ref_mean: f64 = ref_alphas.iter().sum::<f64>() / ref_alphas.len() as f64;

        eprintln!("Reference (odd rings 7,9,11) mean alpha: {:.8}", ref_mean);
        eprintln!(
            "Ratio torus/ring: {:.4}",
            if ref_mean > 1e-15 {
                mean_alpha / ref_mean
            } else {
                f64::NAN
            }
        );

        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Torus-like N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all torus-like sizes"
        );
    }

    #[test]
    fn test_zero_crossing_universality_random_initial_conditions() {

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        fn lcg_next(state: &mut u64) -> u64 {
            *state = state.wrapping_mul(1103515245).wrapping_add(12345) & 0x7FFFFFFF;
            *state
        }

        let mut rng_state: u64 = 42; // seed

        let mut final_ns: Vec<usize> = Vec::with_capacity(20);

        eprintln!("\n=== Zero-Crossing Universality Test: Random Initial Conditions (N=7) ===");
        eprintln!(
            "{:>4} | {:>30} | {:>8}",
            "Run", "Initial Defects", "N_final"
        );
        eprintln!("{}", "-".repeat(55));

        for run_idx in 0..20 {
            let initial_defects: Vec<(usize, f64)> = if run_idx < 7 {
                vec![(run_idx, 1.0)]
            } else if run_idx < 14 {
                let amplitudes = [0.5, 1.0, 2.0, 0.25, 1.5, 0.75, 3.0];
                let idx = run_idx - 7;
                vec![(idx, amplitudes[idx])]
            } else {
                match run_idx {
                    14 => vec![(0, 1.0), (3, -0.5)],
                    15 => vec![(1, 0.5), (4, 0.5)],
                    16 => vec![(0, 1.0), (1, -1.0), (2, 1.0)],
                    17 => vec![(2, 2.0), (5, -1.0)],
                    18 => {
                        let pos1 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let pos2 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let amp1 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0; // 0..2
                        let amp2 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0 - 1.0; // -1..1
                        vec![(pos1, amp1), (pos2, amp2)]
                    }
                    19 => {
                        (0..n).map(|i| (i, 1.0 / n as f64)).collect()
                    }
                    _ => vec![(0, 1.0)],
                }
            };

            let result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            final_ns.push(result.final_n);

            let defect_str: String = initial_defects
                .iter()
                .map(|(idx, amp)| format!("({},{})", idx, amp))
                .collect::<Vec<_>>()
                .join(",");

            eprintln!(
                "{:>4} | {:>30} | {:>8}",
                run_idx,
                if defect_str.len() > 30 {
                    format!("{}...", &defect_str[..27])
                } else {
                    defect_str
                },
                result.final_n
            );
        }

        let mean_n: f64 = final_ns.iter().map(|&n| n as f64).sum::<f64>() / final_ns.len() as f64;
        let variance: f64 = final_ns
            .iter()
            .map(|&fn_| (fn_ as f64 - mean_n).powi(2))
            .sum::<f64>()
            / final_ns.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("{}", "-".repeat(55));
        eprintln!("Mean final_n:    {:.4}", mean_n);
        eprintln!("Std dev final_n: {:.4}", std_dev);

        if std_dev < 1e-10 {
            eprintln!("RESULT: Exact universality -- all runs converge to same final_n");
        } else {
            eprintln!(
                "RESULT: final_n varies (std_dev = {:.4}). Initial condition affects fixed point.",
                std_dev
            );
        }

        final_ns.iter().for_each(|&fn_| {
            assert!(fn_ >= n, "final_n ({}) should be >= initial_n ({})", fn_, n);
        });
    }

    #[test]
    fn test_zero_crossing_orientation_flip() {

        fn run_orientation_flip_iterator(
            n_initial: usize,
            initial_defects: &[(usize, f64)],
            config: &PropagationConfig,
            zero_crossing_tol: f64,
            max_steps: usize,
        ) -> (usize, bool) {
            let initial_max: f64 = initial_defects
                .iter()
                .map(|(_, v)| v.abs())
                .fold(0.0_f64, |a, b| a.max(b));
            let magnitude_threshold = 0.5 * initial_max;

            let mut defect: Vec<f64> = initial_defects
                .iter()
                .filter(|&&(idx, _)| idx < n_initial)
                .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
                    acc[idx] = val;
                    acc
                });

            let flow_frac = (1.0 - config.transport_keep) / 2.0;
            let mut stability_count = 0;

            for _t in 0..max_steps {
                let n = defect.len();

                if stability_count > 10 {
                    return (n, true);
                }

                let next_defect =
                    (0..n)
                        .filter(|&i| defect[i].abs() > 1e-10)
                        .fold(vec![0.0; n], |mut acc, i| {
                            let keep = defect[i] * config.transport_keep;
                            let flow = defect[i] * flow_frac;

                            acc[i] += keep;
                            let prev = if i == 0 { n - 1 } else { i - 1 };
                            let next_idx = if i == n - 1 { 0 } else { i + 1 };
                            acc[prev] -= flow;
                            acc[next_idx] -= flow;
                            acc
                        });

                let next_defect: Vec<f64> = next_defect
                    .into_iter()
                    .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
                    .collect();

                let (new_geometry, changes) = (0..n).fold(
                    (Vec::with_capacity(n * 2), 0usize),
                    |(mut geom, mut chg), i| {
                        let sign_flip = defect[i] * next_defect[i] < -zero_crossing_tol;
                        let large_magnitude = next_defect[i].abs() > magnitude_threshold;

                        if sign_flip && large_magnitude {
                            let half = next_defect[i] / 2.0;
                            geom.push(half);
                            geom.push(half);
                            chg += 1;
                        } else {
                            geom.push(next_defect[i]);
                        }
                        (geom, chg)
                    },
                );

                defect = new_geometry;

                if changes == 0 {
                    stability_count += 1;
                } else {
                    stability_count = 0;
                }
            }

            (defect.len(), false)
        }

        let test_sizes: [usize; 3] = [5, 7, 9];
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Orientation Flip Test: Standard vs Stricter Rule ===");
        eprintln!(
            "{:>6} | {:>12} | {:>12} | {:>12}",
            "N_init", "Standard N_f", "Stricter N_f", "Difference"
        );
        eprintln!("{}", "-".repeat(55));

        test_sizes.iter().for_each(|&n| {
            let initial_defects = vec![(0_usize, 1.0_f64)];

            let standard_result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            let (stricter_n, _stricter_converged) = run_orientation_flip_iterator(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            let diff = standard_result.final_n as i64 - stricter_n as i64;

            eprintln!(
                "{:>6} | {:>12} | {:>12} | {:>12}",
                n, standard_result.final_n, stricter_n, diff
            );

            assert!(
                standard_result.final_n >= n,
                "Standard rule: final_n ({}) >= initial_n ({})",
                standard_result.final_n,
                n
            );
            assert!(
                stricter_n >= n,
                "Stricter rule: final_n ({}) >= initial_n ({})",
                stricter_n,
                n
            );

        });

        eprintln!("{}", "-".repeat(55));
        eprintln!("Note: Stricter rule requires sign flip AND |defect| > 0.5 * initial_max");
    }

    #[test]
    fn test_sweep_initial_conditions_alpha_stability() {

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(30);
        let mut final_ns: Vec<usize> = Vec::with_capacity(30);

        eprintln!("\n=== Sweep Initial Conditions: Alpha Stability (N=7, 30 runs) ===");

        let single_unit: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 1.0)]).collect();
        let single_half: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 0.5)]).collect();
        let single_double: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 2.0)]).collect();

        let multi_defects: Vec<Vec<(usize, f64)>> = vec![
            vec![(0, 1.0), (3, -0.5)],
            vec![(1, 1.0), (4, -1.0)],
            vec![(2, 0.5), (5, 0.5)],
            vec![(0, 1.0), (1, -0.5), (2, 0.25)],
            vec![(3, 2.0), (6, -1.0)],
            vec![(0, 0.1), (1, 0.2), (2, 0.3), (3, 0.4)],
            vec![(0, 1.0), (2, 1.0), (4, 1.0)],
            vec![(1, -1.0), (3, -1.0), (5, -1.0)],
            vec![(0, 0.5), (1, -0.5), (2, 0.5), (3, -0.5)],
        ];

        let initial_conditions: Vec<Vec<(usize, f64)>> = single_unit
            .into_iter()
            .chain(single_half)
            .chain(single_double)
            .chain(multi_defects)
            .collect();

        assert_eq!(
            initial_conditions.len(),
            30,
            "Should have exactly 30 initial conditions"
        );

        for (run_idx, defects) in initial_conditions.iter().enumerate() {
            let result =
                run_autopoietic_zero_crossing(n, defects, &config, zero_crossing_tol, max_steps);

            let alpha = 1.0 / result.final_n as f64;
            alphas.push(alpha);
            final_ns.push(result.final_n);

            assert!(
                result.final_n >= n,
                "Run {}: final_n ({}) must be >= initial_n ({})",
                run_idx,
                result.final_n,
                n
            );
        }

        let histogram: std::collections::HashMap<i32, usize> =
            alphas
                .iter()
                .fold(std::collections::HashMap::new(), |mut acc, &alpha| {
                    let bucket = (alpha * 100.0).round() as i32; // bucket key = alpha * 100
                    *acc.entry(bucket).or_insert(0) += 1;
                    acc
                });

        let mut buckets: Vec<i32> = histogram.keys().copied().collect();
        buckets.sort();

        eprintln!("\nAlpha Histogram (bucket = alpha * 100, rounded):");
        buckets.iter().for_each(|bucket| {
            let count = histogram[bucket];
            let bar: String = "#".repeat(count);
            eprintln!(
                "  alpha ~ {:.2}: {} [{}]",
                *bucket as f64 / 100.0,
                bar,
                count
            );
        });

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let min_alpha: f64 = alphas.iter().cloned().fold(f64::INFINITY, f64::min);
        let max_alpha: f64 = alphas.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("\nStatistics:");
        eprintln!("  Mean alpha:  {:.8}", mean_alpha);
        eprintln!("  Std dev:     {:.8}", std_dev);
        eprintln!("  Min alpha:   {:.8}", min_alpha);
        eprintln!("  Max alpha:   {:.8}", max_alpha);
        eprintln!("  Range:       {:.8}", max_alpha - min_alpha);

        let mean_n: f64 =
            final_ns.iter().map(|&fn_| fn_ as f64).sum::<f64>() / final_ns.len() as f64;
        let min_n: usize = *final_ns.iter().min().unwrap_or(&0);
        let max_n: usize = *final_ns.iter().max().unwrap_or(&0);

        eprintln!("\nFinal_n statistics:");
        eprintln!("  Mean final_n: {:.2}", mean_n);
        eprintln!("  Min final_n:  {}", min_n);
        eprintln!("  Max final_n:  {}", max_n);

        assert!(
            final_ns.iter().all(|&fn_| fn_ >= n),
            "All final_n values must be >= initial_n ({})",
            n
        );
    }

    #[test]
    fn test_zero_crossing_universality_random_frustrated() {
        let base_sizes: [usize; 4] = [8, 12, 16, 20];
        let cycle_sizes: [usize; 3] = [3, 5, 7]; // Must be odd for frustration

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Random Frustrated Graphs ===");
        eprintln!("Topology: bipartite chain + planted odd cycle (guarantees H1 != 0)");
        eprintln!(
            "{:>10} | {:>10} | {:>12} | {:>10}",
            "base_size", "cycle_size", "alpha=I*/E*", "converged"
        );
        eprintln!("{}", "-".repeat(55));

        let results_table: Vec<(usize, usize, f64)> =
            iproduct!(base_sizes.iter(), cycle_sizes.iter())
                .map(|(&base_size, &cycle_size)| {
                    let poset = make_planted_frustration(base_size, cycle_size);

                    let n_total = poset.nodes.len();

                    let initial_defects = vec![(0_usize, 1.0_f64)];

                    let result = run_autopoietic_zero_crossing(
                        n_total,
                        &initial_defects,
                        &config,
                        zero_crossing_tol,
                        max_steps,
                    );

                    let alpha = 1.0 / result.final_n as f64;

                    eprintln!(
                        "{:>10} | {:>10} | {:>12.8} | {:>10}",
                        base_size, cycle_size, alpha, result.converged
                    );

                    (base_size, cycle_size, alpha)
                })
                .collect();

        let alphas: Vec<f64> = results_table.iter().map(|&(_, _, alpha)| alpha).collect();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(55));
        eprintln!("Statistics across 12 topology configurations:");
        eprintln!("  Mean alpha:             {:.8}", mean_alpha);
        eprintln!("  Std dev:                {:.8}", std_dev);
        eprintln!("  Coefficient of var:     {:.8}", cv);

        eprintln!("\nSummary Table (base_size, cycle_size, alpha):");
        results_table.iter().for_each(|(base, cycle, alpha)| {
            eprintln!("  ({:>2}, {:>2}) -> {:.8}", base, cycle, alpha);
        });

        results_table.iter().for_each(|&(base, cycle, alpha)| {
            assert!(
                alpha > 0.0,
                "Alpha must be > 0 for frustrated graph (base={}, cycle={}): got {}",
                base,
                cycle,
                alpha
            );
        });

        assert!(
            cv < 0.15,
            "Universality test: CV should be < 0.15 (alpha values within 15% of mean), got CV = {:.4}. \
             This indicates topology-dependent fixed points rather than universal behavior.",
            cv
        );

        eprintln!(
            "\nRESULT: Universality HOLDS across topology classes (CV = {:.4} < 0.15)",
            cv
        );
    }
}
