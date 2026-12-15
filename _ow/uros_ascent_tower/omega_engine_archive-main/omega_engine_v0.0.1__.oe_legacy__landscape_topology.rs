

#[derive(Debug, Clone, PartialEq)]
pub struct GeneExpressionState {
    pub levels: Vec<f64>,
    pub gene_names: Vec<String>,
}

impl GeneExpressionState {
    pub fn new(levels: Vec<f64>) -> Self {
        let gene_names = (0..levels.len()).map(|i| format!("gene_{}", i)).collect();
        Self { levels, gene_names }
    }

    pub fn with_names(levels: Vec<f64>, names: Vec<String>) -> Self {
        Self {
            levels,
            gene_names: names,
        }
    }

    pub fn dimension(&self) -> usize {
        self.levels.len()
    }

    pub fn distance(&self, other: &Self) -> f64 {
        self.levels
            .iter()
            .zip(other.levels.iter())
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct QuasiPotential {
    pub phi: f64,
    pub state: GeneExpressionState,
    pub gradient: Option<Vec<f64>>,
    pub hessian_eigenvalues: Option<Vec<f64>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Attractor {
    pub id: String,
    pub position: GeneExpressionState,
    pub depth: f64,
    pub stability: f64,
    pub cell_type: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SaddlePoint {
    pub id: String,
    pub position: GeneExpressionState,
    pub potential: f64,
    pub barrier_height: f64,
    pub morse_index: usize,
    pub connects: (String, String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct BasinOfAttraction {
    pub attractor_id: String,
    pub volume: f64,
    pub sample_points: Vec<GeneExpressionState>,
    pub boundary_saddles: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LandscapeTopology {
    pub attractors: Vec<Attractor>,
    pub saddles: Vec<SaddlePoint>,
    pub basins: Vec<BasinOfAttraction>,
    pub transition_graph: Vec<(String, Vec<(String, String)>)>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LandscapeVerdict {
    pub num_attractors: usize,
    pub num_saddles: usize,
    pub is_connected: bool,
    pub min_barrier: f64,
    pub max_barrier: f64,
    pub ruggedness: f64,
    pub h0: usize,
    pub h1_estimate: usize,
}

pub fn compute_quasi_potential_gradient_descent(
    force_field: &dyn Fn(&[f64]) -> Vec<f64>,
    start: &GeneExpressionState,
    reference: &GeneExpressionState,
    max_steps: usize,
    step_size: f64,
) -> QuasiPotential {
    let (final_state, work) = (0..max_steps)
        .try_fold((start.levels.clone(), 0.0_f64), |(state, work_acc), _| {
            let f = force_field(&state);
            let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();

            let dist: f64 = state
                .iter()
                .zip(reference.levels.iter())
                .map(|(a, b)| (a - b).powi(2))
                .sum::<f64>()
                .sqrt();

            (f_norm < 1e-10 || dist < 1e-6)
                .then(|| Err((state.clone(), work_acc)))
                .unwrap_or_else(|| {
                    let new_state: Vec<f64> = state
                        .iter()
                        .zip(f.iter())
                        .map(|(xi, fi)| xi - step_size * fi)
                        .collect();

                    let dw = f.iter().map(|fi| fi.powi(2)).sum::<f64>() * step_size;

                    Ok((new_state, work_acc + dw))
                })
        })
        .unwrap_or_else(|converged| converged);

    let grad = force_field(&final_state)
        .into_iter()
        .map(|fi| -fi)
        .collect();

    QuasiPotential {
        phi: work,
        state: GeneExpressionState::new(final_state),
        gradient: Some(grad),
        hessian_eigenvalues: None,
    }
}

pub fn find_attractor(
    force_field: &dyn Fn(&[f64]) -> Vec<f64>,
    initial: &GeneExpressionState,
    max_steps: usize,
    step_size: f64,
    tolerance: f64,
) -> Option<Attractor> {
    let (final_state, converged) = (0..max_steps)
        .try_fold((initial.levels.clone(), false), |(state, _converged), _| {
            let f = force_field(&state);
            let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();

            (f_norm < tolerance)
                .then(|| Err((state.clone(), true)))
                .unwrap_or_else(|| {
                    let new_state: Vec<f64> = state
                        .iter()
                        .zip(f.iter())
                        .map(|(xi, fi)| xi + step_size * fi)
                        .collect();
                    Ok((new_state, false))
                })
        })
        .unwrap_or_else(|conv| conv);

    converged.then(|| {
        let stability = estimate_stability(&force_field, &final_state);
        let position = GeneExpressionState::new(final_state);

        Attractor {
            id: format!("attractor_{}", rand_id()),
            position,
            depth: 0.0, // Would need reference point for absolute depth
            stability,
            cell_type: None,
        }
    })
}

fn estimate_stability(force_field: &dyn Fn(&[f64]) -> Vec<f64>, state: &[f64]) -> f64 {
    let eps = 1e-6;
    let n = state.len();

    let jacobian: Vec<Vec<f64>> = (0..n)
        .map(|j| {
            let mut perturbed = state.to_vec();
            perturbed[j] += eps;
            let f_plus = force_field(&perturbed);

            perturbed[j] = state[j] - eps;
            let f_minus = force_field(&perturbed);

            f_plus
                .iter()
                .zip(f_minus.iter())
                .map(|(fp, fm)| (fp - fm) / (2.0 * eps))
                .collect()
        })
        .collect();

    let trace: f64 = (0..n).map(|i| jacobian[i][i]).sum();

    -trace
}

fn rand_id() -> u32 {
    static mut COUNTER: u32 = 0;
    unsafe {
        COUNTER = COUNTER.wrapping_add(1);
        COUNTER
    }
}

pub fn find_saddle_between(
    force_field: &dyn Fn(&[f64]) -> Vec<f64>,
    attractor_a: &Attractor,
    attractor_b: &Attractor,
    search_resolution: usize,
) -> Option<SaddlePoint> {
    let n = attractor_a.position.levels.len();
    let dim_match = attractor_b.position.levels.len() == n;

    dim_match.then(|| {
        let candidates: Vec<(f64, Vec<f64>)> = (0..=search_resolution)
            .map(|i| {
                let t = i as f64 / search_resolution as f64;
                let point: Vec<f64> = attractor_a
                    .position
                    .levels
                    .iter()
                    .zip(attractor_b.position.levels.iter())
                    .map(|(a, b)| a * (1.0 - t) + b * t)
                    .collect();
                let f = force_field(&point);
                let f_norm: f64 = f.iter().map(|fi| fi.powi(2)).sum::<f64>().sqrt();
                (f_norm, point)
            })
            .collect();

        candidates
            .iter()
            .enumerate()
            .filter(|(i, _)| *i > 0 && *i < search_resolution) // Exclude endpoints
            .min_by(|(_, (f1, _)), (_, (f2, _))| {
                f1.partial_cmp(f2).unwrap_or(std::cmp::Ordering::Equal)
            })
            .and_then(|(_, (f_norm, point))| {
                (*f_norm < 0.1).then(|| {
                    let position = GeneExpressionState::new(point.clone());

                    let barrier_height = position.distance(&attractor_a.position);

                    SaddlePoint {
                        id: format!("saddle_{}", rand_id()),
                        position,
                        potential: barrier_height, // Simplified
                        barrier_height,
                        morse_index: 1,
                        connects: (attractor_a.id.clone(), attractor_b.id.clone()),
                    }
                })
            })
    })?
}

pub fn construct_landscape(
    attractors: Vec<Attractor>,
    saddles: Vec<SaddlePoint>,
) -> LandscapeTopology {
    let basins: Vec<BasinOfAttraction> = attractors
        .iter()
        .map(|attr| {
            let boundary_saddles: Vec<String> = saddles
                .iter()
                .filter(|s| s.connects.0 == attr.id || s.connects.1 == attr.id)
                .map(|s| s.id.clone())
                .collect();

            BasinOfAttraction {
                attractor_id: attr.id.clone(),
                volume: 1.0, // Would need integration for true volume
                sample_points: vec![attr.position.clone()],
                boundary_saddles,
            }
        })
        .collect();

    let transition_graph: Vec<(String, Vec<(String, String)>)> = attractors
        .iter()
        .map(|attr| {
            let transitions: Vec<(String, String)> = saddles
                .iter()
                .filter_map(|s| {
                    (s.connects.0 == attr.id)
                        .then(|| (s.id.clone(), s.connects.1.clone()))
                        .or_else(|| {
                            (s.connects.1 == attr.id).then(|| (s.id.clone(), s.connects.0.clone()))
                        })
                })
                .collect();
            (attr.id.clone(), transitions)
        })
        .collect();

    LandscapeTopology {
        attractors,
        saddles,
        basins,
        transition_graph,
    }
}

pub fn analyze_landscape(topology: &LandscapeTopology) -> LandscapeVerdict {
    let num_attractors = topology.attractors.len();
    let num_saddles = topology.saddles.len();

    let barriers: Vec<f64> = topology.saddles.iter().map(|s| s.barrier_height).collect();

    let min_barrier = barriers.iter().copied().fold(f64::INFINITY, f64::min);

    let max_barrier = barriers.iter().copied().fold(f64::NEG_INFINITY, f64::max);

    let mean_barrier = barriers.iter().sum::<f64>() / barriers.len().max(1) as f64;
    let variance = barriers
        .iter()
        .map(|b| (b - mean_barrier).powi(2))
        .sum::<f64>()
        / barriers.len().max(1) as f64;
    let ruggedness = variance.sqrt();

    let is_connected = check_connectivity(num_attractors, &topology.transition_graph);

    let h0 = count_components(num_attractors, &topology.transition_graph);

    let h1_estimate = num_saddles.saturating_sub(num_attractors) + h0;

    LandscapeVerdict {
        num_attractors,
        num_saddles,
        is_connected,
        min_barrier: barriers.is_empty().then(|| 0.0).unwrap_or(min_barrier),
        max_barrier: barriers.is_empty().then(|| 0.0).unwrap_or(max_barrier),
        ruggedness,
        h0,
        h1_estimate,
    }
}

fn check_connectivity(num_nodes: usize, graph: &[(String, Vec<(String, String)>)]) -> bool {
    (num_nodes <= 1).then(|| true).unwrap_or_else(|| {
        let neighbors: Vec<Vec<usize>> = graph
            .iter()
            .enumerate()
            .map(|(i, (_, edges))| {
                edges
                    .iter()
                    .filter_map(|(_, neighbor)| graph.iter().position(|(id, _)| id == neighbor))
                    .collect()
            })
            .collect();

        let mut visited = vec![false; num_nodes];
        let mut queue = vec![0usize];
        visited[0] = true;
        let mut count = 1usize;

        while let Some(node) = queue.pop() {
            for &neighbor in &neighbors[node] {
                if !visited[neighbor] {
                    visited[neighbor] = true;
                    count += 1;
                    queue.push(neighbor);
                }
            }
        }

        count == num_nodes
    })
}

fn count_components(num_nodes: usize, graph: &[(String, Vec<(String, String)>)]) -> usize {
    (num_nodes == 0).then(|| 0).unwrap_or_else(|| {
        let neighbors: Vec<Vec<usize>> = graph
            .iter()
            .enumerate()
            .map(|(i, (_, edges))| {
                edges
                    .iter()
                    .filter_map(|(_, neighbor)| graph.iter().position(|(id, _)| id == neighbor))
                    .collect()
            })
            .collect();

        let mut visited = vec![false; num_nodes];
        let mut components = 0usize;

        for start in 0..num_nodes {
            if !visited[start] {
                components += 1;
                let mut queue = vec![start];
                visited[start] = true;

                while let Some(node) = queue.pop() {
                    for &neighbor in &neighbors[node] {
                        if !visited[neighbor] {
                            visited[neighbor] = true;
                            queue.push(neighbor);
                        }
                    }
                }
            }
        }

        components
    })
}

pub fn compute_landscape_curvature(
    force_field: &dyn Fn(&[f64]) -> Vec<f64>,
    state: &GeneExpressionState,
    eps: f64,
) -> Vec<f64> {
    let n = state.levels.len();

    let hessian_diag: Vec<f64> = (0..n)
        .map(|i| {
            let mut plus = state.levels.clone();
            let mut minus = state.levels.clone();
            plus[i] += eps;
            minus[i] -= eps;

            let f_plus = force_field(&plus);
            let f_minus = force_field(&minus);

            let jac_ii = (f_plus[i] - f_minus[i]) / (2.0 * eps);

            -jac_ii
        })
        .collect();

    hessian_diag
}

pub fn classify_critical_point(hessian_eigenvalues: &[f64]) -> CriticalPointType {
    let num_negative = hessian_eigenvalues.iter().filter(|&&e| e < -1e-10).count();

    let num_zero = hessian_eigenvalues
        .iter()
        .filter(|&&e| e.abs() < 1e-10)
        .count();

    match (num_negative, num_zero) {
        (0, 0) => CriticalPointType::Minimum,    // Attractor
        (0, _) => CriticalPointType::Degenerate, // Flat direction
        (1, 0) => CriticalPointType::Saddle1,    // Transition state
        (2, 0) => CriticalPointType::Saddle2,    // Higher-order saddle
        (_, _) => CriticalPointType::Other,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CriticalPointType {
    Minimum,
    Saddle1,
    Saddle2,
    Degenerate,
    Other,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gene_expression_state_creation() {
        let state = GeneExpressionState::new(vec![0.5, 0.3, 0.8]);
        assert_eq!(state.dimension(), 3);
        assert_eq!(state.gene_names.len(), 3);
    }

    #[test]
    fn test_gene_expression_distance() {
        let s1 = GeneExpressionState::new(vec![0.0, 0.0]);
        let s2 = GeneExpressionState::new(vec![3.0, 4.0]);
        assert!(
            (s1.distance(&s2) - 5.0).abs() < 1e-10,
            "Distance should be 5"
        );
    }

    #[test]
    fn test_quasi_potential_gradient_system() {
        let force = |x: &[f64]| vec![-x[0]];
        let start = GeneExpressionState::new(vec![1.0]);
        let reference = GeneExpressionState::new(vec![0.0]);

        let qp = compute_quasi_potential_gradient_descent(&force, &start, &reference, 1000, 0.1);

        assert!(
            qp.state.levels[0].abs() < 0.5,
            "Should approach reference: {:?}",
            qp.state.levels
        );
    }

    #[test]
    fn test_find_attractor_simple() {
        let force = |x: &[f64]| vec![-x[0]];
        let initial = GeneExpressionState::new(vec![1.0]);

        let attractor = find_attractor(&force, &initial, 1000, 0.1, 1e-4);

        assert!(attractor.is_some(), "Should find attractor");
        let attr = attractor.unwrap();
        assert!(
            attr.position.levels[0].abs() < 0.01,
            "Attractor should be near x=0: {}",
            attr.position.levels[0]
        );
    }

    #[test]
    fn test_find_attractor_bistable() {
        let force = |x: &[f64]| vec![x[0] - x[0].powi(3)];

        let initial_pos = GeneExpressionState::new(vec![0.5]);
        let attr_pos = find_attractor(&force, &initial_pos, 1000, 0.1, 1e-4);
        assert!(attr_pos.is_some(), "Should find positive attractor");
        let pos = attr_pos.unwrap();
        assert!(
            (pos.position.levels[0] - 1.0).abs() < 0.1,
            "Should converge to x=1: {}",
            pos.position.levels[0]
        );

        let initial_neg = GeneExpressionState::new(vec![-0.5]);
        let attr_neg = find_attractor(&force, &initial_neg, 1000, 0.1, 1e-4);
        assert!(attr_neg.is_some(), "Should find negative attractor");
        let neg = attr_neg.unwrap();
        assert!(
            (neg.position.levels[0] + 1.0).abs() < 0.1,
            "Should converge to x=-1: {}",
            neg.position.levels[0]
        );
    }

    #[test]
    fn test_construct_simple_landscape() {
        let attr_a = Attractor {
            id: "A".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: Some("stem".to_string()),
        };

        let attr_b = Attractor {
            id: "B".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: Some("differentiated".to_string()),
        };

        let saddle = SaddlePoint {
            id: "S_AB".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 1.0,
            barrier_height: 1.0,
            morse_index: 1,
            connects: ("A".to_string(), "B".to_string()),
        };

        let landscape = construct_landscape(vec![attr_a, attr_b], vec![saddle]);

        assert_eq!(landscape.attractors.len(), 2);
        assert_eq!(landscape.saddles.len(), 1);
        assert_eq!(landscape.basins.len(), 2);
    }

    #[test]
    fn test_analyze_landscape_connectivity() {
        let attr_a = Attractor {
            id: "A".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let attr_b = Attractor {
            id: "B".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let saddle = SaddlePoint {
            id: "S_AB".to_string(),
            position: GeneExpressionState::new(vec![0.5]),
            potential: 1.0,
            barrier_height: 1.0,
            morse_index: 1,
            connects: ("A".to_string(), "B".to_string()),
        };

        let landscape = construct_landscape(vec![attr_a, attr_b], vec![saddle]);
        let verdict = analyze_landscape(&landscape);

        assert_eq!(verdict.num_attractors, 2);
        assert_eq!(verdict.num_saddles, 1);
        assert!(verdict.is_connected, "Landscape should be connected");
        assert_eq!(verdict.h0, 1, "Single component");
    }

    #[test]
    fn test_disconnected_landscape() {
        let attr_a = Attractor {
            id: "A".to_string(),
            position: GeneExpressionState::new(vec![0.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let attr_b = Attractor {
            id: "B".to_string(),
            position: GeneExpressionState::new(vec![1.0]),
            depth: 0.0,
            stability: 1.0,
            cell_type: None,
        };

        let landscape = construct_landscape(vec![attr_a, attr_b], vec![]);
        let verdict = analyze_landscape(&landscape);

        assert!(!verdict.is_connected, "Landscape should be disconnected");
        assert_eq!(verdict.h0, 2, "Two isolated components");
    }

    #[test]
    fn test_classify_minimum() {
        let eigenvalues = vec![1.0, 2.0, 3.0];
        assert_eq!(
            classify_critical_point(&eigenvalues),
            CriticalPointType::Minimum
        );
    }

    #[test]
    fn test_classify_saddle1() {
        let eigenvalues = vec![-1.0, 2.0, 3.0];
        assert_eq!(
            classify_critical_point(&eigenvalues),
            CriticalPointType::Saddle1
        );
    }

    #[test]
    fn test_classify_saddle2() {
        let eigenvalues = vec![-1.0, -2.0, 3.0];
        assert_eq!(
            classify_critical_point(&eigenvalues),
            CriticalPointType::Saddle2
        );
    }

    #[test]
    fn test_curvature_at_attractor() {
        let force = |x: &[f64]| vec![-x[0]];
        let state = GeneExpressionState::new(vec![0.0]);

        let curvature = compute_landscape_curvature(&force, &state, 1e-5);

        assert!(
            curvature[0] > 0.0,
            "Curvature at attractor should be positive: {}",
            curvature[0]
        );
    }
}
