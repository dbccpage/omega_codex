

#[derive(Debug, Clone, PartialEq)]
pub struct CellState {
    pub expression: Vec<f64>,
    pub potential: f64,
}

impl CellState {
    pub fn new(expression: Vec<f64>, potential: f64) -> Self {
        Self {
            expression,
            potential,
        }
    }

    pub fn dim(&self) -> usize {
        self.expression.len()
    }

    pub fn distance(&self, other: &CellState) -> f64 {
        self.expression
            .iter()
            .zip(other.expression.iter())
            .map(|(a, b)| (a - b) * (a - b))
            .sum::<f64>()
            .sqrt()
    }
}

#[derive(Debug, Clone)]
pub struct WaddingtonLandscape {
    pub dim: usize,
    pub critical_points: Vec<CriticalPoint>,
    pub curvature_perturbations: Vec<CurvaturePerturbation>,
}

#[derive(Debug, Clone)]
pub struct CriticalPoint {
    pub position: Vec<f64>,
    pub potential: f64,
    pub morse_index: usize,
    pub label: String,
}

impl CriticalPoint {
    pub fn potency(&self, total_dim: usize) -> &'static str {
        if self.morse_index == total_dim {
            "totipotent"
        } else if self.morse_index >= total_dim / 2 {
            "multipotent"
        } else if self.morse_index > 0 {
            "oligopotent"
        } else {
            "terminally_differentiated"
        }
    }

    pub fn is_minimum(&self) -> bool {
        self.morse_index == 0
    }

    pub fn is_maximum(&self, total_dim: usize) -> bool {
        self.morse_index == total_dim
    }

    pub fn is_saddle(&self, total_dim: usize) -> bool {
        self.morse_index > 0 && self.morse_index < total_dim
    }
}

impl WaddingtonLandscape {
    pub fn new(dim: usize) -> Self {
        Self {
            dim,
            critical_points: Vec::new(),
            curvature_perturbations: Vec::new(),
        }
    }

    pub fn add_critical_point(&mut self, cp: CriticalPoint) {
        self.critical_points.push(cp);
    }

    pub fn potential(&self, x: &[f64], sigma: f64) -> f64 {
        let sigma_sq = sigma * sigma;
        let mut v = 0.0_f64;
        for cp in &self.critical_points {
            let dist_sq: f64 = x
                .iter()
                .zip(cp.position.iter())
                .map(|(a, b)| (a - b) * (a - b))
                .sum();
            v += cp.potential * (-dist_sq / (2.0 * sigma_sq)).exp();
        }

        for pert in &self.curvature_perturbations {
            let dist_sq: f64 = x
                .iter()
                .zip(pert.center.iter())
                .map(|(a, b)| (a - b) * (a - b))
                .sum();
            v += pert.magnitude * (-dist_sq / (2.0 * pert.radius * pert.radius)).exp();
        }

        v
    }

    pub fn gradient(&self, x: &[f64], sigma: f64) -> Vec<f64> {
        let h = 1e-6;
        let mut grad = vec![0.0; x.len()];
        let mut x_plus = x.to_vec();
        let mut x_minus = x.to_vec();
        for i in 0..x.len() {
            x_plus[i] = x[i] + h;
            x_minus[i] = x[i] - h;
            grad[i] =
                (self.potential(&x_plus, sigma) - self.potential(&x_minus, sigma)) / (2.0 * h);
            x_plus[i] = x[i];
            x_minus[i] = x[i];
        }
        grad
    }

    pub fn differentiate(
        &self,
        initial: &[f64],
        sigma: f64,
        learning_rate: f64,
        steps: usize,
    ) -> Vec<CellState> {
        let mut trajectory = Vec::with_capacity(steps + 1);
        let mut x = initial.to_vec();
        trajectory.push(CellState::new(x.clone(), self.potential(&x, sigma)));

        for _ in 0..steps {
            let grad = self.gradient(&x, sigma);
            for i in 0..x.len() {
                x[i] -= learning_rate * grad[i];
            }
            trajectory.push(CellState::new(x.clone(), self.potential(&x, sigma)));
        }

        trajectory
    }

    pub fn nearest_fate(&self, x: &[f64]) -> Option<(usize, f64)> {
        if self.critical_points.is_empty() {
            return None;
        }
        let mut best_idx = 0;
        let mut best_dist = f64::INFINITY;
        for (i, cp) in self.critical_points.iter().enumerate() {
            let dist: f64 = x
                .iter()
                .zip(cp.position.iter())
                .map(|(a, b)| (a - b) * (a - b))
                .sum::<f64>()
                .sqrt();
            if dist < best_dist {
                best_dist = dist;
                best_idx = i;
            }
        }
        Some((best_idx, best_dist))
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.critical_points
            .iter()
            .map(|cp| {
                if cp.morse_index % 2 == 0 {
                    1_i64
                } else {
                    -1_i64
                }
            })
            .sum()
    }
}

#[derive(Debug, Clone)]
pub struct CurvaturePerturbation {
    pub center: Vec<f64>,
    pub magnitude: f64,
    pub radius: f64,
    pub label: String,
}

pub fn apply_trauma(
    landscape: &mut WaddingtonLandscape,
    center: Vec<f64>,
    magnitude: f64,
    radius: f64,
    label: &str,
) {
    landscape
        .curvature_perturbations
        .push(CurvaturePerturbation {
            center,
            magnitude,
            radius,
            label: label.to_string(),
        });
}

#[derive(Debug, Clone)]
pub struct LandscapeTopology {
    pub n_terminal_fates: usize,
    pub n_branching_points: usize,
    pub n_stem_states: usize,
    pub euler_characteristic: i64,
    pub morse_counts: Vec<usize>,
}

pub fn analyze_topology(landscape: &WaddingtonLandscape) -> LandscapeTopology {
    let dim = landscape.dim;
    let mut morse_counts = vec![0_usize; dim + 1];
    let mut n_terminal = 0_usize;
    let mut n_branching = 0_usize;
    let mut n_stem = 0_usize;

    for cp in &landscape.critical_points {
        let idx = cp.morse_index.min(dim);
        morse_counts[idx] += 1;
        if cp.is_minimum() {
            n_terminal += 1;
        } else if cp.is_maximum(dim) {
            n_stem += 1;
        } else {
            n_branching += 1;
        }
    }

    LandscapeTopology {
        n_terminal_fates: n_terminal,
        n_branching_points: n_branching,
        n_stem_states: n_stem,
        euler_characteristic: landscape.euler_characteristic(),
        morse_counts,
    }
}

pub fn ollivier_ricci_curvature(adj: &[Vec<usize>], x: usize, y: usize) -> f64 {
    if x >= adj.len() || y >= adj.len() {
        return 0.0;
    }
    let nx = &adj[x];
    let ny = &adj[y];
    if nx.is_empty() || ny.is_empty() {
        return 0.0;
    }

    let nx_set: std::collections::HashSet<usize> = nx.iter().copied().collect();
    let shared = ny.iter().filter(|n| nx_set.contains(n)).count();
    let max_neighbors = nx.len().max(ny.len());

    if max_neighbors == 0 {
        return 0.0;
    }

    (shared as f64) / (max_neighbors as f64) - (1.0 - shared as f64 / max_neighbors as f64)
}

pub fn detect_trauma_points(adj: &[Vec<usize>], threshold: f64) -> Vec<(usize, usize, f64)> {
    let mut trauma_edges = Vec::new();
    for (x, neighbors) in adj.iter().enumerate() {
        for &y in neighbors {
            if y > x {
                let kappa = ollivier_ricci_curvature(adj, x, y);
                if kappa < threshold {
                    trauma_edges.push((x, y, kappa));
                }
            }
        }
    }
    trauma_edges
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_critical_point_potency() {
        let stem = CriticalPoint {
            position: vec![0.0, 0.0, 0.0],
            potential: 10.0,
            morse_index: 3,
            label: "stem_cell".to_string(),
        };
        assert_eq!(stem.potency(3), "totipotent");
        assert!(stem.is_maximum(3));

        let progenitor = CriticalPoint {
            position: vec![1.0, 0.0, 0.0],
            potential: 5.0,
            morse_index: 1,
            label: "progenitor".to_string(),
        };
        assert_eq!(progenitor.potency(3), "oligopotent");
        assert!(progenitor.is_saddle(3));

        let terminal = CriticalPoint {
            position: vec![2.0, 0.0, 0.0],
            potential: 0.0,
            morse_index: 0,
            label: "neuron".to_string(),
        };
        assert_eq!(terminal.potency(3), "terminally_differentiated");
        assert!(terminal.is_minimum());
    }

    #[test]
    fn test_euler_characteristic() {
        let mut landscape = WaddingtonLandscape::new(2);
        landscape.add_critical_point(CriticalPoint {
            position: vec![0.0, 0.0],
            potential: 10.0,
            morse_index: 2,
            label: "stem".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![1.0, 0.0],
            potential: 0.0,
            morse_index: 0,
            label: "fate_A".to_string(),
        });
        assert_eq!(landscape.euler_characteristic(), 2);
    }

    #[test]
    fn test_gradient_descent_differentiation() {
        let mut landscape = WaddingtonLandscape::new(2);
        landscape.add_critical_point(CriticalPoint {
            position: vec![0.0, 0.0],
            potential: 10.0,
            morse_index: 2,
            label: "stem".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![3.0, 0.0],
            potential: -5.0,
            morse_index: 0,
            label: "neuron".to_string(),
        });

        let trajectory = landscape.differentiate(&[0.5, 0.0], 1.0, 0.1, 100);
        let final_state = trajectory.last().unwrap();
        let (nearest_idx, _dist) = landscape.nearest_fate(&final_state.expression).unwrap();
        assert_eq!(
            landscape.critical_points[nearest_idx].label, "neuron",
            "Cell should differentiate toward neuron fate"
        );
    }

    #[test]
    fn test_trauma_alters_landscape() {
        let mut landscape = WaddingtonLandscape::new(2);
        landscape.add_critical_point(CriticalPoint {
            position: vec![0.0, 0.0],
            potential: 10.0,
            morse_index: 2,
            label: "stem".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![3.0, 0.0],
            potential: -5.0,
            morse_index: 0,
            label: "neuron".to_string(),
        });

        let sigma = 1.0;
        let v_before = landscape.potential(&[1.5, 0.0], sigma);

        apply_trauma(
            &mut landscape,
            vec![1.5, 0.0],
            20.0,
            0.5,
            "early_life_stress",
        );

        let v_after = landscape.potential(&[1.5, 0.0], sigma);
        assert!(
            v_after > v_before,
            "Trauma should raise the potential barrier: before={v_before}, after={v_after}"
        );
    }

    #[test]
    fn test_landscape_topology() {
        let mut landscape = WaddingtonLandscape::new(3);
        landscape.add_critical_point(CriticalPoint {
            position: vec![0.0; 3],
            potential: 10.0,
            morse_index: 3,
            label: "stem".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![1.0, 0.0, 0.0],
            potential: 5.0,
            morse_index: 1,
            label: "progenitor".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![2.0, 0.0, 0.0],
            potential: 0.0,
            morse_index: 0,
            label: "neuron".to_string(),
        });
        landscape.add_critical_point(CriticalPoint {
            position: vec![2.0, 1.0, 0.0],
            potential: 0.0,
            morse_index: 0,
            label: "astrocyte".to_string(),
        });

        let topo = analyze_topology(&landscape);
        assert_eq!(topo.n_stem_states, 1);
        assert_eq!(topo.n_branching_points, 1);
        assert_eq!(topo.n_terminal_fates, 2);
        assert_eq!(topo.euler_characteristic, 0);
    }

    #[test]
    fn test_ollivier_ricci_curvature() {
        let adj = vec![vec![1, 2], vec![0, 2], vec![0, 1]];
        let kappa = ollivier_ricci_curvature(&adj, 0, 1);
        assert!(
            kappa > -1.0,
            "Clique curvature should not be strongly negative"
        );
    }

    #[test]
    fn test_detect_trauma_points() {
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let traumas = detect_trauma_points(&adj, 0.0);
        assert!(
            !traumas.is_empty(),
            "Tree-like graph should have negative-curvature edges"
        );
    }

    #[test]
    fn test_cell_state_distance() {
        let a = CellState::new(vec![0.0, 0.0], 5.0);
        let b = CellState::new(vec![3.0, 4.0], 0.0);
        assert!((a.distance(&b) - 5.0).abs() < 1e-10);
    }
}
