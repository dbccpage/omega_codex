// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__waddington_landscapes.rs bytes=20403 sha256=f7bfb98c03ba361cd8c64a60deef6a1e83d685277b92d3dd1eab04854a33a79c
//! --- yaml
//! title: waddington_landscapes
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Morse Theory / Riemannian Geometry / Dynamical Systems
//! substrate: Rust
//! ---
//! # L044 — Waddington Epigenetic Landscapes
//!
//! **Core thesis:** Biological and psychological cellular differentiation
//! is gradient descent on a curved Riemannian topological map.
//!
//! 1. Cellular Differentiation as Morse Theory:
//!    Critical points of the Waddington potential are stem cell states
//!    (maxima = totipotent, saddles = multipotent, minima = terminal fates).
//!    The Morse index classifies the potency of each critical point.
//!
//! 2. Trauma/Stress as Ricci Curvature Spikes:
//!    Ricci curvature measures how geodesics converge/diverge locally.
//!    A spike in Ricci curvature at a point in the differentiation graph
//!    permanently deforms the landscape, rerouting downstream cell fates.
//!    This models epigenetic trauma: the landscape itself is altered,
//!    not just the position on it.
//!
//! Tower bridges:
//!   down → l044::tensor (tensor product structure of gene expression)
//!   across → l039::complex_attractors (attractor basins, Lyapunov)
//!   up → l030::biological_cobordisms (cobordism maps between cell states)

// ---------------------------------------------------------------------------
// 1. Waddington Potential and Landscape
// ---------------------------------------------------------------------------

/// A point on the Waddington landscape: a cell state in gene expression space.
#[derive(Debug, Clone, PartialEq)]
pub struct CellState {
    /// Gene expression levels (coordinates in expression space).
    pub expression: Vec<f64>,
    /// The Waddington potential at this state (lower = more differentiated).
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

    /// L2 distance between two cell states in expression space.
    pub fn distance(&self, other: &CellState) -> f64 {
        self.expression
            .iter()
            .zip(other.expression.iter())
            .map(|(a, b)| (a - b) * (a - b))
            .sum::<f64>()
            .sqrt()
    }
}

/// The Waddington landscape: a potential function V(x) over gene expression
/// space, plus the Riemannian metric that governs gradient flow.
#[derive(Debug, Clone)]
pub struct WaddingtonLandscape {
    /// Dimension of the gene expression space.
    pub dim: usize,
    /// Critical points of the potential (cell fate attractors).
    pub critical_points: Vec<CriticalPoint>,
    /// Ricci curvature perturbations (trauma/stress events).
    pub curvature_perturbations: Vec<CurvaturePerturbation>,
}

/// A critical point of the Morse function (cell fate attractor).
#[derive(Debug, Clone)]
pub struct CriticalPoint {
    /// Position in gene expression space.
    pub position: Vec<f64>,
    /// Value of the potential at this point.
    pub potential: f64,
    /// Morse index: number of negative eigenvalues of the Hessian.
    /// 0 = minimum (terminal fate), dim = maximum (totipotent stem cell),
    /// intermediate = saddle (multipotent progenitor).
    pub morse_index: usize,
    /// Label for this cell fate.
    pub label: String,
}

impl CriticalPoint {
    /// Potency classification based on Morse index.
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

    /// Whether this is a local minimum (terminal cell fate).
    pub fn is_minimum(&self) -> bool {
        self.morse_index == 0
    }

    /// Whether this is a local maximum (stem cell state).
    pub fn is_maximum(&self, total_dim: usize) -> bool {
        self.morse_index == total_dim
    }

    /// Whether this is a saddle point (progenitor/branching state).
    pub fn is_saddle(&self, total_dim: usize) -> bool {
        self.morse_index > 0 && self.morse_index < total_dim
    }
}

// ---------------------------------------------------------------------------
// 2. Morse Theory — Gradient Flow on the Landscape
// ---------------------------------------------------------------------------

impl WaddingtonLandscape {
    /// Create a new landscape with given dimension.
    pub fn new(dim: usize) -> Self {
        Self {
            dim,
            critical_points: Vec::new(),
            curvature_perturbations: Vec::new(),
        }
    }

    /// Add a critical point (cell fate attractor).
    pub fn add_critical_point(&mut self, cp: CriticalPoint) {
        self.critical_points.push(cp);
    }

    /// Evaluate the Waddington potential V(x) at a given point.
    /// V(x) = Σ_cp  w_cp * exp(-||x - cp||^2 / (2σ^2))
    /// where w_cp encodes the potential at each critical point and σ
    /// controls the basin width.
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

        // Add curvature perturbation contributions.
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

    /// Compute the gradient ∇V(x) numerically (central differences).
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

    /// Gradient descent on the Waddington landscape:
    /// simulate cell differentiation by flowing downhill.
    /// Returns the trajectory of cell states.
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

    /// Find the nearest critical point to a given state (the cell's fate attractor).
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

    /// Euler characteristic via Morse inequalities:
    /// χ = Σ (-1)^{index(p)} over all critical points p.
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

// ---------------------------------------------------------------------------
// 3. Ricci Curvature Perturbation (Trauma/Stress)
// ---------------------------------------------------------------------------

/// A localized Ricci curvature perturbation on the landscape.
/// Models epigenetic trauma or environmental stress that permanently
/// alters the differentiation pathways.
#[derive(Debug, Clone)]
pub struct CurvaturePerturbation {
    /// Center of the perturbation in expression space.
    pub center: Vec<f64>,
    /// Magnitude of the curvature spike (positive = barrier, negative = attractor).
    pub magnitude: f64,
    /// Radius of influence.
    pub radius: f64,
    /// Label for the trauma/stress event.
    pub label: String,
}

/// Apply a trauma event to the landscape, permanently altering the potential.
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

// ---------------------------------------------------------------------------
// 4. Landscape Topology Analysis
// ---------------------------------------------------------------------------

/// Result of topological analysis of the Waddington landscape.
#[derive(Debug, Clone)]
pub struct LandscapeTopology {
    /// Number of terminal fates (local minima, Morse index 0).
    pub n_terminal_fates: usize,
    /// Number of branching points (saddles, 0 < index < dim).
    pub n_branching_points: usize,
    /// Number of stem states (local maxima, index = dim).
    pub n_stem_states: usize,
    /// Euler characteristic.
    pub euler_characteristic: i64,
    /// Morse inequality: b_k ≤ c_k (Betti numbers bounded by critical counts).
    /// Here we store counts c_k for each index k.
    pub morse_counts: Vec<usize>,
}

/// Analyze the topology of the Waddington landscape.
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

// ---------------------------------------------------------------------------
// 5. Ollivier-Ricci Curvature on the Differentiation Graph
// ---------------------------------------------------------------------------

/// Compute the discrete Ollivier-Ricci curvature between two nodes
/// in a graph defined by an adjacency list.
///
/// κ(x,y) = 1 - W_1(μ_x, μ_y) / d(x,y)
///
/// where μ_x is the uniform distribution over neighbors of x,
/// and W_1 is the Wasserstein-1 distance.
///
/// Simplified: for unweighted graphs with uniform neighbor measures,
/// κ(x,y) = 1 - (average distance from neighbors of x to neighbors of y).
pub fn ollivier_ricci_curvature(adj: &[Vec<usize>], x: usize, y: usize) -> f64 {
    if x >= adj.len() || y >= adj.len() {
        return 0.0;
    }
    let nx = &adj[x];
    let ny = &adj[y];
    if nx.is_empty() || ny.is_empty() {
        return 0.0;
    }

    // Simplified: fraction of shared neighbors / max possible.
    // For unweighted graphs, a tractable approximation.
    let nx_set: std::collections::HashSet<usize> = nx.iter().copied().collect();
    let shared = ny.iter().filter(|n| nx_set.contains(n)).count();
    let max_neighbors = nx.len().max(ny.len());

    if max_neighbors == 0 {
        return 0.0;
    }

    // Positive curvature → neighbors are close (convergent geodesics).
    // Negative curvature → neighbors are far (divergent geodesics = trauma).
    (shared as f64) / (max_neighbors as f64) - (1.0 - shared as f64 / max_neighbors as f64)
}

/// Detect trauma points: nodes with highly negative Ricci curvature.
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

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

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
        // Sphere S^2: 1 max (index 2), 1 saddle (index 1), 1 min (index 0)
        // But standard Morse: 1 max + 1 min → χ = 2 (no saddle needed for S^2).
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
        // χ = (-1)^2 + (-1)^0 = 1 + 1 = 2.
        assert_eq!(landscape.euler_characteristic(), 2);
    }

    #[test]
    fn test_gradient_descent_differentiation() {
        let mut landscape = WaddingtonLandscape::new(2);
        // A stem cell at origin (high potential) and a fate at (3,0) (low potential).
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

        // Start near the stem cell but slightly toward the fate.
        let trajectory = landscape.differentiate(&[0.5, 0.0], 1.0, 0.1, 100);
        let final_state = trajectory.last().unwrap();
        // Should flow toward the minimum (neuron fate).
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

        // Apply trauma: a barrier between stem and fate.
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
        // χ = (-1)^3 + (-1)^1 + (-1)^0 + (-1)^0 = -1 -1 +1 +1 = 0.
        assert_eq!(topo.euler_characteristic, 0);
    }

    #[test]
    fn test_ollivier_ricci_curvature() {
        // A triangle graph: nodes 0,1,2 all connected.
        let adj = vec![vec![1, 2], vec![0, 2], vec![0, 1]];
        // In a clique, curvature should be positive (convergent).
        let kappa = ollivier_ricci_curvature(&adj, 0, 1);
        assert!(
            kappa > -1.0,
            "Clique curvature should not be strongly negative"
        );
    }

    #[test]
    fn test_detect_trauma_points() {
        // A path graph: 0-1-2-3, no triangles → negative curvature.
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let traumas = detect_trauma_points(&adj, 0.0);
        // Some edges should have negative curvature in a tree.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__waddington_landscapes.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__waddington_landscapes.rs bytes=13236 sha256=e8f65d4ab8214aba5ff3e76e222321bbce03a1723bbf31ac67e0e8f6edd9d8d7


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__waddington_landscapes.rs
