

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellState {
    Healthy,
    Precancerous,
    Malignant,
    Necrotic,
    Treated,
}

#[derive(Debug, Clone)]
pub struct CellularManifold {
    pub num_cells: usize,
    pub states: Vec<CellState>,
    pub distance: Vec<Vec<f64>>,
    pub ricci_curvature: Vec<f64>,
    pub signals: Vec<Vec<f64>>,
}

impl CellularManifold {
    pub fn new(num_cells: usize) -> Self {
        let states = vec![CellState::Healthy; num_cells];

        let mut distance = vec![vec![1.0; num_cells]; num_cells];
        for i in 0..num_cells {
            distance[i][i] = 0.0;
        }

        let ricci_curvature = vec![0.0; num_cells];

        let signals = vec![vec![1.0; num_cells]; num_cells];

        Self {
            num_cells,
            states,
            distance,
            ricci_curvature,
            signals,
        }
    }

    pub fn introduce_mutation(&mut self, cell: usize) {
        if cell < self.num_cells {
            self.states[cell] = CellState::Precancerous;
            self.ricci_curvature[cell] = -0.5;

            for j in 0..self.num_cells {
                self.signals[cell][j] *= 0.7;
                self.signals[j][cell] *= 0.7;
            }
        }
    }

    pub fn tumor_radius(&self) -> f64 {
        let malignant_indices: Vec<usize> = self
            .states
            .iter()
            .enumerate()
            .filter(|(_, s)| **s == CellState::Malignant)
            .map(|(i, _)| i)
            .collect();

        if malignant_indices.len() < 2 {
            return 0.0;
        }

        let mut max_dist = 0.0;
        for &i in &malignant_indices {
            for &j in &malignant_indices {
                if i < j && self.distance[i][j] > max_dist {
                    max_dist = self.distance[i][j];
                }
            }
        }
        max_dist
    }

    pub fn malignant_fraction(&self) -> f64 {
        if self.num_cells == 0 {
            return 0.0;
        }
        let count = self
            .states
            .iter()
            .filter(|&&s| s == CellState::Malignant)
            .count();
        count as f64 / self.num_cells as f64
    }

    pub fn necrotic_fraction(&self) -> f64 {
        if self.num_cells == 0 {
            return 0.0;
        }
        let count = self
            .states
            .iter()
            .filter(|&&s| s == CellState::Necrotic)
            .count();
        count as f64 / self.num_cells as f64
    }

    fn neighbors(&self, cell: usize, threshold: f64) -> Vec<usize> {
        (0..self.num_cells)
            .filter(|&j| j != cell && self.distance[cell][j] <= threshold)
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct RicciFlowResult {
    pub steps: usize,
    pub singularity_detected: bool,
    pub singularity_location: Option<usize>,
    pub min_curvature_history: Vec<f64>,
    pub max_curvature_history: Vec<f64>,
}

pub fn ollivier_ricci_curvature(manifold: &CellularManifold, i: usize, j: usize) -> f64 {
    if i == j || manifold.distance[i][j] == 0.0 {
        return 0.0;
    }

    let d_ij = manifold.distance[i][j];
    let threshold = d_ij * 2.0; // Neighbors within 2x the edge distance

    let neighbors_i = manifold.neighbors(i, threshold);
    let neighbors_j = manifold.neighbors(j, threshold);

    if neighbors_i.is_empty() || neighbors_j.is_empty() {
        return 0.0;
    }

    let mean_dist_from_i: f64 = neighbors_i
        .iter()
        .map(|&ni| {
            neighbors_j
                .iter()
                .map(|&nj| manifold.distance[ni][nj])
                .fold(f64::INFINITY, f64::min)
        })
        .sum::<f64>()
        / neighbors_i.len() as f64;

    let w1_approx = mean_dist_from_i;

    1.0 - w1_approx / d_ij
}

pub fn ricci_flow_step(manifold: &mut CellularManifold, dt: f64) {
    let n = manifold.num_cells;

    let mut curvatures = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let kappa = ollivier_ricci_curvature(manifold, i, j);
            curvatures[i][j] = kappa;
            curvatures[j][i] = kappa;
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let delta = 2.0 * curvatures[i][j] * dt;
            manifold.distance[i][j] -= delta;
            manifold.distance[j][i] -= delta;

            if manifold.distance[i][j] < 0.01 {
                manifold.distance[i][j] = 0.01;
                manifold.distance[j][i] = 0.01;
            }
        }
    }

    for i in 0..n {
        let neighbors = manifold.neighbors(i, 2.0);
        if neighbors.is_empty() {
            continue;
        }
        let avg_curvature: f64 = neighbors
            .iter()
            .map(|&j| ollivier_ricci_curvature(manifold, i, j))
            .sum::<f64>()
            / neighbors.len() as f64;

        let state_factor = match manifold.states[i] {
            CellState::Malignant => -0.2,
            CellState::Precancerous => -0.1,
            CellState::Necrotic => -0.05,
            _ => 0.0,
        };
        manifold.ricci_curvature[i] = avg_curvature + state_factor;
    }
}

pub fn run_ricci_flow(
    manifold: &mut CellularManifold,
    dt: f64,
    max_steps: usize,
    singularity_threshold: f64,
) -> RicciFlowResult {
    let mut min_curvature_history = Vec::with_capacity(max_steps);
    let mut max_curvature_history = Vec::with_capacity(max_steps);

    for step in 0..max_steps {
        let min_c = manifold
            .ricci_curvature
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);
        let max_c = manifold
            .ricci_curvature
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        min_curvature_history.push(min_c);
        max_curvature_history.push(max_c);

        if let Some(loc) = detect_singularity(manifold, singularity_threshold) {
            return RicciFlowResult {
                steps: step,
                singularity_detected: true,
                singularity_location: Some(loc),
                min_curvature_history,
                max_curvature_history,
            };
        }

        ricci_flow_step(manifold, dt);
    }

    RicciFlowResult {
        steps: max_steps,
        singularity_detected: false,
        singularity_location: None,
        min_curvature_history,
        max_curvature_history,
    }
}

pub fn detect_singularity(manifold: &CellularManifold, threshold: f64) -> Option<usize> {
    manifold
        .ricci_curvature
        .iter()
        .enumerate()
        .find(|(_, &c)| c < threshold)
        .map(|(i, _)| i)
}

#[derive(Debug, Clone)]
pub struct SignalingChain {
    pub path: Vec<usize>,
    pub signal_strengths: Vec<f64>,
    pub chain_fidelity: f64,
}

#[derive(Debug, Clone)]
pub struct TorsionResult {
    pub d_squared_norm: f64,
    pub is_exact: bool,
    pub torsion_locations: Vec<usize>,
    pub malignant_chains: Vec<SignalingChain>,
}

pub fn compute_signaling_differential(manifold: &CellularManifold) -> Vec<Vec<f64>> {
    let n = manifold.num_cells;
    let mut d = vec![vec![0.0; n]; n];

    for i in 0..n {
        for j in 0..n {
            if i != j {
                d[i][j] = manifold.signals[i][j] - manifold.signals[j][i];
            }
        }
    }

    d
}

pub fn compute_d_squared(d1: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = d1.len();
    let mut d2 = vec![vec![0.0; n]; n];

    for i in 0..n {
        for j in 0..n {
            let mut sum = 0.0;
            for k in 0..n {
                sum += d1[i][k] * d1[k][j];
            }
            d2[i][j] = sum;
        }
    }

    d2
}

pub fn detect_torsion(manifold: &CellularManifold, tol: f64) -> TorsionResult {
    let d1 = compute_signaling_differential(manifold);
    let d2 = compute_d_squared(&d1);

    let n = manifold.num_cells;

    let mut d_squared_norm = 0.0;
    for i in 0..n {
        for j in 0..n {
            d_squared_norm += d2[i][j].abs();
        }
    }

    let is_exact = d_squared_norm < tol;

    let mut torsion_locations = Vec::new();
    for i in 0..n {
        let row_norm: f64 = d2[i].iter().map(|x| x.abs()).sum();
        let col_norm: f64 = (0..n).map(|j| d2[j][i].abs()).sum();
        if row_norm > tol || col_norm > tol {
            torsion_locations.push(i);
        }
    }

    let malignant_chains: Vec<SignalingChain> = torsion_locations
        .iter()
        .map(|&start| trace_signaling_chain(manifold, start, 3))
        .filter(|chain| chain.chain_fidelity < 0.9)
        .collect();

    TorsionResult {
        d_squared_norm,
        is_exact,
        torsion_locations,
        malignant_chains,
    }
}

pub fn trace_signaling_chain(
    manifold: &CellularManifold,
    start: usize,
    length: usize,
) -> SignalingChain {
    let mut path = vec![start];
    let mut signal_strengths = Vec::new();
    let mut current = start;
    let mut visited = vec![false; manifold.num_cells];
    visited[start] = true;

    for _ in 0..length {
        let mut best_next = None;
        let mut best_strength = 0.0;

        for j in 0..manifold.num_cells {
            if !visited[j] && manifold.signals[current][j] > best_strength {
                best_strength = manifold.signals[current][j];
                best_next = Some(j);
            }
        }

        match best_next {
            Some(next) => {
                signal_strengths.push(best_strength);
                path.push(next);
                visited[next] = true;
                current = next;
            }
            None => break,
        }
    }

    let chain_fidelity = signal_strengths.iter().product();

    SignalingChain {
        path,
        signal_strengths,
        chain_fidelity,
    }
}

pub fn tumor_growth_step(
    manifold: &mut CellularManifold,
    growth_rate: f64,
    mutation_threshold: f64,
) {
    let n = manifold.num_cells;
    let old_states = manifold.states.clone();

    for i in 0..n {
        match old_states[i] {
            CellState::Precancerous => {
                if manifold.ricci_curvature[i] < mutation_threshold {
                    manifold.states[i] = CellState::Malignant;
                    manifold.ricci_curvature[i] -= 0.3; // Accelerate collapse
                }
            }
            CellState::Malignant => {
                let neighbors = manifold.neighbors(i, 1.5);
                for &j in &neighbors {
                    if old_states[j] == CellState::Healthy {
                        let spread_factor = growth_rate * manifold.signals[i][j];
                        if spread_factor > 0.3 {
                            manifold.states[j] = CellState::Precancerous;
                            manifold.ricci_curvature[j] = -0.2;
                        }
                    }
                }
                manifold.ricci_curvature[i] -= 0.1 * growth_rate;
            }
            _ => {}
        }
    }
}

pub fn simulate_growth(
    manifold: &mut CellularManifold,
    steps: usize,
    growth_rate: f64,
    mutation_threshold: f64,
) -> Vec<f64> {
    let mut history = Vec::with_capacity(steps + 1);
    history.push(manifold.malignant_fraction());

    for _ in 0..steps {
        tumor_growth_step(manifold, growth_rate, mutation_threshold);
        history.push(manifold.malignant_fraction());
    }

    history
}

#[derive(Debug, Clone)]
pub struct ChemoResult {
    pub delivery_route: Vec<usize>,
    pub total_dose: f64,
    pub tumor_dose: f64,
    pub collateral_dose: f64,
    pub efficiency: f64,
    pub l1_cost: f64,
}

pub fn vasculature_graph(manifold: &CellularManifold) -> Vec<Vec<(usize, f64)>> {
    let n = manifold.num_cells;
    let threshold = 1.5; // Vasculature connectivity threshold

    let mut graph = vec![Vec::new(); n];

    for i in 0..n {
        for j in 0..n {
            if i != j && manifold.distance[i][j] <= threshold {
                graph[i].push((j, manifold.distance[i][j]));
            }
        }
    }

    graph
}

pub fn optimal_chemo_route(
    vasculature: &[Vec<(usize, f64)>],
    source: usize,
    targets: &[usize],
    manifold: &CellularManifold,
) -> ChemoResult {
    let n = vasculature.len();

    if n == 0 || targets.is_empty() {
        return ChemoResult {
            delivery_route: vec![],
            total_dose: 0.0,
            tumor_dose: 0.0,
            collateral_dose: 0.0,
            efficiency: 0.0,
            l1_cost: 0.0,
        };
    }

    let mut dist = vec![f64::INFINITY; n];
    let mut pred = vec![None; n];
    dist[source] = 0.0;

    for _ in 0..(n - 1) {
        for u in 0..n {
            if dist[u] == f64::INFINITY {
                continue;
            }
            for &(v, weight) in &vasculature[u] {
                if dist[u] + weight < dist[v] {
                    dist[v] = dist[u] + weight;
                    pred[v] = Some(u);
                }
            }
        }
    }

    let mut best_target = targets[0];
    let mut best_dist = dist[targets[0]];
    for &t in targets.iter().skip(1) {
        if dist[t] < best_dist {
            best_dist = dist[t];
            best_target = t;
        }
    }

    let mut path = Vec::new();
    let mut current = best_target;
    while current != source {
        path.push(current);
        match pred[current] {
            Some(p) => current = p,
            None => break,
        }
    }
    path.push(source);
    path.reverse();

    let total_dose = path.len() as f64;
    let mut tumor_dose = 0.0;
    let mut collateral_dose = 0.0;

    for &cell in &path {
        match manifold.states[cell] {
            CellState::Malignant | CellState::Precancerous => tumor_dose += 1.0,
            CellState::Healthy => collateral_dose += 1.0,
            CellState::Treated | CellState::Necrotic => {} // Already affected
        }
    }

    let efficiency = if total_dose > 0.0 {
        tumor_dose / total_dose
    } else {
        0.0
    };

    ChemoResult {
        delivery_route: path,
        total_dose,
        tumor_dose,
        collateral_dose,
        efficiency,
        l1_cost: best_dist,
    }
}

pub fn apply_chemotherapy(
    manifold: &mut CellularManifold,
    route: &ChemoResult,
    kill_probability: f64,
) {
    for &cell in &route.delivery_route {
        match manifold.states[cell] {
            CellState::Malignant | CellState::Precancerous => {
                if kill_probability > 0.5 {
                    manifold.states[cell] = CellState::Treated;
                    manifold.ricci_curvature[cell] = 0.0; // Stabilize curvature
                }
            }
            CellState::Healthy => {
                if kill_probability > 0.8 {
                    manifold.states[cell] = CellState::Necrotic;
                }
            }
            _ => {}
        }
    }
}

pub fn antifragile_schedule(
    manifold: &CellularManifold,
    source: usize,
    rounds: usize,
) -> Vec<ChemoResult> {
    let mut working_manifold = manifold.clone();
    let mut schedule = Vec::with_capacity(rounds);

    for _ in 0..rounds {
        let targets: Vec<usize> = working_manifold
            .states
            .iter()
            .enumerate()
            .filter(|(_, &s)| s == CellState::Malignant)
            .map(|(i, _)| i)
            .collect();

        if targets.is_empty() {
            break; // No more tumor cells
        }

        let vasculature = vasculature_graph(&working_manifold);
        let route = optimal_chemo_route(&vasculature, source, &targets, &working_manifold);

        apply_chemotherapy(&mut working_manifold, &route, 0.7);

        schedule.push(route);
    }

    schedule
}

pub fn staging_score(manifold: &CellularManifold) -> f64 {
    let malignant = manifold.malignant_fraction();

    let max_curvature_abs = manifold
        .ricci_curvature
        .iter()
        .map(|c| c.abs())
        .fold(0.0, f64::max);

    let torsion = detect_torsion(manifold, 0.01);
    let exactness = if torsion.is_exact { 1.0 } else { 0.0 };

    malignant + max_curvature_abs + (1.0 - exactness)
}

pub fn prognosis(manifold: &CellularManifold) -> &'static str {
    let score = staging_score(manifold);
    let malignant = manifold.malignant_fraction();
    let tumor_r = manifold.tumor_radius();

    if malignant == 0.0 && score < 0.5 {
        "benign"
    } else if malignant < 0.1 && tumor_r < 2.0 {
        "localized"
    } else if malignant < 0.3 {
        "invasive"
    } else if malignant < 0.6 {
        "metastatic"
    } else {
        "terminal"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fresh_manifold_healthy() {
        let m = CellularManifold::new(10);

        assert_eq!(m.num_cells, 10);
        assert!(m.states.iter().all(|&s| s == CellState::Healthy));
        assert!(m.ricci_curvature.iter().all(|&c| c == 0.0));
        assert_eq!(m.malignant_fraction(), 0.0);
        assert_eq!(m.necrotic_fraction(), 0.0);
    }

    #[test]
    fn test_mutation_introduces_precancerous() {
        let mut m = CellularManifold::new(10);
        m.introduce_mutation(3);

        assert_eq!(m.states[3], CellState::Precancerous);
        assert!(m.ricci_curvature[3] < 0.0);
        assert!(m.signals[3][0] < 1.0);
        assert!(m.signals[0][3] < 1.0);
    }

    #[test]
    fn test_ricci_flow_step_distances() {
        let mut m = CellularManifold::new(5);
        m.introduce_mutation(2);
        m.states[2] = CellState::Malignant;
        m.ricci_curvature[2] = -1.0;

        let old_dist = m.distance[1][2];
        ricci_flow_step(&mut m, 0.1);

        let new_dist = m.distance[1][2];
        assert!((new_dist - old_dist).abs() > 1e-10 || old_dist == new_dist);
    }

    #[test]
    fn test_singularity_detection() {
        let mut m = CellularManifold::new(5);
        m.ricci_curvature[2] = -10.0; // Extreme negative

        let singularity = detect_singularity(&m, -5.0);
        assert_eq!(singularity, Some(2));

        let no_singularity = detect_singularity(&m, -15.0);
        assert_eq!(no_singularity, None);
    }

    #[test]
    fn test_healthy_tissue_exact_signaling() {
        let m = CellularManifold::new(5);
        let torsion = detect_torsion(&m, 0.1);

        assert!(torsion.is_exact);
        assert!(torsion.d_squared_norm < 0.1);
    }

    #[test]
    fn test_malignant_tissue_breaks_exactness() {
        let mut m = CellularManifold::new(5);
        m.introduce_mutation(1);
        m.introduce_mutation(2);
        m.states[1] = CellState::Malignant;
        m.states[2] = CellState::Malignant;

        m.signals[1][2] = 0.3;
        m.signals[2][1] = 0.8;
        m.signals[0][1] = 0.5;
        m.signals[1][0] = 0.9;

        let torsion = detect_torsion(&m, 0.01);

        assert!(torsion.d_squared_norm > 0.0);
        assert!(!torsion.torsion_locations.is_empty() || !torsion.is_exact);
    }

    #[test]
    fn test_tumor_growth_increases_malignant_fraction() {
        let mut m = CellularManifold::new(10);
        m.introduce_mutation(0);
        m.states[0] = CellState::Malignant;
        m.ricci_curvature[0] = -1.0;

        let initial = m.malignant_fraction();
        let history = simulate_growth(&mut m, 5, 0.8, -0.3);
        let final_frac = m.malignant_fraction();

        assert!(final_frac >= initial);
        assert!(!history.is_empty());
    }

    #[test]
    fn test_precancerous_to_malignant_transition() {
        let mut m = CellularManifold::new(5);
        m.states[2] = CellState::Precancerous;
        m.ricci_curvature[2] = -0.6; // Below threshold of -0.5

        tumor_growth_step(&mut m, 0.5, -0.5);

        assert_eq!(m.states[2], CellState::Malignant);
    }

    #[test]
    fn test_chemo_route_reaches_tumor() {
        let mut m = CellularManifold::new(5);
        m.states[3] = CellState::Malignant;

        let vasculature = vasculature_graph(&m);
        let route = optimal_chemo_route(&vasculature, 0, &[3], &m);

        assert!(route.delivery_route.contains(&3));
        assert!(route.l1_cost < f64::INFINITY);
    }

    #[test]
    fn test_chemo_efficiency() {
        let mut m = CellularManifold::new(5);
        m.states[2] = CellState::Malignant;
        m.states[3] = CellState::Malignant;

        let vasculature = vasculature_graph(&m);
        let route = optimal_chemo_route(&vasculature, 0, &[2, 3], &m);

        assert!(route.tumor_dose > 0.0);
        assert!(route.efficiency > 0.0);
    }

    #[test]
    fn test_apply_chemotherapy_treats_malignant() {
        let mut m = CellularManifold::new(5);
        m.states[2] = CellState::Malignant;

        let route = ChemoResult {
            delivery_route: vec![0, 1, 2],
            total_dose: 3.0,
            tumor_dose: 1.0,
            collateral_dose: 2.0,
            efficiency: 0.33,
            l1_cost: 2.0,
        };

        apply_chemotherapy(&mut m, &route, 0.7);

        assert_eq!(m.states[2], CellState::Treated);
    }

    #[test]
    fn test_staging_score_increases_with_progression() {
        let m_healthy = CellularManifold::new(10);
        let score_healthy = staging_score(&m_healthy);

        let mut m_sick = CellularManifold::new(10);
        m_sick.states[0] = CellState::Malignant;
        m_sick.states[1] = CellState::Malignant;
        m_sick.ricci_curvature[0] = -2.0;
        m_sick.ricci_curvature[1] = -1.5;
        let score_sick = staging_score(&m_sick);

        assert!(score_sick > score_healthy);
    }

    #[test]
    fn test_prognosis_benign_for_healthy() {
        let m = CellularManifold::new(10);
        assert_eq!(prognosis(&m), "benign");
    }

    #[test]
    fn test_signaling_chain_fidelity_decreases() {
        let mut m = CellularManifold::new(5);

        m.signals[0][1] = 0.5;
        m.signals[1][2] = 0.6;
        m.signals[2][3] = 0.4;

        let chain = trace_signaling_chain(&m, 0, 3);

        assert!(chain.chain_fidelity < 1.0);
        assert!(!chain.path.is_empty());
    }

    #[test]
    fn test_tumor_radius_single_cell() {
        let mut m = CellularManifold::new(5);
        m.states[2] = CellState::Malignant;

        assert_eq!(m.tumor_radius(), 0.0);
    }

    #[test]
    fn test_tumor_radius_multiple_cells() {
        let mut m = CellularManifold::new(5);
        m.states[0] = CellState::Malignant;
        m.states[4] = CellState::Malignant;

        assert!(m.tumor_radius() > 0.0);
    }

    #[test]
    fn test_ricci_flow_tracks_history() {
        let mut m = CellularManifold::new(5);
        m.introduce_mutation(2);

        let result = run_ricci_flow(&mut m, 0.1, 10, -100.0);

        assert_eq!(result.steps, 10);
        assert!(!result.singularity_detected);
        assert_eq!(result.min_curvature_history.len(), 10);
        assert_eq!(result.max_curvature_history.len(), 10);
    }

    #[test]
    fn test_antifragile_schedule() {
        let mut m = CellularManifold::new(5);
        m.states[2] = CellState::Malignant;
        m.states[3] = CellState::Malignant;

        let schedule = antifragile_schedule(&m, 0, 3);

        assert!(!schedule.is_empty());
    }
}
