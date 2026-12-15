

#[derive(Debug, Clone)]
pub struct MolecularShape {
    pub name: String,
    pub epitope: Vec<f64>,
}

impl MolecularShape {
    pub fn from_seed(name: &str, dim: usize, seed: u64) -> Self {
        let mut vec = Vec::with_capacity(dim);
        let mut state = seed;
        for _ in 0..dim {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bit = (state >> 33) & 1;
            vec.push(if bit == 0 { -1.0 } else { 1.0 });
        }
        Self {
            name: name.to_string(),
            epitope: vec,
        }
    }

    pub fn binding_affinity(&self, other: &MolecularShape) -> f64 {
        let dot: f64 = self
            .epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| a * b)
            .sum();
        let norm_a: f64 = self.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = other.epitope.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm_a < 1e-15 || norm_b < 1e-15 {
            return 0.0;
        }
        dot / (norm_a * norm_b)
    }

    pub fn l1_distance(&self, other: &MolecularShape) -> f64 {
        self.epitope
            .iter()
            .zip(other.epitope.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

#[derive(Debug, Clone)]
pub struct BindingResult {
    pub antigen: String,
    pub antibody: String,
    pub affinity: f64,
    pub binds: bool,
}

pub fn test_binding(
    antigen: &MolecularShape,
    antibody: &MolecularShape,
    threshold: f64,
) -> BindingResult {
    let affinity = antigen.binding_affinity(antibody);
    BindingResult {
        antigen: antigen.name.clone(),
        antibody: antibody.name.clone(),
        affinity,
        binds: affinity >= threshold,
    }
}

pub fn best_match(antigen: &MolecularShape, repertoire: &[MolecularShape]) -> Option<(usize, f64)> {
    if repertoire.is_empty() {
        return None;
    }
    let mut best_idx = 0;
    let mut best_affinity = f64::NEG_INFINITY;
    for (i, ab) in repertoire.iter().enumerate() {
        let aff = antigen.binding_affinity(ab);
        if aff > best_affinity {
            best_affinity = aff;
            best_idx = i;
        }
    }
    Some((best_idx, best_affinity))
}

#[derive(Debug, Clone)]
pub struct CytokineGraph {
    pub n: usize,
    pub weights: Vec<Vec<f64>>,
    pub concentrations: Vec<f64>,
}

impl CytokineGraph {
    pub fn new(n: usize) -> Self {
        Self {
            n,
            weights: vec![vec![0.0; n]; n],
            concentrations: vec![1.0; n],
        }
    }

    pub fn set_interaction(&mut self, src: usize, dst: usize, weight: f64) {
        if src < self.n && dst < self.n {
            self.weights[dst][src] = weight;
        }
    }

    pub fn step(&mut self) {
        let mut next = vec![0.0_f64; self.n];
        for i in 0..self.n {
            let mut influence = 0.0_f64;
            for j in 0..self.n {
                influence += self.weights[i][j] * self.concentrations[j];
            }
            next[i] = (self.concentrations[i] + influence).max(0.0);
        }
        self.concentrations = next;
    }

    pub fn run(&mut self, steps: usize) -> Vec<Vec<f64>> {
        let mut trajectory = Vec::with_capacity(steps + 1);
        trajectory.push(self.concentrations.clone());
        for _ in 0..steps {
            self.step();
            trajectory.push(self.concentrations.clone());
        }
        trajectory
    }
}

#[derive(Debug, Clone)]
pub struct CytokineStormResult {
    pub max_lyapunov_exponent: f64,
    pub is_storm: bool,
    pub final_load: f64,
    pub l1_growth_rate: f64,
}

pub fn detect_cytokine_storm(trajectory: &[Vec<f64>]) -> CytokineStormResult {
    if trajectory.len() < 2 {
        return CytokineStormResult {
            max_lyapunov_exponent: 0.0,
            is_storm: false,
            final_load: 0.0,
            l1_growth_rate: 0.0,
        };
    }

    let l1_norm = |v: &[f64]| -> f64 { v.iter().map(|x| x.abs()).sum() };

    let initial_norm = l1_norm(&trajectory[0]).max(1e-15);
    let final_norm = l1_norm(trajectory.last().unwrap()).max(1e-15);
    let t = (trajectory.len() - 1) as f64;

    let l1_growth_rate = (final_norm / initial_norm).ln() / t;

    let mut log_growths = Vec::with_capacity(trajectory.len() - 1);
    for i in 1..trajectory.len() {
        let prev = l1_norm(&trajectory[i - 1]).max(1e-15);
        let curr = l1_norm(&trajectory[i]).max(1e-15);
        log_growths.push((curr / prev).ln());
    }
    let max_lyapunov = if log_growths.is_empty() {
        0.0
    } else {
        log_growths.iter().copied().sum::<f64>() / log_growths.len() as f64
    };

    CytokineStormResult {
        max_lyapunov_exponent: max_lyapunov,
        is_storm: max_lyapunov > 0.0,
        final_load: final_norm,
        l1_growth_rate,
    }
}

#[derive(Debug, Clone)]
pub struct TCell {
    pub id: usize,
    pub receptor: MolecularShape,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SelectionOutcome {
    Mature,
    NegativelySelected,
    PositivelySelected,
}

#[derive(Debug, Clone)]
pub struct ThymicSelectionResult {
    pub outcomes: Vec<(usize, SelectionOutcome)>,
    pub survival_rate: f64,
    pub negative_selection_count: usize,
    pub positive_selection_count: usize,
}

pub fn thymic_selection(
    t_cells: &[TCell],
    mhc: &MolecularShape,
    self_antigens: &[MolecularShape],
    mhc_threshold: f64,
    self_threshold: f64,
) -> ThymicSelectionResult {
    let mut outcomes = Vec::with_capacity(t_cells.len());
    let mut neg_count = 0_usize;
    let mut pos_count = 0_usize;

    for tc in t_cells {
        let mhc_affinity = tc.receptor.binding_affinity(mhc);
        if mhc_affinity < mhc_threshold {
            pos_count += 1;
            outcomes.push((tc.id, SelectionOutcome::PositivelySelected));
            continue;
        }

        let mut auto_reactive = false;
        for self_ag in self_antigens {
            if tc.receptor.binding_affinity(self_ag) >= self_threshold {
                auto_reactive = true;
                break;
            }
        }

        if auto_reactive {
            neg_count += 1;
            outcomes.push((tc.id, SelectionOutcome::NegativelySelected));
        } else {
            outcomes.push((tc.id, SelectionOutcome::Mature));
        }
    }

    let total = t_cells.len() as f64;
    let mature = outcomes
        .iter()
        .filter(|(_, o)| *o == SelectionOutcome::Mature)
        .count() as f64;

    ThymicSelectionResult {
        outcomes,
        survival_rate: if total > 0.0 { mature / total } else { 0.0 },
        negative_selection_count: neg_count,
        positive_selection_count: pos_count,
    }
}

pub fn repertoire_diversity(repertoire: &[MolecularShape], antigens: &[MolecularShape]) -> f64 {
    if repertoire.is_empty() || antigens.is_empty() {
        return 0.0;
    }

    let mut binding_scores: Vec<f64> = Vec::with_capacity(antigens.len());
    for ag in antigens {
        let max_aff = repertoire
            .iter()
            .map(|ab| ag.binding_affinity(ab))
            .fold(f64::NEG_INFINITY, f64::max);
        binding_scores.push(max_aff.max(0.0));
    }

    let total: f64 = binding_scores.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    let probs: Vec<f64> = binding_scores.iter().map(|s| s / total).collect();

    probs
        .iter()
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.ln())
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_binding_affinity_self() {
        let mol = MolecularShape::from_seed("antigen_A", 500, 42);
        let aff = mol.binding_affinity(&mol);
        assert!((aff - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_binding_quasi_orthogonality() {
        let a = MolecularShape::from_seed("antigen_A", 1000, 1);
        let b = MolecularShape::from_seed("antibody_B", 1000, 2);
        let sim = a.binding_affinity(&b);
        assert!(sim.abs() < 0.15, "Expected quasi-orthogonality, got {sim}");
    }

    #[test]
    fn test_binding_result() {
        let ag = MolecularShape::from_seed("pathogen", 500, 10);
        let ab = MolecularShape::from_seed("antibody", 500, 10);
        let result = test_binding(&ag, &ab, 0.9);
        assert!(result.binds);
        assert!(result.affinity > 0.99);
    }

    #[test]
    fn test_cytokine_storm_stable() {
        let mut graph = CytokineGraph::new(3);
        graph.set_interaction(0, 1, -0.01);
        graph.set_interaction(1, 2, -0.01);
        graph.set_interaction(2, 0, -0.01);
        let trajectory = graph.run(50);
        let result = detect_cytokine_storm(&trajectory);
        assert!(!result.is_storm, "Stable system should not be a storm");
    }

    #[test]
    fn test_cytokine_storm_divergent() {
        let mut graph = CytokineGraph::new(3);
        graph.set_interaction(0, 1, 0.5);
        graph.set_interaction(1, 2, 0.5);
        graph.set_interaction(2, 0, 0.5);
        let trajectory = graph.run(20);
        let result = detect_cytokine_storm(&trajectory);
        assert!(result.is_storm, "Positive feedback should cause storm");
        assert!(result.max_lyapunov_exponent > 0.0);
    }

    #[test]
    fn test_thymic_selection() {
        let dim = 500;
        let mhc = MolecularShape::from_seed("MHC", dim, 100);
        let self_ag = MolecularShape::from_seed("self_protein", dim, 200);

        let t_cells: Vec<TCell> = (0..10)
            .map(|i| TCell {
                id: i,
                receptor: MolecularShape::from_seed(&format!("tcr_{i}"), dim, (i as u64 + 1) * 777),
            })
            .collect();

        let result = thymic_selection(&t_cells, &mhc, &[self_ag], 0.9, 0.9);
        assert!(result.positive_selection_count > 0);
    }

    #[test]
    fn test_repertoire_diversity() {
        let dim = 200;
        let repertoire: Vec<MolecularShape> = (0..5)
            .map(|i| MolecularShape::from_seed(&format!("ab_{i}"), dim, (i + 1) * 111))
            .collect();
        let antigens: Vec<MolecularShape> = (0..3)
            .map(|i| MolecularShape::from_seed(&format!("ag_{i}"), dim, (i + 1) * 222))
            .collect();

        let entropy = repertoire_diversity(&repertoire, &antigens);
        assert!(entropy >= 0.0, "Entropy should be non-negative");
    }
}
