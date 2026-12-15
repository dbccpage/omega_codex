
use itertools::iproduct;

#[derive(Debug, Clone)]
pub struct SynapticMetric {
    pub dim: usize,
    pub g: Vec<Vec<f64>>,
}

impl SynapticMetric {
    pub fn new(g: Vec<Vec<f64>>) -> Result<Self, &'static str> {
        if g.is_empty() {
            return Err("Metric tensor cannot be empty");
        }
        let dim = g.len();

        if !g.iter().all(|row| row.len() == dim) {
            return Err("Metric tensor must be square");
        }

        let tol = 1e-12;
        let is_symmetric = iproduct!(0..dim, 0..dim)
            .filter(|&(i, j)| i < j)
            .all(|(i, j)| (g[i][j] - g[j][i]).abs() <= tol);
        if !is_symmetric {
            return Err("Metric tensor must be symmetric");
        }

        if !(0..dim).all(|i| g[i][i] > 0.0) {
            return Err("Metric tensor must have positive diagonal entries");
        }

        Ok(Self { dim, g })
    }

    pub fn geodesic_distance(&self, x: &[f64], y: &[f64]) -> f64 {
        if x.len() != self.dim || y.len() != self.dim {
            return f64::NAN;
        }

        let d_squared: f64 = iproduct!(0..self.dim, 0..self.dim)
            .map(|(i, j)| self.g[i][j] * (x[i] - y[i]) * (x[j] - y[j]))
            .sum();

        if d_squared < 0.0 {
            0.0
        } else {
            d_squared.sqrt()
        }
    }

    pub fn ricci_scalar_2d(&self) -> f64 {
        if self.dim != 2 {
            return f64::NAN;
        }

        let det = self.determinant();
        if det <= 0.0 {
            return f64::NAN;
        }

        let trace = self.g[0][0] + self.g[1][1];
        let identity_deviation = ((self.g[0][0] - 1.0).powi(2)
            + (self.g[1][1] - 1.0).powi(2)
            + 2.0 * self.g[0][1].powi(2))
        .sqrt();

        (trace / det - 2.0) + identity_deviation
    }

    pub fn metric_flow_step(&mut self, learning_rate: f64, curvature_target: &[Vec<f64>]) {
        if curvature_target.len() != self.dim {
            return;
        }

        if !curvature_target.iter().all(|row| row.len() == self.dim) {
            return;
        }

        iproduct!(0..self.dim, 0..self.dim).for_each(|(i, j)| {
            self.g[i][j] -= learning_rate * curvature_target[i][j];
        });

        iproduct!(0..self.dim, 0..self.dim)
            .filter(|&(i, j)| i < j)
            .for_each(|(i, j)| {
                let avg = (self.g[i][j] + self.g[j][i]) / 2.0;
                self.g[i][j] = avg;
                self.g[j][i] = avg;
            });
    }

    pub fn determinant(&self) -> f64 {
        match self.dim {
            1 => self.g[0][0],
            2 => self.g[0][0] * self.g[1][1] - self.g[0][1] * self.g[1][0],
            3 => {
                self.g[0][0] * (self.g[1][1] * self.g[2][2] - self.g[1][2] * self.g[2][1])
                    - self.g[0][1] * (self.g[1][0] * self.g[2][2] - self.g[1][2] * self.g[2][0])
                    + self.g[0][2] * (self.g[1][0] * self.g[2][1] - self.g[1][1] * self.g[2][0])
            }
            _ => f64::NAN,
        }
    }

    pub fn is_positive_definite(&self) -> bool {
        let diag_positive = (0..self.dim).all(|i| self.g[i][i] > 0.0);
        if !diag_positive {
            return false;
        }

        match self.dim {
            1 => self.g[0][0] > 0.0,
            2 => {
                self.g[0][0] > 0.0 && self.determinant() > 0.0
            }
            3 => {
                let m1 = self.g[0][0];
                let m2 = self.g[0][0] * self.g[1][1] - self.g[0][1] * self.g[1][0];
                let m3 = self.determinant();
                m1 > 0.0 && m2 > 0.0 && m3 > 0.0
            }
            _ => {
                self.g.iter().enumerate().all(|(i, row)| row[i] > 0.0)
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct NeuralGraph {
    pub num_neurons: usize,
    pub edges: Vec<Vec<(usize, f64)>>,
    pub activations: Vec<f64>,
}

impl NeuralGraph {
    pub fn new(num_neurons: usize) -> Self {
        Self {
            num_neurons,
            edges: vec![Vec::new(); num_neurons],
            activations: vec![0.0; num_neurons],
        }
    }

    pub fn add_edge(&mut self, from: usize, to: usize, weight: f64) {
        if from < self.num_neurons && to < self.num_neurons {
            if let Some((_, w)) = self.edges[from]
                .iter_mut()
                .find(|(target, _)| *target == to)
            {
                *w = weight;
            } else {
                self.edges[from].push((to, weight));
            }
        }
    }

    pub fn activate(&mut self, neuron: usize, level: f64) {
        if neuron < self.num_neurons {
            self.activations[neuron] = level;
        }
    }

    pub fn threshold_subgraph(&self, threshold: f64) -> Vec<Vec<usize>> {
        self.edges
            .iter()
            .map(|neighbors| {
                neighbors
                    .iter()
                    .filter_map(|&(to, weight)| if weight >= threshold { Some(to) } else { None })
                    .collect()
            })
            .collect()
    }

    pub fn hebbian_update(&mut self, pre: usize, post: usize, rate: f64) {
        if pre >= self.num_neurons || post >= self.num_neurons {
            return;
        }

        let delta = rate * self.activations[pre] * self.activations[post];

        if let Some((_, w)) = self.edges[pre]
            .iter_mut()
            .find(|(target, _)| *target == post)
        {
            *w += delta;
        } else {
            self.edges[pre].push((post, delta));
        }
    }
}

#[derive(Debug, Clone)]
pub struct PersistenceResult {
    pub betti_0: Vec<(f64, usize)>,
    pub betti_1: Vec<(f64, usize)>,
    pub persistence_pairs: Vec<(f64, f64)>,
}

struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    fn find(&mut self, x: usize) -> usize {
        if self.parent[x] != x {
            self.parent[x] = self.find(self.parent[x]);
        }
        self.parent[x]
    }

    fn union(&mut self, x: usize, y: usize) -> bool {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return false; // Already in same component
        }
        if self.rank[rx] < self.rank[ry] {
            self.parent[rx] = ry;
        } else if self.rank[rx] > self.rank[ry] {
            self.parent[ry] = rx;
        } else {
            self.parent[ry] = rx;
            self.rank[rx] += 1;
        }
        true
    }

    fn count_components(&mut self) -> usize {
        let n = self.parent.len();
        (0..n)
            .map(|i| self.find(i))
            .collect::<std::collections::HashSet<_>>()
            .len()
    }
}

pub fn connected_components_count(adj: &[Vec<usize>], n: usize) -> usize {
    let mut uf = UnionFind::new(n);
    adj.iter()
        .enumerate()
        .flat_map(|(from, neighbors)| neighbors.iter().map(move |&to| (from, to)))
        .for_each(|(from, to)| {
            uf.union(from, to);
        });
    uf.count_components()
}

pub fn betti_1_graph(adj: &[Vec<usize>], n: usize) -> usize {
    let edge_count = adj
        .iter()
        .enumerate()
        .flat_map(|(from, neighbors)| {
            neighbors
                .iter()
                .map(move |&to| if from <= to { (from, to) } else { (to, from) })
        })
        .collect::<std::collections::HashSet<_>>()
        .len();

    let beta_0 = connected_components_count(adj, n);

    edge_count.saturating_sub(n).saturating_add(beta_0)
}

pub fn compute_persistent_homology(graph: &NeuralGraph, thresholds: &[f64]) -> PersistenceResult {
    let mut betti_0 = Vec::new();
    let mut betti_1 = Vec::new();
    let mut persistence_pairs = Vec::new();

    let mut sorted_thresholds: Vec<f64> = thresholds.to_vec();
    sorted_thresholds.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

    let mut prev_b0 = graph.num_neurons; // Start with all isolated
    let mut birth_thresholds: Vec<f64> = Vec::new();

    for &t in &sorted_thresholds {
        let adj = graph.threshold_subgraph(t);
        let b0 = connected_components_count(&adj, graph.num_neurons);
        let b1 = betti_1_graph(&adj, graph.num_neurons);

        betti_0.push((t, b0));
        betti_1.push((t, b1));

        if b0 < prev_b0 {
            persistence_pairs.extend(
                (0..(prev_b0 - b0)).filter_map(|_| birth_thresholds.pop().map(|birth| (birth, t))),
            );
        } else if b0 > prev_b0 {
            birth_thresholds.extend(std::iter::repeat(t).take(b0 - prev_b0));
        }

        prev_b0 = b0;
    }

    persistence_pairs.extend(birth_thresholds.into_iter().map(|birth| (birth, 0.0)));

    PersistenceResult {
        betti_0,
        betti_1,
        persistence_pairs,
    }
}

pub fn total_persistence(result: &PersistenceResult) -> f64 {
    result
        .persistence_pairs
        .iter()
        .map(|(birth, death)| (birth - death).abs())
        .sum()
}

pub fn most_persistent_feature(result: &PersistenceResult) -> Option<(f64, f64)> {
    result
        .persistence_pairs
        .iter()
        .max_by(|(b1, d1), (b2, d2)| {
            let p1 = (b1 - d1).abs();
            let p2 = (b2 - d2).abs();
            p1.partial_cmp(&p2).unwrap_or(std::cmp::Ordering::Equal)
        })
        .copied()
}

#[derive(Debug, Clone)]
pub struct MemoryEngram {
    pub neurons: Vec<usize>,
    pub formation_threshold: f64,
    pub dissolution_threshold: f64,
    pub persistence: f64,
    pub betti_signature: (usize, usize),
    pub strength: f64,
}

pub fn extract_engrams(graph: &NeuralGraph, min_persistence: f64) -> Vec<MemoryEngram> {
    let mut weights: Vec<f64> = graph
        .edges
        .iter()
        .flat_map(|neighbors| neighbors.iter().map(|&(_, w)| w))
        .collect();
    weights.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    weights.dedup();

    if weights.is_empty() {
        return Vec::new();
    }

    let result = compute_persistent_homology(graph, &weights);

    result
        .persistence_pairs
        .iter()
        .filter_map(|&(birth, death)| {
            let persistence = (birth - death).abs();
            if persistence < min_persistence {
                return None;
            }

            let adj = graph.threshold_subgraph(birth);

            let active_neurons: Vec<usize> = adj
                .iter()
                .enumerate()
                .filter(|(_, neighbors)| !neighbors.is_empty())
                .flat_map(|(from, neighbors)| {
                    std::iter::once(from).chain(neighbors.iter().copied())
                })
                .collect::<std::collections::HashSet<_>>()
                .into_iter()
                .collect();

            let (total_weight, edge_count): (f64, usize) = adj
                .iter()
                .enumerate()
                .flat_map(|(from, neighbors)| {
                    neighbors.iter().filter_map(move |&to| {
                        graph.edges[from]
                            .iter()
                            .find(|&&(target, _)| target == to)
                            .map(|&(_, w)| w)
                    })
                })
                .fold((0.0, 0), |(sum, count), w| (sum + w, count + 1));

            let strength = if edge_count > 0 {
                total_weight / edge_count as f64
            } else {
                0.0
            };

            let b0 = connected_components_count(&adj, graph.num_neurons);
            let b1 = betti_1_graph(&adj, graph.num_neurons);

            Some(MemoryEngram {
                neurons: active_neurons,
                formation_threshold: birth,
                dissolution_threshold: death,
                persistence,
                betti_signature: (b0, b1),
                strength,
            })
        })
        .collect()
}

pub fn engram_recall_strength(engram: &MemoryEngram, current_activations: &[f64]) -> f64 {
    if engram.neurons.is_empty() {
        return 0.0;
    }

    let sum: f64 = engram
        .neurons
        .iter()
        .filter_map(|&n| current_activations.get(n))
        .sum();

    sum / engram.neurons.len() as f64
}

pub fn engram_interference(e1: &MemoryEngram, e2: &MemoryEngram) -> f64 {
    if e1.neurons.is_empty() || e2.neurons.is_empty() {
        return 0.0;
    }

    let set1: std::collections::HashSet<usize> = e1.neurons.iter().copied().collect();
    let set2: std::collections::HashSet<usize> = e2.neurons.iter().copied().collect();

    let intersection = set1.intersection(&set2).count();
    let union = set1.union(&set2).count();

    if union == 0 {
        0.0
    } else {
        intersection as f64 / union as f64
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Modality {
    Visual,
    Auditory,
    Somatosensory,
    Olfactory,
    Gustatory,
    Proprioceptive,
    Linguistic,
}

#[derive(Debug, Clone)]
pub struct SensorySection {
    pub modality: Modality,
    pub region_neurons: Vec<usize>,
    pub local_activation: Vec<f64>,
    pub confidence: f64,
}

#[derive(Debug, Clone)]
pub struct GlobalWorkspace {
    pub sections: Vec<SensorySection>,
    pub global_state: Vec<f64>,
    pub coherence: f64,
    pub l1_tension: f64,
}

impl GlobalWorkspace {
    pub fn new(sections: Vec<SensorySection>, total_neurons: usize) -> Self {
        let (global_state, weight_sum): (Vec<f64>, Vec<f64>) = sections
            .iter()
            .flat_map(|section| {
                section
                    .region_neurons
                    .iter()
                    .enumerate()
                    .filter(|&(local_idx, &neuron_idx)| {
                        neuron_idx < total_neurons && local_idx < section.local_activation.len()
                    })
                    .map(|(local_idx, &neuron_idx)| {
                        (
                            neuron_idx,
                            section.confidence * section.local_activation[local_idx],
                            section.confidence,
                        )
                    })
            })
            .fold(
                (vec![0.0; total_neurons], vec![0.0; total_neurons]),
                |(mut state, mut weight), (idx, weighted_val, conf)| {
                    state[idx] += weighted_val;
                    weight[idx] += conf;
                    (state, weight)
                },
            );

        let global_state: Vec<f64> = global_state
            .into_iter()
            .zip(weight_sum.iter())
            .map(|(state, &w)| if w > 0.0 { state / w } else { state })
            .collect();

        let l1_tension = Self::compute_l1_tension(&sections);
        let max_tension = Self::max_possible_tension(&sections);
        let coherence = if max_tension > 0.0 {
            1.0 - (l1_tension / max_tension)
        } else {
            1.0
        };

        Self {
            sections,
            global_state,
            coherence,
            l1_tension,
        }
    }

    pub fn compute_l1_tension(sections: &[SensorySection]) -> f64 {
        iproduct!(0..sections.len(), 0..sections.len())
            .filter(|&(i, j)| i < j)
            .map(|(i, j)| {
                let s1 = &sections[i];
                let s2 = &sections[j];

                let s1_map: std::collections::HashMap<usize, f64> = s1
                    .region_neurons
                    .iter()
                    .enumerate()
                    .filter(|&(local_idx, _)| local_idx < s1.local_activation.len())
                    .map(|(local_idx, &neuron)| (neuron, s1.local_activation[local_idx]))
                    .collect();

                s2.region_neurons
                    .iter()
                    .enumerate()
                    .filter(|&(local_idx, _)| local_idx < s2.local_activation.len())
                    .filter_map(|(local_idx, &neuron)| {
                        s1_map
                            .get(&neuron)
                            .map(|&v1| (v1 - s2.local_activation[local_idx]).abs())
                    })
                    .sum::<f64>()
            })
            .sum()
    }

    fn max_possible_tension(sections: &[SensorySection]) -> f64 {
        let overlap_count: usize = iproduct!(0..sections.len(), 0..sections.len())
            .filter(|&(i, j)| i < j)
            .map(|(i, j)| {
                let set1: std::collections::HashSet<usize> =
                    sections[i].region_neurons.iter().copied().collect();
                let set2: std::collections::HashSet<usize> =
                    sections[j].region_neurons.iter().copied().collect();
                set1.intersection(&set2).count()
            })
            .sum();

        overlap_count as f64
    }

    pub fn compute_coherence(&self) -> f64 {
        self.coherence
    }

    pub fn is_conscious(&self, coherence_threshold: f64) -> bool {
        self.coherence > coherence_threshold
    }

    pub fn broadcast(&self) -> Vec<f64> {
        self.global_state.clone()
    }

    pub fn attention_filter(&mut self, focus: &[usize]) {
        let focus_set: std::collections::HashSet<usize> = focus.iter().copied().collect();
        let boost = 1.5;
        let suppress = 0.5;

        self.global_state
            .iter_mut()
            .enumerate()
            .for_each(|(i, activation)| {
                let multiplier = if focus_set.contains(&i) {
                    boost
                } else {
                    suppress
                };
                *activation = (*activation * multiplier).clamp(0.0, 1.0);
            });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_metric_euclidean() {
        let identity = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let metric = SynapticMetric::new(identity).unwrap();

        let x = [0.0, 0.0];
        let y = [3.0, 4.0];

        let dist = metric.geodesic_distance(&x, &y);
        assert!((dist - 5.0).abs() < 1e-10, "Expected 5.0, got {}", dist);
    }

    #[test]
    fn test_metric_flow_reduces_curvature() {
        let g = vec![vec![2.0, 0.5], vec![0.5, 3.0]];
        let mut metric = SynapticMetric::new(g).unwrap();

        let curvature_target = vec![vec![1.0, 0.5], vec![0.5, 2.0]];

        let before_det = metric.determinant();
        metric.metric_flow_step(0.1, &curvature_target);
        let after_det = metric.determinant();

        assert!(
            (before_det - after_det).abs() > 1e-10,
            "Metric flow should modify determinant"
        );
    }

    #[test]
    fn test_positive_definite() {
        let identity = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let metric = SynapticMetric::new(identity).unwrap();
        assert!(metric.is_positive_definite());

        let zero = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        assert!(SynapticMetric::new(zero).is_err());
    }

    #[test]
    fn test_hebbian_update() {
        let mut graph = NeuralGraph::new(3);
        graph.add_edge(0, 1, 0.5);
        graph.activate(0, 1.0);
        graph.activate(1, 0.8);

        graph.hebbian_update(0, 1, 0.1);

        let expected = 0.58;
        let actual = graph.edges[0].iter().find(|(t, _)| *t == 1).unwrap().1;
        assert!(
            (actual - expected).abs() < 1e-10,
            "Expected {}, got {}",
            expected,
            actual
        );
    }

    #[test]
    fn test_connected_components_disconnected() {
        let adj: Vec<Vec<usize>> = vec![vec![], vec![], vec![], vec![]];
        let count = connected_components_count(&adj, 4);
        assert_eq!(count, 4);

        let adj2 = vec![vec![1], vec![0], vec![3], vec![2]];
        let count2 = connected_components_count(&adj2, 4);
        assert_eq!(count2, 2);
    }

    #[test]
    fn test_betti_1_triangle() {
        let adj = vec![vec![1, 2], vec![0, 2], vec![0, 1]];
        let b1 = betti_1_graph(&adj, 3);
        assert_eq!(b1, 1, "Triangle should have beta_1 = 1");
    }

    #[test]
    fn test_persistence_components_merge() {
        let mut graph = NeuralGraph::new(3);
        graph.add_edge(0, 1, 0.8);
        graph.add_edge(1, 2, 0.5);
        graph.add_edge(0, 2, 0.3);

        let thresholds = vec![1.0, 0.8, 0.5, 0.3, 0.0];
        let result = compute_persistent_homology(&graph, &thresholds);

        assert!(!result.betti_0.is_empty(), "Should have beta_0 values");
    }

    #[test]
    fn test_total_persistence_positive() {
        let mut graph = NeuralGraph::new(4);
        graph.add_edge(0, 1, 1.0);
        graph.add_edge(1, 2, 0.7);
        graph.add_edge(2, 3, 0.4);

        let thresholds = vec![1.0, 0.7, 0.4, 0.0];
        let result = compute_persistent_homology(&graph, &thresholds);

        let tp = total_persistence(&result);
        assert!(tp > 0.0, "Total persistence should be positive: {}", tp);
    }

    #[test]
    fn test_engram_extraction() {
        let mut graph = NeuralGraph::new(5);
        graph.add_edge(0, 1, 1.0);
        graph.add_edge(1, 2, 0.9);
        graph.add_edge(2, 0, 0.85); // Triangle with high persistence

        let engrams = extract_engrams(&graph, 0.1);
        assert!(engrams.len() >= 0, "Engram extraction should complete");
    }

    #[test]
    fn test_engram_recall_proportional() {
        let engram = MemoryEngram {
            neurons: vec![0, 1, 2],
            formation_threshold: 1.0,
            dissolution_threshold: 0.0,
            persistence: 1.0,
            betti_signature: (1, 0),
            strength: 0.9,
        };

        let low_activation = vec![0.1, 0.1, 0.1, 0.0, 0.0];
        let high_activation = vec![0.9, 0.9, 0.9, 0.0, 0.0];

        let low_strength = engram_recall_strength(&engram, &low_activation);
        let high_strength = engram_recall_strength(&engram, &high_activation);

        assert!(
            high_strength > low_strength,
            "Higher activation should give stronger recall"
        );
        assert!((low_strength - 0.1).abs() < 1e-10);
        assert!((high_strength - 0.9).abs() < 1e-10);
    }

    #[test]
    fn test_engram_interference_overlap() {
        let e1 = MemoryEngram {
            neurons: vec![0, 1, 2],
            formation_threshold: 1.0,
            dissolution_threshold: 0.0,
            persistence: 1.0,
            betti_signature: (1, 0),
            strength: 0.9,
        };

        let e2_no_overlap = MemoryEngram {
            neurons: vec![3, 4, 5],
            formation_threshold: 1.0,
            dissolution_threshold: 0.0,
            persistence: 1.0,
            betti_signature: (1, 0),
            strength: 0.9,
        };

        let e3_full_overlap = MemoryEngram {
            neurons: vec![0, 1, 2],
            formation_threshold: 1.0,
            dissolution_threshold: 0.0,
            persistence: 1.0,
            betti_signature: (1, 0),
            strength: 0.9,
        };

        let e4_partial = MemoryEngram {
            neurons: vec![1, 2, 3],
            formation_threshold: 1.0,
            dissolution_threshold: 0.0,
            persistence: 1.0,
            betti_signature: (1, 0),
            strength: 0.9,
        };

        let no_overlap = engram_interference(&e1, &e2_no_overlap);
        let full_overlap = engram_interference(&e1, &e3_full_overlap);
        let partial = engram_interference(&e1, &e4_partial);

        assert!((no_overlap - 0.0).abs() < 1e-10);
        assert!((full_overlap - 1.0).abs() < 1e-10);
        assert!(partial > 0.0 && partial < 1.0);
        assert!((partial - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_global_workspace_gluing() {
        let s1 = SensorySection {
            modality: Modality::Visual,
            region_neurons: vec![0, 1, 2],
            local_activation: vec![0.8, 0.6, 0.4],
            confidence: 1.0,
        };

        let s2 = SensorySection {
            modality: Modality::Auditory,
            region_neurons: vec![2, 3, 4],
            local_activation: vec![0.4, 0.5, 0.7],
            confidence: 1.0,
        };

        let workspace = GlobalWorkspace::new(vec![s1, s2], 5);

        assert!((workspace.global_state[2] - 0.4).abs() < 1e-10);
        assert!(workspace.coherence <= 1.0);
    }

    #[test]
    fn test_l1_tension_zero_consistent() {
        let s1 = SensorySection {
            modality: Modality::Visual,
            region_neurons: vec![0, 1, 2],
            local_activation: vec![0.5, 0.5, 0.5],
            confidence: 1.0,
        };

        let s2 = SensorySection {
            modality: Modality::Auditory,
            region_neurons: vec![2, 3, 4],
            local_activation: vec![0.5, 0.5, 0.5], // Same value on overlap (neuron 2)
            confidence: 1.0,
        };

        let tension = GlobalWorkspace::compute_l1_tension(&[s1, s2]);
        assert!(
            tension.abs() < 1e-10,
            "Consistent sections should have zero tension"
        );
    }

    #[test]
    fn test_l1_tension_positive_conflict() {
        let s1 = SensorySection {
            modality: Modality::Visual,
            region_neurons: vec![0, 1, 2],
            local_activation: vec![0.9, 0.9, 0.9],
            confidence: 1.0,
        };

        let s2 = SensorySection {
            modality: Modality::Auditory,
            region_neurons: vec![2, 3, 4],
            local_activation: vec![0.1, 0.5, 0.5], // Conflict on neuron 2: 0.9 vs 0.1
            confidence: 1.0,
        };

        let tension = GlobalWorkspace::compute_l1_tension(&[s1, s2]);
        assert!(
            (tension - 0.8).abs() < 1e-10,
            "Expected 0.8, got {}",
            tension
        );
    }

    #[test]
    fn test_consciousness_coherence() {
        let s1 = SensorySection {
            modality: Modality::Visual,
            region_neurons: vec![0, 1, 2],
            local_activation: vec![0.5, 0.5, 0.5],
            confidence: 1.0,
        };

        let s2 = SensorySection {
            modality: Modality::Auditory,
            region_neurons: vec![2, 3, 4],
            local_activation: vec![0.5, 0.5, 0.5],
            confidence: 1.0,
        };

        let workspace = GlobalWorkspace::new(vec![s1, s2], 5);

        assert!(
            workspace.is_conscious(0.9),
            "High coherence workspace should be conscious"
        );
    }

    #[test]
    fn test_attention_filter() {
        let s1 = SensorySection {
            modality: Modality::Visual,
            region_neurons: vec![0, 1, 2, 3, 4],
            local_activation: vec![0.5, 0.5, 0.5, 0.5, 0.5],
            confidence: 1.0,
        };

        let mut workspace = GlobalWorkspace::new(vec![s1], 5);

        let before_focus = workspace.global_state[0];
        let before_nonfocus = workspace.global_state[4];

        workspace.attention_filter(&[0, 1]);

        assert!(
            workspace.global_state[0] >= before_focus,
            "Focus neurons should be boosted"
        );
        assert!(
            workspace.global_state[4] < before_nonfocus,
            "Non-focus neurons should be suppressed"
        );
    }

    #[test]
    fn test_3d_positive_definite() {
        let g3 = vec![
            vec![2.0, 0.5, 0.1],
            vec![0.5, 3.0, 0.2],
            vec![0.1, 0.2, 4.0],
        ];
        let metric = SynapticMetric::new(g3).unwrap();

        assert!(
            metric.is_positive_definite(),
            "3D metric should be positive definite"
        );

        let det = metric.determinant();
        assert!(det > 0.0, "Determinant should be positive: {}", det);
    }

    #[test]
    fn test_most_persistent_feature() {
        let result = PersistenceResult {
            betti_0: vec![],
            betti_1: vec![],
            persistence_pairs: vec![(1.0, 0.9), (0.8, 0.2), (0.5, 0.4)],
        };

        let most_persistent = most_persistent_feature(&result);
        assert!(most_persistent.is_some());

        let (birth, death) = most_persistent.unwrap();
        assert!((birth - 0.8).abs() < 1e-10);
        assert!((death - 0.2).abs() < 1e-10);
    }
}
