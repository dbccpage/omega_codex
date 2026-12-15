use std::collections::HashMap;
#[derive(Debug, Clone)]
pub struct RepairMorphism {
    pub source: String,
    pub target: String,
    pub cost_reduction: f64,
}

#[derive(Debug, Clone)]
pub struct IterationResult {
    pub repair: Option<RepairMorphism>,
    pub norm_before: f64,
    pub norm_after: f64,
    pub terminated: bool,
    pub termination_reason: Option<String>,
}

#[derive(Debug, Clone)]
pub struct DescentTrace {
    pub iterations: Vec<IterationResult>,
    pub total_edges_added: usize,
    pub final_norm: f64,
    pub converged: bool,
}

pub struct AutopoeticIterator {
    pub edges: Vec<(String, String)>,
    pub vertices: Vec<String>,
    pub section: HashMap<String, f64>,
    pub max_iterations: usize,
    pub tolerance: f64,
}

impl AutopoeticIterator {
    pub fn new(
        vertices: Vec<String>,
        edges: Vec<(String, String)>,
        section: HashMap<String, f64>,
        max_iterations: usize,
    ) -> Self {
        Self {
            edges,
            vertices,
            section,
            max_iterations,
            tolerance: 1e-12,
        }
    }

    pub fn compute_l1_norm(&self) -> f64 {
        self.edges
            .iter()
            .map(|(a, b)| {
                let sa = self.section.get(a).unwrap_or(&0.0);
                let sb = self.section.get(b).unwrap_or(&0.0);
                (sb - sa).abs()
            })
            .sum()
    }

    pub fn detect_leading_defect(&self) -> Option<(String, String, f64)> {
        self.edges
            .iter()
            .map(|(a, b)| {
                let sa = self.section.get(a).unwrap_or(&0.0);
                let sb = self.section.get(b).unwrap_or(&0.0);
                (a.clone(), b.clone(), (sb - sa).abs())
            })
            .max_by(|x, y| x.2.partial_cmp(&y.2).unwrap_or(std::cmp::Ordering::Equal))
    }

    pub fn find_optimal_repair(&self) -> Option<RepairMorphism> {
        let n = self.vertices.len();
        if n < 2 {
            return None;
        }

        let mut capacities = nalgebra::DMatrix::<f64>::zeros(n, n);
        for &(ref u, ref v) in &self.edges {
            if let (Some(ui), Some(vi)) = (
                self.vertices.iter().position(|x| x == u),
                self.vertices.iter().position(|x| x == v),
            ) {
                let su = self.section.get(u).unwrap_or(&0.0);
                let sv = self.section.get(v).unwrap_or(&0.0);
                capacities[(ui, vi)] = (sv - su).abs() + 1.0; // Stabilized ℓ¹ capacity
                capacities[(vi, ui)] = capacities[(ui, vi)]; // Undirected boundary
            }
        }

        let mut argmax = (0, 1);
        let mut max_diff = 0.0;
        for i in 0..n {
            for j in (i + 1)..n {
                let si = self.section.get(&self.vertices[i]).unwrap_or(&0.0);
                let sj = self.section.get(&self.vertices[j]).unwrap_or(&0.0);
                let diff = (si - sj).abs();
                if diff > max_diff {
                    max_diff = diff;
                    argmax = (i, j);
                }
            }
        }
        let (source, sink) = argmax;
        if max_diff == 0.0 {
            return None; // Globally trivial, no gradient to repair
        }

        let s_partition = Self::push_relabel_min_cut(&capacities, source, sink, n);

        let mut best: Option<RepairMorphism> = None;
        let mut min_cut_bridge_cost = f64::MAX;

        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let a = &self.vertices[i];
                let b = &self.vertices[j];

                if s_partition.contains(&i) && !s_partition.contains(&j) {
                    if self
                        .edges
                        .iter()
                        .any(|(s, t)| (s == a && t == b) || (s == b && t == a))
                    {
                        continue;
                    }

                    let sa = self.section.get(a).unwrap_or(&0.0);
                    let sb = self.section.get(b).unwrap_or(&0.0);
                    let bridge_cost = (sa - sb).abs();

                    if bridge_cost < min_cut_bridge_cost {
                        min_cut_bridge_cost = bridge_cost;
                        let pseudo_reduction = max_diff - bridge_cost;
                        best = Some(RepairMorphism {
                            source: a.clone(),
                            target: b.clone(),
                            cost_reduction: pseudo_reduction,
                        });
                    }
                }
            }
        }

        best
    }

    fn push_relabel_min_cut(
        capacities: &nalgebra::DMatrix<f64>,
        source: usize,
        sink: usize,
        n: usize,
    ) -> Vec<usize> {
        let mut flow = nalgebra::DMatrix::<f64>::zeros(n, n);
        let mut height = vec![0; n];
        let mut excess = vec![0.0; n];

        height[source] = n;
        for i in 0..n {
            if capacities[(source, i)] > 0.0 {
                let cap = capacities[(source, i)];
                flow[(source, i)] = cap;
                flow[(i, source)] = -cap;
                excess[i] = cap;
                excess[source] -= cap;
            }
        }

        loop {
            let mut active = None;
            for i in 0..n {
                if i != source && i != sink && excess[i] > 1e-9 {
                    active = Some(i);
                    break;
                }
            }

            let Some(u) = active else { break };

            let mut pushed = false;
            let mut min_height = n * 2;
            for v in 0..n {
                let residual = capacities[(u, v)] - flow[(u, v)];
                if residual > 1e-9 {
                    if height[u] == height[v] + 1 {
                        let send = excess[u].min(residual);
                        flow[(u, v)] += send;
                        flow[(v, u)] -= send;
                        excess[u] -= send;
                        excess[v] += send;
                        pushed = true;
                        if excess[u] < 1e-9 {
                            break;
                        }
                    } else {
                        min_height = min_height.min(height[v]);
                    }
                }
            }

            if !pushed {
                height[u] = min_height + 1;
            }
        }

        let mut s_part = Vec::new();
        let mut visited = vec![false; n];
        let mut q = std::collections::VecDeque::new();
        q.push_back(source);
        visited[source] = true;

        while let Some(u) = q.pop_front() {
            s_part.push(u);
            for v in 0..n {
                if !visited[v] && capacities[(u, v)] - flow[(u, v)] > 1e-9 {
                    visited[v] = true;
                    q.push_back(v);
                }
            }
        }

        s_part
    }

    pub fn augment(&mut self, repair: &RepairMorphism) {
        self.edges
            .push((repair.source.clone(), repair.target.clone()));
    }

    pub fn run(&mut self) -> DescentTrace {
        let mut iterations = Vec::new();
        let mut total_edges_added = 0;

        for _step in 0..self.max_iterations {
            let norm_before = self.compute_l1_norm();

            if norm_before < self.tolerance {
                iterations.push(IterationResult {
                    repair: None,
                    norm_before,
                    norm_after: norm_before,
                    terminated: true,
                    termination_reason: Some(
                        "Coboundary norm ≈ 0: all obstructions resolved".into(),
                    ),
                });
                return DescentTrace {
                    iterations,
                    total_edges_added,
                    final_norm: norm_before,
                    converged: true,
                };
            }

            let repair = self.find_optimal_repair();

            match repair {
                Some(r) => {
                    self.augment(&r);
                    total_edges_added += 1;
                    let norm_after = self.compute_l1_norm();

                    iterations.push(IterationResult {
                        repair: Some(r),
                        norm_before,
                        norm_after,
                        terminated: false,
                        termination_reason: None,
                    });
                }
                None => {
                    iterations.push(IterationResult {
                        repair: None,
                        norm_before,
                        norm_after: norm_before,
                        terminated: true,
                        termination_reason: Some(
                            "No repair morphism available (poset fully connected)".into(),
                        ),
                    });
                    return DescentTrace {
                        iterations,
                        total_edges_added,
                        final_norm: norm_before,
                        converged: norm_before < self.tolerance,
                    };
                }
            }
        }

        let final_norm = self.compute_l1_norm();
        iterations.push(IterationResult {
            repair: None,
            norm_before: final_norm,
            norm_after: final_norm,
            terminated: true,
            termination_reason: Some(format!("Max iterations ({}) reached", self.max_iterations)),
        });

        DescentTrace {
            iterations,
            total_edges_added,
            final_norm,
            converged: final_norm < self.tolerance,
        }
    }
}

impl std::fmt::Display for DescentTrace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "=== Wasserstein Descent Trace ===")?;
        writeln!(f, "Iterations: {}", self.iterations.len())?;
        writeln!(f, "Edges added: {}", self.total_edges_added)?;
        writeln!(f, "Final ℓ¹ norm: {:.6}", self.final_norm)?;
        writeln!(
            f,
            "Converged: {}",
            if self.converged { "YES" } else { "NO" }
        )?;
        for (i, iter) in self.iterations.iter().enumerate() {
            if let Some(ref r) = iter.repair {
                writeln!(
                    f,
                    "  Step {}: {} → {} (norm {:.4} → {:.4})",
                    i, r.source, r.target, iter.norm_before, iter.norm_after
                )?;
            } else if iter.terminated {
                writeln!(
                    f,
                    "  Step {}: HALT — {}",
                    i,
                    iter.termination_reason.as_deref().unwrap_or("unknown")
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diamond_poset() -> (Vec<String>, Vec<(String, String)>, HashMap<String, f64>) {
        let vertices = vec!["a".into(), "b".into(), "c".into(), "d".into()];
        let edges = vec![
            ("a".into(), "b".into()),
            ("a".into(), "c".into()),
            ("b".into(), "d".into()),
            ("c".into(), "d".into()),
        ];
        let mut section = HashMap::new();
        section.insert("a".into(), 0.0);
        section.insert("b".into(), 0.0);
        section.insert("c".into(), 0.0);
        section.insert("d".into(), 1.0);
        (vertices, edges, section)
    }

    #[test]
    fn test_l1_norm_diamond() {
        let (vertices, edges, section) = diamond_poset();
        let iter = AutopoeticIterator::new(vertices, edges, section, 100);
        let norm = iter.compute_l1_norm();
        assert!((norm - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_detect_leading_defect() {
        let (vertices, edges, section) = diamond_poset();
        let iter = AutopoeticIterator::new(vertices, edges, section, 100);
        let defect = iter.detect_leading_defect();
        assert!(defect.is_some());
        let (_, _, magnitude) = defect.unwrap();
        assert!((magnitude - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_trivial_section_zero_norm() {
        let vertices = vec!["a".into(), "b".into(), "c".into()];
        let edges = vec![("a".into(), "b".into()), ("b".into(), "c".into())];
        let mut section = HashMap::new();
        section.insert("a".into(), 1.0);
        section.insert("b".into(), 1.0);
        section.insert("c".into(), 1.0);

        let mut iter = AutopoeticIterator::new(vertices, edges, section, 100);
        let trace = iter.run();
        assert!(trace.converged);
        assert!(trace.final_norm < 1e-10);
    }

    #[test]
    fn test_complexity_ratchet() {
        let (vertices, edges, section) = diamond_poset();
        let initial_edge_count = edges.len();
        let mut iter = AutopoeticIterator::new(vertices, edges, section, 5);
        let trace = iter.run();

        assert!(iter.edges.len() >= initial_edge_count);
        assert_eq!(
            iter.edges.len(),
            initial_edge_count + trace.total_edges_added
        );
    }

    #[test]
    fn test_monotone_complexity_growth() {
        let (vertices, edges, section) = diamond_poset();
        let mut iter = AutopoeticIterator::new(vertices, edges, section, 10);
        let trace = iter.run();

        for window in trace.iterations.windows(2) {
            if !window[0].terminated {
                assert!(
                    window[1].norm_before >= window[0].norm_before - 1e-10,
                    "Complexity should be monotonically non-decreasing"
                );
            }
        }
    }
}
