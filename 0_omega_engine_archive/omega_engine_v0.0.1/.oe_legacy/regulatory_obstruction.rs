
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use super::coboundary::{betti_number, coboundary_matrix, Simplex};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SupplyComplex {
    pub vertices: Vec<String>,
    pub edges: Vec<(usize, usize)>,
    pub triangles: Vec<(usize, usize, usize)>,
    pub edge_labels: Vec<String>,
}

impl SupplyComplex {
    pub fn n_vertices(&self) -> usize {
        self.vertices.len()
    }

    pub fn n_edges(&self) -> usize {
        self.edges.len()
    }

    pub fn betti_1(&self) -> usize {
        let s0: Vec<Simplex> = (0..self.n_vertices()).map(|i| vec![i]).collect();
        let s1: Vec<Simplex> = self.edges.iter().map(|&(a, b)| vec![a, b]).collect();
        let s2: Vec<Simplex> = self
            .triangles
            .iter()
            .map(|&(a, b, c)| vec![a, b, c])
            .collect();

        let d0 = coboundary_matrix(&s0, &s1);
        let d1 = if s2.is_empty() {
            DMatrix::<f64>::zeros(0, s1.len())
        } else {
            coboundary_matrix(&s1, &s2)
        };

        betti_number(&d1, Some(&d0))
    }

    pub fn incidence_matrix(&self) -> DMatrix<f64> {
        let s0: Vec<Simplex> = (0..self.n_vertices()).map(|i| vec![i]).collect();
        let s1: Vec<Simplex> = self.edges.iter().map(|&(a, b)| vec![a, b]).collect();
        coboundary_matrix(&s0, &s1)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegulatoryCapacity {
    pub values: Vec<f64>,
}

impl RegulatoryCapacity {
    pub fn new(values: Vec<f64>) -> Self {
        Self { values }
    }

    pub fn l1_norm(&self) -> f64 {
        self.values.iter().map(|v| v.abs()).sum()
    }

    pub fn circulation(&self, cycle: &[(usize, f64)]) -> f64 {
        cycle
            .iter()
            .map(|&(edge_idx, sign)| sign * self.values.get(edge_idx).copied().unwrap_or(0.0))
            .sum()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObstructionResult {
    pub betti_1: usize,
    pub has_obstruction: bool,
    pub cycle_circulations: Vec<f64>,
    pub phi: f64,
    pub optimal_representative: Vec<f64>,
    pub optimal_gauge: Vec<f64>,
}

pub fn detect_obstruction(
    complex: &SupplyComplex,
    capacity: &RegulatoryCapacity,
) -> ObstructionResult {
    assert_eq!(
        capacity.values.len(),
        complex.n_edges(),
        "capacity cochain dimension must match edge count"
    );

    let beta_1 = complex.betti_1();

    if beta_1 == 0 {
        let (optimal_f, residual) = find_optimal_gauge(complex, capacity);
        return ObstructionResult {
            betti_1: 0,
            has_obstruction: false,
            cycle_circulations: vec![],
            phi: residual,
            optimal_representative: apply_gauge(complex, capacity, &optimal_f),
            optimal_gauge: optimal_f,
        };
    }

    let cycles = find_cycle_basis(complex);
    let circulations: Vec<f64> = cycles
        .iter()
        .map(|cycle| capacity.circulation(cycle))
        .collect();

    let has_obstruction = circulations.iter().any(|&c| c.abs() > 1e-10);

    let (optimal_f, phi) = find_optimal_gauge(complex, capacity);
    let optimal_rep = apply_gauge(complex, capacity, &optimal_f);

    ObstructionResult {
        betti_1: beta_1,
        has_obstruction,
        cycle_circulations: circulations,
        phi,
        optimal_representative: optimal_rep,
        optimal_gauge: optimal_f,
    }
}

fn find_optimal_gauge(complex: &SupplyComplex, capacity: &RegulatoryCapacity) -> (Vec<f64>, f64) {
    let n_v = complex.n_vertices();
    let n_e = complex.n_edges();

    if n_v == 0 || n_e == 0 {
        return (vec![0.0; n_v], capacity.l1_norm());
    }

    let b = complex.incidence_matrix(); // n_e × n_v

    let omega: Vec<f64> = capacity.values.clone();
    let mut f = vec![0.0; n_v];
    let epsilon = 1e-6;
    let max_iter = 50;

    for _ in 0..max_iter {
        let f_vec = nalgebra::DVector::from_column_slice(&f);
        let bf = &b * &f_vec;
        let residual: Vec<f64> = (0..n_e).map(|i| omega[i] - bf[i]).collect();

        let weights: Vec<f64> = residual
            .iter()
            .map(|&r| 1.0 / (r.abs() + epsilon))
            .collect();

        let w_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_column_slice(&weights));
        let btw = b.transpose() * &w_diag;
        let btwb = &btw * &b;
        let btw_omega = &btw * nalgebra::DVector::from_column_slice(&omega);

        let reg = DMatrix::identity(n_v, n_v) * 1e-10;
        let lhs = btwb + reg;

        if let Some(chol) = nalgebra::Cholesky::new(lhs) {
            let f_new = chol.solve(&btw_omega);
            let offset = f_new[0];
            for i in 0..n_v {
                f[i] = f_new[i] - offset;
            }
        } else {
            break;
        }
    }

    let f_vec = nalgebra::DVector::from_column_slice(&f);
    let bf = &b * &f_vec;
    let phi: f64 = (0..n_e).map(|i| (omega[i] - bf[i]).abs()).sum();

    (f, phi)
}

fn apply_gauge(
    complex: &SupplyComplex,
    capacity: &RegulatoryCapacity,
    gauge_f: &[f64],
) -> Vec<f64> {
    complex
        .edges
        .iter()
        .enumerate()
        .map(|(i, &(src, tgt))| {
            let df_e =
                gauge_f.get(tgt).copied().unwrap_or(0.0) - gauge_f.get(src).copied().unwrap_or(0.0);
            capacity.values[i] - df_e
        })
        .collect()
}

fn find_cycle_basis(complex: &SupplyComplex) -> Vec<Vec<(usize, f64)>> {
    let n_v = complex.n_vertices();
    if n_v == 0 {
        return vec![];
    }

    let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n_v]; // adj[v] = [(neighbor, edge_idx)]
    for (ei, &(src, tgt)) in complex.edges.iter().enumerate() {
        adj[src].push((tgt, ei));
        adj[tgt].push((src, ei));
    }

    let mut parent: Vec<Option<(usize, usize)>> = vec![None; n_v]; // (parent_vertex, edge_idx)
    let mut visited = vec![false; n_v];
    let mut tree_edges = vec![false; complex.n_edges()];
    let mut queue = std::collections::VecDeque::new();

    visited[0] = true;
    queue.push_back(0);

    while let Some(u) = queue.pop_front() {
        for &(v, ei) in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                parent[v] = Some((u, ei));
                tree_edges[ei] = true;
                queue.push_back(v);
            }
        }
    }

    let mut cycles = Vec::new();
    for (ei, &(src, tgt)) in complex.edges.iter().enumerate() {
        if tree_edges[ei] {
            continue;
        }

        let path_src = tree_path_to_root(&parent, src);
        let path_tgt = tree_path_to_root(&parent, tgt);

        let src_set: HashMap<usize, usize> =
            path_src.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        let mut lca = 0;
        let mut lca_tgt_pos = 0;
        for (j, &v) in path_tgt.iter().enumerate() {
            if src_set.contains_key(&v) {
                lca = v;
                lca_tgt_pos = j;
                break;
            }
        }
        let lca_src_pos = src_set[&lca];

        let mut cycle = Vec::new();

        for i in 0..lca_src_pos {
            let v = path_src[i];
            let (_, edge_idx) = parent[v].unwrap();
            let (e_src, _e_tgt) = complex.edges[edge_idx];
            let sign = if e_src == v { -1.0 } else { 1.0 };
            cycle.push((edge_idx, sign));
        }

        for j in (0..lca_tgt_pos).rev() {
            let v = path_tgt[j];
            let (_, edge_idx) = parent[v].unwrap();
            let (e_src, _e_tgt) = complex.edges[edge_idx];
            let sign = if e_src == v { 1.0 } else { -1.0 };
            cycle.push((edge_idx, sign));
        }

        cycle.push((ei, 1.0));

        cycles.push(cycle);
    }

    cycles
}

fn tree_path_to_root(parent: &[Option<(usize, usize)>], start: usize) -> Vec<usize> {
    let mut path = vec![start];
    let mut current = start;
    while let Some((p, _)) = parent[current] {
        path.push(p);
        current = p;
    }
    path
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ResolutionProposal {
    pub triangle: (usize, usize, usize),
    pub description: String,
    pub target_cycle_index: usize,
    pub residual_betti_1: usize,
}

pub fn propose_resolutions(
    complex: &SupplyComplex,
    result: &ObstructionResult,
) -> Vec<ResolutionProposal> {
    if !result.has_obstruction {
        return vec![];
    }

    let cycles = find_cycle_basis(complex);
    let mut proposals = Vec::new();

    for (ci, cycle) in cycles.iter().enumerate() {
        if ci >= result.cycle_circulations.len() {
            break;
        }
        if result.cycle_circulations[ci].abs() < 1e-10 {
            continue;
        }

        let mut cycle_vertices: Vec<usize> = Vec::new();
        for &(edge_idx, _) in cycle {
            let (src, tgt) = complex.edges[edge_idx];
            if !cycle_vertices.contains(&src) {
                cycle_vertices.push(src);
            }
            if !cycle_vertices.contains(&tgt) {
                cycle_vertices.push(tgt);
            }
        }

        if cycle_vertices.len() >= 3 {
            let tri = (cycle_vertices[0], cycle_vertices[1], cycle_vertices[2]);

            let mut augmented = complex.clone();
            augmented.triangles.push(tri);
            let residual = augmented.betti_1();

            let v_names: Vec<&str> = cycle_vertices
                .iter()
                .filter_map(|&vi| complex.vertices.get(vi).map(|s| s.as_str()))
                .collect();

            proposals.push(ResolutionProposal {
                triangle: tri,
                description: format!("Trilateral coordination between {}", v_names.join(", ")),
                target_cycle_index: ci,
                residual_betti_1: residual,
            });
        }
    }

    proposals
}

pub fn pharmaceutical_complex() -> (SupplyComplex, RegulatoryCapacity) {
    let vertices = vec![
        "Manufacturer".into(), // 0
        "Distributor".into(),  // 1
        "Pharmacy".into(),     // 2
        "DEA".into(),          // 3
        "Patient".into(),      // 4
    ];

    let edges = vec![
        (0, 1), // e0: Mfr → Dist (production quota)
        (1, 2), // e1: Dist → Pharm (distribution allocation)
        (2, 4), // e2: Pharm → Patient (dispensing limit)
        (3, 0), // e3: DEA → Mfr (manufacturing quota)
        (3, 1), // e4: DEA → Dist (distribution quota)
        (3, 2), // e5: DEA → Pharm (dispensing ceiling)
    ];

    let edge_labels = vec![
        "production_quota".into(),
        "distribution_allocation".into(),
        "dispensing_limit".into(),
        "dea_manufacturing_quota".into(),
        "dea_distribution_quota".into(),
        "dea_dispensing_ceiling".into(),
    ];

    let complex = SupplyComplex {
        vertices,
        edges,
        triangles: vec![], // No trilateral coordination yet
        edge_labels,
    };

    let capacity = RegulatoryCapacity::new(vec![
        100.0, // e0: Mfr→Dist production quota
        85.0,  // e1: Dist→Pharm allocation
        60.0,  // e2: Pharm→Patient dispensing
        80.0,  // e3: DEA→Mfr manufacturing quota
        90.0,  // e4: DEA→Dist distribution quota
        70.0,  // e5: DEA→Pharm dispensing ceiling
    ]);

    (complex, capacity)
}

pub fn semiconductor_complex() -> (SupplyComplex, RegulatoryCapacity) {
    let vertices = vec![
        "Foundry".into(),     // 0 (e.g., TSMC)
        "Assembler".into(),   // 1 (e.g., ASE)
        "Distributor".into(), // 2 (e.g., Arrow)
        "BIS".into(),         // 3 (Bureau of Industry and Security)
        "EndUser".into(),     // 4
    ];

    let edges = vec![
        (0, 1), // e0: Foundry → Assembler (wafer allocation)
        (1, 2), // e1: Assembler → Distributor (chip supply)
        (2, 4), // e2: Distributor → EndUser (delivery)
        (3, 0), // e3: BIS → Foundry (export license ceiling)
        (3, 1), // e4: BIS → Assembler (technology transfer limit)
        (3, 2), // e5: BIS → Distributor (end-use verification)
    ];

    let edge_labels = vec![
        "wafer_allocation".into(),
        "chip_supply".into(),
        "delivery_capacity".into(),
        "bis_export_license".into(),
        "bis_tech_transfer_limit".into(),
        "bis_end_use_verification".into(),
    ];

    let complex = SupplyComplex {
        vertices,
        edges,
        triangles: vec![],
        edge_labels,
    };

    let capacity = RegulatoryCapacity::new(vec![
        1000.0, // e0: wafer allocation (units)
        900.0,  // e1: chip supply
        800.0,  // e2: delivery
        700.0,  // e3: BIS export license ceiling
        850.0,  // e4: BIS tech transfer limit
        600.0,  // e5: BIS end-use verification cap
    ]);

    (complex, capacity)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_chain_no_obstruction() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2)],
            triangles: vec![],
            edge_labels: vec!["e0".into(), "e1".into()],
        };
        let capacity = RegulatoryCapacity::new(vec![10.0, 5.0]);

        let result = detect_obstruction(&complex, &capacity);
        assert_eq!(result.betti_1, 0);
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_triangle_with_obstruction() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![],
            edge_labels: vec!["e0".into(), "e1".into(), "e2".into()],
        };
        let capacity = RegulatoryCapacity::new(vec![3.0, 4.0, 5.0]);

        let result = detect_obstruction(&complex, &capacity);
        assert_eq!(result.betti_1, 1);
        assert!(result.has_obstruction);
        assert!(result.phi > 0.0, "Φ must be positive for non-trivial [ω]");
    }

    #[test]
    fn test_triangle_resolved_by_2_simplex() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![(0, 1, 2)],
            edge_labels: vec!["e0".into(), "e1".into(), "e2".into()],
        };
        let capacity = RegulatoryCapacity::new(vec![3.0, 4.0, 5.0]);

        let result = detect_obstruction(&complex, &capacity);
        assert_eq!(result.betti_1, 0, "adding 2-simplex should kill β₁");
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_pharmaceutical_obstruction() {
        let (complex, capacity) = pharmaceutical_complex();

        assert_eq!(complex.n_vertices(), 5);
        assert_eq!(complex.n_edges(), 6);

        let result = detect_obstruction(&complex, &capacity);

        assert_eq!(result.betti_1, 2, "pharma complex should have β₁ = 2");
        assert!(
            result.has_obstruction,
            "DEA multi-point regulation creates obstruction"
        );
        assert!(
            result.phi > 0.0,
            "gauge-invariant obstruction must be positive"
        );

        assert!(
            result.cycle_circulations.iter().any(|&c| c.abs() > 1e-10),
            "at least one cycle must have non-zero circulation"
        );
    }

    #[test]
    fn test_pharmaceutical_resolution() {
        let (complex, capacity) = pharmaceutical_complex();
        let result = detect_obstruction(&complex, &capacity);
        let proposals = propose_resolutions(&complex, &result);

        assert!(
            !proposals.is_empty(),
            "should propose at least one resolution"
        );

        let mut resolved = complex.clone();
        for p in &proposals {
            resolved.triangles.push(p.triangle);
        }
        assert!(
            resolved.betti_1() < result.betti_1,
            "resolutions should reduce β₁"
        );
    }

    #[test]
    fn test_semiconductor_obstruction() {
        let (complex, capacity) = semiconductor_complex();

        assert_eq!(complex.n_vertices(), 5);
        assert_eq!(complex.n_edges(), 6);

        let result = detect_obstruction(&complex, &capacity);

        assert_eq!(result.betti_1, 2, "semi complex should have β₁ = 2");
        assert!(
            result.has_obstruction,
            "BIS multi-point regulation creates obstruction"
        );
        assert!(result.phi > 0.0);
    }

    #[test]
    fn test_semiconductor_resolution() {
        let (complex, capacity) = semiconductor_complex();
        let result = detect_obstruction(&complex, &capacity);
        let proposals = propose_resolutions(&complex, &result);

        assert!(!proposals.is_empty());

        let mut resolved = complex.clone();
        for p in &proposals {
            resolved.triangles.push(p.triangle);
        }
        assert!(
            resolved.betti_1() < result.betti_1,
            "resolutions should reduce β₁"
        );
    }

    #[test]
    fn test_gauge_invariance() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![],
            edge_labels: vec!["e0".into(), "e1".into(), "e2".into()],
        };

        let omega1 = RegulatoryCapacity::new(vec![3.0, 4.0, 5.0]);

        let omega2 = RegulatoryCapacity::new(vec![2.0, 5.0, 5.0]);

        let r1 = detect_obstruction(&complex, &omega1);
        let r2 = detect_obstruction(&complex, &omega2);

        assert!(
            (r1.phi - r2.phi).abs() < 1.0,
            "gauge-equivalent cochains should have similar Φ (got {} vs {})",
            r1.phi,
            r2.phi
        );
    }

    #[test]
    fn test_phi_positive_definite() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![],
            edge_labels: vec!["e0".into(), "e1".into(), "e2".into()],
        };

        let exact = RegulatoryCapacity::new(vec![1.0, 2.0, 3.0]);
        let result = detect_obstruction(&complex, &exact);
        assert!(
            result.phi < 1e-4,
            "exact cochain should have Φ ≈ 0 (got {})",
            result.phi
        );
    }

    #[test]
    fn test_phi_absolute_homogeneity() {
        let complex = SupplyComplex {
            vertices: vec!["A".into(), "B".into(), "C".into()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![],
            edge_labels: vec!["e0".into(), "e1".into(), "e2".into()],
        };

        let omega = RegulatoryCapacity::new(vec![3.0, 4.0, 5.0]);
        let omega_scaled = RegulatoryCapacity::new(vec![6.0, 8.0, 10.0]); // 2 * ω

        let r1 = detect_obstruction(&complex, &omega);
        let r2 = detect_obstruction(&complex, &omega_scaled);

        assert!(
            (r2.phi - 2.0 * r1.phi).abs() < 1.0,
            "Φ(2ω) should ≈ 2·Φ(ω) (got {} vs {})",
            r2.phi,
            2.0 * r1.phi
        );
    }

    #[test]
    fn test_single_vertex() {
        let complex = SupplyComplex {
            vertices: vec!["A".into()],
            edges: vec![],
            triangles: vec![],
            edge_labels: vec![],
        };
        let capacity = RegulatoryCapacity::new(vec![]);
        let result = detect_obstruction(&complex, &capacity);
        assert_eq!(result.betti_1, 0);
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_l1_norm() {
        let cap = RegulatoryCapacity::new(vec![3.0, -4.0, 5.0]);
        assert!((cap.l1_norm() - 12.0).abs() < 1e-10);
    }
}
