//! --- yaml
//! title: toc_engine
//! file_name: toc_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/toc_engine.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Topological Obstruction Compiler (TOC)
//! substrate: Rust
//! lambda: L029
//! tower_address: ascent/lambdas/l029/toc_engine.rs
//! content_hash: 948c6fcad26d1de0b138bc386cd080a0608b5b5e2b43ae6277d75e3148596d0f
//! version: 2
//! ---
//! # Topological Obstruction Compiler - Full Rust Port
//!
//! Replaces ALL of `toc/`:
//! - `types.py`      -> types (Poset, SimplicialComplex, Presheaf, etc.)
//! - `nerve.py`      -> nerve construction from poset
//! - `cohomology.py` -> H^n computation, Betti numbers, obstruction classification
//! - `stable_norm.py`-> IRLS stable norm LP solver
//! - `diagnostics.py`-> verdict rendering
//! - `pipeline.py`   -> compile_atp orchestrator
//!
//! `coboundary.py` was already ported in `omega_engine_coboundary.rs`.
//! `parser.py` is the .atp parser - ported here as `parse_atp()`.

use nalgebra::DMatrix;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::time::Instant;

use crate::omega_engine::omega_engine_coboundary::{
    coboundary_density, coboundary_matrix, compute_rank, verify_d_squared_zero,
};

// ============================================================================
// SECTION 1: Types (replaces toc/types.py)
// ============================================================================

/// Verdict: Diamond (no holes) or Coal (obstructions found).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(eq)]
pub enum Verdict {
    Diamond,
    Coal,
}

#[pymethods]
impl Verdict {
    fn __repr__(&self) -> String {
        match self {
            Verdict::Diamond => "Diamond".into(),
            Verdict::Coal => "Coal".into(),
        }
    }
}

/// Declaration kind in .atp source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DeclKind {
    Manifold,
    Morphism,
    Section,
    Sheaf,
    Proof,
    Adjunction,
    Tensor,
    Orbit,
    GeometryValidation,
}

/// A single declaration at a scope node.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Declaration {
    pub name: String,
    pub kind: DeclKind,
    pub target: Option<String>,
    pub source: Option<String>,
    pub body: String,
}

/// Finite partially ordered set with separate edge lists.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[pyclass]
pub struct Poset {
    #[pyo3(get)]
    pub objects: Vec<String>,
    #[pyo3(get)]
    pub scope_edges: Vec<(String, String)>,
    #[pyo3(get)]
    pub morphism_edges: Vec<(String, String)>,
}

#[pymethods]
impl Poset {
    #[new]
    fn py_new() -> Self {
        Self::default()
    }

    fn __repr__(&self) -> String {
        format!(
            "Poset(objects={}, scope_edges={}, morphism_edges={})",
            self.objects.len(),
            self.scope_edges.len(),
            self.morphism_edges.len()
        )
    }
}

impl Poset {
    pub fn add_object(&mut self, name: &str) {
        if !self.objects.contains(&name.to_string()) {
            self.objects.push(name.to_string());
        }
    }

    pub fn add_scope_edge(&mut self, child: &str, parent: &str) {
        self.add_object(child);
        self.add_object(parent);
        let edge = (child.to_string(), parent.to_string());
        if !self.scope_edges.contains(&edge) {
            self.scope_edges.push(edge);
        }
    }

    pub fn add_morphism_edge(&mut self, source: &str, target: &str) {
        self.add_object(source);
        self.add_object(target);
        if source == target {
            return;
        }
        let edge = (source.to_string(), target.to_string());
        if !self.morphism_edges.contains(&edge) {
            self.morphism_edges.push(edge);
        }
    }

    pub fn all_edges(&self) -> Vec<(String, String)> {
        let mut edges = self.scope_edges.clone();
        edges.extend(self.morphism_edges.clone());
        edges
    }

    /// Detect cycles via DFS. Returns cycle path if found.
    pub fn has_cycle(&self, edge_set: &str) -> Option<Vec<String>> {
        let edges = match edge_set {
            "scope" => &self.scope_edges,
            "morphism" => &self.morphism_edges,
            _ => return self.has_cycle_on(&self.all_edges()),
        };
        self.has_cycle_on(edges)
    }

    fn has_cycle_on(&self, edges: &[(String, String)]) -> Option<Vec<String>> {
        let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
        for o in &self.objects {
            adj.entry(o).or_default();
        }
        for (c, p) in edges {
            adj.entry(c).or_default().push(p);
        }

        const WHITE: u8 = 0;
        const GRAY: u8 = 1;
        const BLACK: u8 = 2;

        let mut color: HashMap<&str, u8> =
            self.objects.iter().map(|o| (o.as_str(), WHITE)).collect();
        let mut parent_map: HashMap<&str, Option<&str>> =
            self.objects.iter().map(|o| (o.as_str(), None)).collect();

        fn dfs<'a>(
            u: &'a str,
            adj: &HashMap<&'a str, Vec<&'a str>>,
            color: &mut HashMap<&'a str, u8>,
            parent_map: &mut HashMap<&'a str, Option<&'a str>>,
        ) -> Option<Vec<String>> {
            color.insert(u, GRAY);
            if let Some(neighbors) = adj.get(u) {
                for &v in neighbors {
                    if color.get(v) == Some(&GRAY) {
                        let mut cycle = vec![v.to_string(), u.to_string()];
                        let mut w = u;
                        while let Some(Some(p)) = parent_map.get(w) {
                            if *p == v {
                                break;
                            }
                            cycle.push(p.to_string());
                            w = p;
                        }
                        cycle.reverse();
                        return Some(cycle);
                    }
                    if color.get(v) == Some(&WHITE) {
                        parent_map.insert(v, Some(u));
                        if let Some(result) = dfs(v, adj, color, parent_map) {
                            return Some(result);
                        }
                    }
                }
            }
            color.insert(u, BLACK);
            None
        }

        for o in &self.objects {
            if color.get(o.as_str()) == Some(&WHITE) {
                if let Some(cycle) = dfs(o, &adj, &mut color, &mut parent_map) {
                    return Some(cycle);
                }
            }
        }
        None
    }

    /// Count connected components using union-find.
    pub fn connected_components(&self, edge_set: &str) -> usize {
        let edges = match edge_set {
            "scope" => self.scope_edges.clone(),
            "morphism" => self.morphism_edges.clone(),
            _ => self.all_edges(),
        };

        if self.objects.is_empty() {
            return 0;
        }

        let idx: HashMap<&str, usize> = self
            .objects
            .iter()
            .enumerate()
            .map(|(i, o)| (o.as_str(), i))
            .collect();
        let n = self.objects.len();
        let mut parent: Vec<usize> = (0..n).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            let mut x = x;
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }

        for (a, b) in &edges {
            if let (Some(&ia), Some(&ib)) = (idx.get(a.as_str()), idx.get(b.as_str())) {
                let ra = find(&mut parent, ia);
                let rb = find(&mut parent, ib);
                if ra != rb {
                    parent[ra] = rb;
                }
            }
        }

        let mut roots: HashSet<usize> = HashSet::new();
        for i in 0..n {
            roots.insert(find(&mut parent, i));
        }
        roots.len()
    }
}

/// Presheaf F: P^op -> Set. Maps scopes to declarations.
#[derive(Debug, Clone, Default)]
pub struct Presheaf {
    pub sections: HashMap<String, Vec<Declaration>>,
}

impl Presheaf {
    pub fn assign(&mut self, scope: &str, decl: Declaration) {
        self.sections
            .entry(scope.to_string())
            .or_default()
            .push(decl);
    }
}

/// Abstract simplicial complex (face-closed).
#[derive(Debug, Clone)]
pub struct SimplicialComplex {
    pub vertices: Vec<String>,
    pub simplices: HashSet<Vec<usize>>,
}

impl SimplicialComplex {
    pub fn new(vertices: Vec<String>) -> Self {
        Self {
            vertices,
            simplices: HashSet::new(),
        }
    }

    pub fn add_simplex(&mut self, simplex: Vec<usize>) {
        if self.simplices.contains(&simplex) {
            return;
        }
        self.simplices.insert(simplex.clone());
        if simplex.len() > 1 {
            for i in 0..simplex.len() {
                let mut face = simplex.clone();
                face.remove(i);
                self.add_simplex(face);
            }
        }
    }

    pub fn k_simplices(&self, k: usize) -> Vec<Vec<usize>> {
        let mut result: Vec<Vec<usize>> = self
            .simplices
            .iter()
            .filter(|s| s.len() == k + 1)
            .cloned()
            .collect();
        result.sort();
        result
    }

    pub fn dimension(&self) -> i32 {
        if self.simplices.is_empty() {
            return -1;
        }
        self.simplices
            .iter()
            .map(|s| s.len() as i32 - 1)
            .max()
            .unwrap_or(-1)
    }

    pub fn f_vector(&self) -> Vec<usize> {
        let d = self.dimension();
        if d < 0 {
            return vec![];
        }
        (0..=d as usize)
            .map(|k| self.k_simplices(k).len())
            .collect()
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.f_vector()
            .iter()
            .enumerate()
            .map(|(k, &fk)| if k % 2 == 0 { fk as i64 } else { -(fk as i64) })
            .sum()
    }
}

/// Parsed .atp program
pub struct ParsedProgram {
    pub poset: Poset,
    pub presheaf: Presheaf,
}

/// A single cohomological obstruction.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ObstructionClass {
    #[pyo3(get)]
    pub degree: usize,
    #[pyo3(get)]
    pub kind: String,
    #[pyo3(get)]
    pub stable_norm: f64,
    #[pyo3(get)]
    pub description: String,
}

/// Complete cohomological report.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CohomologyReport {
    #[pyo3(get)]
    pub betti: Vec<usize>,
    #[pyo3(get)]
    pub euler_characteristic: i64,
    #[pyo3(get)]
    pub obstructions: Vec<ObstructionClass>,
    #[pyo3(get)]
    pub verdict: Verdict,
}

/// Full compilation result.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CompilationResult {
    #[pyo3(get)]
    pub parse_time_ms: f64,
    #[pyo3(get)]
    pub nerve_time_ms: f64,
    #[pyo3(get)]
    pub coboundary_time_ms: f64,
    #[pyo3(get)]
    pub cohomology_time_ms: f64,
    #[pyo3(get)]
    pub n_objects: usize,
    #[pyo3(get)]
    pub n_edges: usize,
    #[pyo3(get)]
    pub f_vector: Vec<usize>,
    #[pyo3(get)]
    pub dimension: i32,
    #[pyo3(get)]
    pub euler_characteristic: i64,
    #[pyo3(get)]
    pub d_squared_zero: bool,
    #[pyo3(get)]
    pub tau: f64,
    #[pyo3(get)]
    pub betti: Vec<usize>,
    #[pyo3(get)]
    pub verdict: Verdict,
    #[pyo3(get)]
    pub warnings: Vec<String>,
    #[pyo3(get)]
    pub obstructions: Vec<ObstructionClass>,
}

#[pymethods]
impl CompilationResult {
    #[getter]
    fn total_time_ms(&self) -> f64 {
        self.parse_time_ms + self.nerve_time_ms + self.coboundary_time_ms + self.cohomology_time_ms
    }

    fn __repr__(&self) -> String {
        format!(
            "CompilationResult(verdict={:?}, betti={:?}, tau={:.2}, time={:.2}ms)",
            self.verdict,
            self.betti,
            self.tau,
            self.total_time_ms()
        )
    }
}

// ============================================================================
// SECTION 2: Nerve construction (replaces toc/nerve.py)
// ============================================================================

/// Compute transitive closure via Floyd-Warshall.
fn transitive_closure(objects: &[String], edges: &[(String, String)]) -> HashSet<(usize, usize)> {
    let n = objects.len();
    let idx: HashMap<&str, usize> = objects
        .iter()
        .enumerate()
        .map(|(i, o)| (o.as_str(), i))
        .collect();

    let mut reach = vec![vec![false; n]; n];
    for i in 0..n {
        reach[i][i] = true;
    }
    for (c, p) in edges {
        if let (Some(&ic), Some(&ip)) = (idx.get(c.as_str()), idx.get(p.as_str())) {
            reach[ic][ip] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }

    let mut result = HashSet::new();
    for i in 0..n {
        for j in 0..n {
            if reach[i][j] && i != j {
                result.insert((i, j));
            }
        }
    }
    result
}

/// Build nerve N(P) of finite poset P.
pub fn build_nerve(poset: &Poset) -> SimplicialComplex {
    let edges = poset.all_edges();
    let n = poset.objects.len();
    let closure = transitive_closure(&poset.objects, &edges);

    let mut sc = SimplicialComplex::new(poset.objects.clone());

    // 0-simplices
    for i in 0..n {
        sc.add_simplex(vec![i]);
    }

    // k-simplices: totally ordered subsets (chains)
    for size in 2..=n {
        if size > 10 {
            break;
        } // cap to avoid combinatorial explosion
        let indices: Vec<usize> = (0..n).collect();
        for combo in combinations(&indices, size) {
            // Check if this subset is totally ordered
            let mut is_chain = true;
            let mut sorted_combo = combo.clone();
            sorted_combo.sort_by(|&a, &b| {
                let a_below_b = closure.contains(&(a, b));
                let b_below_a = closure.contains(&(b, a));
                if a_below_b {
                    std::cmp::Ordering::Less
                } else if b_below_a {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            });

            for w in sorted_combo.windows(2) {
                if !closure.contains(&(w[0], w[1])) && !closure.contains(&(w[1], w[0])) {
                    is_chain = false;
                    break;
                }
            }
            if is_chain {
                let mut simplex = combo;
                simplex.sort();
                sc.add_simplex(simplex);
            }
        }
    }

    sc
}

/// Generate combinations of `k` elements from `items`.
fn combinations(items: &[usize], k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![vec![]];
    }
    if items.len() < k {
        return vec![];
    }
    let mut result = Vec::new();
    for (i, &item) in items.iter().enumerate() {
        let rest = &items[i + 1..];
        for mut combo in combinations(rest, k - 1) {
            combo.insert(0, item);
            result.push(combo);
        }
    }
    result
}

// ============================================================================
// SECTION 3: Cohomology (replaces toc/cohomology.py)
// ============================================================================

/// Compute Betti numbers for simplicial complex.
pub fn compute_betti_numbers(simplices_by_dim: &[Vec<Vec<usize>>]) -> Vec<usize> {
    let max_dim = simplices_by_dim.len();
    let mut deltas: Vec<DMatrix<f64>> = Vec::new();

    for k in 0..max_dim.saturating_sub(1) {
        let delta = coboundary_matrix(&simplices_by_dim[k], &simplices_by_dim[k + 1]);
        deltas.push(delta);
    }

    let mut betti = Vec::new();
    for k in 0..max_dim {
        let dk = if k < deltas.len() {
            Some(&deltas[k])
        } else {
            None
        };
        let dk_prev = if k > 0 && k - 1 < deltas.len() {
            Some(&deltas[k - 1])
        } else {
            None
        };

        let dim_ck = simplices_by_dim[k].len();
        let rank_out = dk.map(|d| compute_rank(d, 1e-10)).unwrap_or(0);
        let rank_in = dk_prev.map(|d| compute_rank(d, 1e-10)).unwrap_or(0);
        betti.push(dim_ck.saturating_sub(rank_out).saturating_sub(rank_in));
    }

    betti
}

/// Classify obstructions from Betti numbers.
fn classify_obstructions(
    betti: &[usize],
    _simplices_by_dim: &[Vec<Vec<usize>>],
    _vertex_names: &[String],
) -> Vec<ObstructionClass> {
    let mut obstructions = Vec::new();

    for (k, &b_k) in betti.iter().enumerate() {
        if k == 0 && b_k > 1 {
            obstructions.push(ObstructionClass {
                degree: 0,
                kind: "connectivity".into(),
                stable_norm: 0.0,
                description: format!("{} disconnected components (expected 1)", b_k),
            });
        } else if k == 1 && b_k > 0 {
            obstructions.push(ObstructionClass {
                degree: 1,
                kind: "semantic_hole".into(),
                stable_norm: b_k as f64,
                description: format!(
                    "{} circular dependenc{} detected",
                    b_k,
                    if b_k == 1 { "y" } else { "ies" }
                ),
            });
        } else if k == 2 && b_k > 0 {
            obstructions.push(ObstructionClass {
                degree: 2,
                kind: "structural_hole".into(),
                stable_norm: b_k as f64,
                description: format!(
                    "{} proof gap{} across modules",
                    b_k,
                    if b_k == 1 { "" } else { "s" }
                ),
            });
        } else if k >= 3 && b_k > 0 {
            obstructions.push(ObstructionClass {
                degree: k,
                kind: "higher".into(),
                stable_norm: 0.0,
                description: format!("Higher obstruction in H^{} (b_{} = {})", k, k, b_k),
            });
        }
    }

    obstructions
}

// ============================================================================
// SECTION 4: Stable norm LP solver (replaces toc/stable_norm.py)
// ============================================================================

/// Boundary matrix d_k: C_k -> C_{k-1} (transpose of coboundary).
pub fn boundary_matrix(
    simplices_k: &[Vec<usize>],
    simplices_k_minus1: &[Vec<usize>],
) -> DMatrix<f64> {
    let n_rows = simplices_k_minus1.len();
    let n_cols = simplices_k.len();

    if n_rows == 0 || n_cols == 0 {
        return DMatrix::zeros(n_rows, n_cols);
    }

    let tau_idx: HashMap<&Vec<usize>, usize> = simplices_k_minus1
        .iter()
        .enumerate()
        .map(|(j, s)| (s, j))
        .collect();
    let mut partial = DMatrix::zeros(n_rows, n_cols);

    for (j, sigma) in simplices_k.iter().enumerate() {
        for face_pos in 0..sigma.len() {
            let mut tau: Vec<usize> = Vec::with_capacity(sigma.len() - 1);
            for (k, &v) in sigma.iter().enumerate() {
                if k != face_pos {
                    tau.push(v);
                }
            }
            if let Some(&i) = tau_idx.get(&tau) {
                partial[(i, j)] = if face_pos % 2 == 0 { 1.0 } else { -1.0 };
            }
        }
    }

    partial
}

/// Compute stable norm ||[z]||_s via IRLS.
pub fn stable_norm_lp(
    cycle: &[f64],
    boundary_k: &DMatrix<f64>,
    boundary_k_minus1: Option<&DMatrix<f64>>,
) -> (f64, Vec<f64>) {
    let n = cycle.len();
    let cycle_vec = nalgebra::DVector::from_column_slice(cycle);

    // Verify cycle
    if boundary_k.ncols() == n && boundary_k.nrows() > 0 {
        let residual = boundary_k * &cycle_vec;
        if residual.iter().map(|v| v.abs()).fold(0.0f64, f64::max) > 1e-8 {
            return (f64::INFINITY, cycle.to_vec());
        }
    }

    let bk = match boundary_k_minus1 {
        Some(b) if b.ncols() > 0 => b,
        _ => {
            let norm: f64 = cycle.iter().map(|v| v.abs()).sum();
            return (norm, cycle.to_vec());
        }
    };

    let m = bk.ncols();
    let mut t = nalgebra::DVector::zeros(m);
    let epsilon = 1e-8;

    for _ in 0..50 {
        let r = &cycle_vec + bk * &t;
        let w: Vec<f64> = r.iter().map(|&v| 1.0 / v.abs().max(epsilon)).collect();
        let w_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_vec(w));

        let btw = bk.transpose() * &w_diag;
        let btwb = &btw * bk + DMatrix::identity(m, m) * epsilon;
        let btwz = btw * &cycle_vec;

        if let Some(decomp) = btwb.clone().lu().try_inverse() {
            t = -(decomp * btwz);
        } else {
            break;
        }
    }

    let minimizing = &cycle_vec + bk * &t;
    let norm: f64 = minimizing.iter().map(|v| v.abs()).sum();
    (norm, minimizing.as_slice().to_vec())
}

// ============================================================================
// SECTION 5: Parser (replaces toc/parser.py - simplified)
// ============================================================================

/// Parse a simplified .atp source into a Poset + Presheaf.
///
/// Format:
/// ```text
/// manifold M { ... }
/// morphism f : A -> B { ... }
/// sheaf S over M { ... }
/// ```
pub fn parse_atp(source: &str) -> ParsedProgram {
    let mut poset = Poset::default();
    let mut presheaf = Presheaf::default();
    let mut current_scope = "__global__".to_string();

    poset.add_object("__global__");

    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
            continue;
        }

        if let Some(name) = trimmed
            .strip_prefix("manifold ")
            .and_then(|s| s.split_whitespace().next())
        {
            let name = name.trim_end_matches('{').trim();
            poset.add_scope_edge(name, &current_scope);
            presheaf.assign(
                &current_scope,
                Declaration {
                    name: name.to_string(),
                    kind: DeclKind::Manifold,
                    target: None,
                    source: None,
                    body: String::new(),
                },
            );
            current_scope = name.to_string();
        } else if trimmed.starts_with("morphism ") {
            // morphism f : A -> B
            let parts: Vec<&str> = trimmed.splitn(2, ':').collect();
            if parts.len() == 2 {
                let name = parts[0]
                    .strip_prefix("morphism ")
                    .unwrap_or("")
                    .trim()
                    .trim_end_matches('{')
                    .trim();
                let arrow_parts: Vec<&str> = parts[1].split("->").collect();
                if arrow_parts.len() == 2 {
                    let src = arrow_parts[0].trim();
                    let tgt = arrow_parts[1].trim().trim_end_matches('{').trim();
                    poset.add_morphism_edge(src, tgt);
                    presheaf.assign(
                        &current_scope,
                        Declaration {
                            name: name.to_string(),
                            kind: DeclKind::Morphism,
                            source: Some(src.to_string()),
                            target: Some(tgt.to_string()),
                            body: String::new(),
                        },
                    );
                }
            }
        } else if let Some(rest) = trimmed.strip_prefix("sheaf ") {
            let name = rest
                .split_whitespace()
                .next()
                .unwrap_or("")
                .trim_end_matches('{');
            poset.add_scope_edge(name, &current_scope);
            presheaf.assign(
                &current_scope,
                Declaration {
                    name: name.to_string(),
                    kind: DeclKind::Sheaf,
                    target: None,
                    source: None,
                    body: String::new(),
                },
            );
        } else if trimmed == "}" {
            // pop scope
            if let Some(parent) = poset
                .scope_edges
                .iter()
                .find(|(c, _)| *c == current_scope)
                .map(|(_, p)| p.clone())
            {
                current_scope = parent;
            }
        }
    }

    ParsedProgram { poset, presheaf }
}

// ============================================================================
// SECTION 6: Pipeline orchestrator (replaces toc/pipeline.py)
// ============================================================================

/// Run the full TOC pipeline: Parse -> Nerve -> Coboundary -> Cohomology -> Verdict.
pub fn compile_atp_source(source: &str) -> CompilationResult {
    let mut warnings = Vec::new();

    // Step 1: Parse
    let t0 = Instant::now();
    let parsed = parse_atp(source);
    let parse_time = t0.elapsed().as_secs_f64() * 1000.0;

    let objects = parsed.poset.objects.clone();
    let edges = parsed.poset.all_edges();

    // Step 2: Nerve
    let t0 = Instant::now();
    let nerve = build_nerve(&parsed.poset);
    let nerve_time = t0.elapsed().as_secs_f64() * 1000.0;

    let f_vec = nerve.f_vector();
    let dim = nerve.dimension();
    let euler = nerve.euler_characteristic();

    // Step 3: Coboundary
    let t0 = Instant::now();
    let max_k = if dim >= 0 { dim as usize + 1 } else { 0 };
    let simplices_by_dim: Vec<Vec<Vec<usize>>> = (0..max_k).map(|k| nerve.k_simplices(k)).collect();

    let mut deltas: Vec<DMatrix<f64>> = Vec::new();
    for k in 0..simplices_by_dim.len().saturating_sub(1) {
        let dk = coboundary_matrix(&simplices_by_dim[k], &simplices_by_dim[k + 1]);
        deltas.push(dk);
    }

    let mut d_squared_ok = true;
    for k in 0..deltas.len().saturating_sub(1) {
        if deltas[k].nrows() > 0 && deltas[k + 1].nrows() > 0 {
            let (ok, _) = verify_d_squared_zero(&deltas[k], &deltas[k + 1]);
            if !ok {
                d_squared_ok = false;
            }
        }
    }

    let tau = if !deltas.is_empty() && deltas[0].nrows() > 0 && deltas[0].ncols() > 0 {
        coboundary_density(&deltas[0])
    } else {
        0.0
    };
    let coboundary_time = t0.elapsed().as_secs_f64() * 1000.0;

    // Step 4: Cohomology
    let t0 = Instant::now();
    let betti = compute_betti_numbers(&simplices_by_dim);
    let mut obstructions = classify_obstructions(&betti, &simplices_by_dim, &objects);
    let cohomology_time = t0.elapsed().as_secs_f64() * 1000.0;

    // Cycle detection on morphism edges
    if let Some(cycle) = parsed.poset.has_cycle("morphism") {
        obstructions.push(ObstructionClass {
            degree: 1,
            kind: "semantic_hole".into(),
            stable_norm: cycle.len() as f64,
            description: format!("Circular dependency: {}", cycle.join(" -> ")),
        });
    }

    // Morphism connectivity check
    if !parsed.poset.morphism_edges.is_empty() {
        let morph_components = parsed.poset.connected_components("morphism");
        if morph_components > 1 {
            warnings.push(format!(
                "Morphism graph has {} connected components (possible disconnected modules)",
                morph_components
            ));
        }
    }

    let has_holes = betti.iter().skip(1).any(|&b| b > 0) || !obstructions.is_empty();
    let verdict = if has_holes {
        Verdict::Coal
    } else {
        Verdict::Diamond
    };

    CompilationResult {
        parse_time_ms: parse_time,
        nerve_time_ms: nerve_time,
        coboundary_time_ms: coboundary_time,
        cohomology_time_ms: cohomology_time,
        n_objects: objects.len(),
        n_edges: edges.len(),
        f_vector: f_vec,
        dimension: dim,
        euler_characteristic: euler,
        d_squared_zero: d_squared_ok,
        tau,
        betti,
        verdict,
        warnings,
        obstructions,
    }
}

// ============================================================================
// PyO3 bridge
// ============================================================================

#[pyfunction]
#[pyo3(name = "compile_atp")]
pub fn py_compile_atp(source: &str) -> CompilationResult {
    compile_atp_source(source)
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Verdict>()?;
    m.add_class::<ObstructionClass>()?;
    m.add_class::<CohomologyReport>()?;
    m.add_class::<CompilationResult>()?;
    m.add_class::<Poset>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_compile_atp, m)?)?;
    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poset_add_object() {
        let mut p = Poset::default();
        p.add_object("A");
        p.add_object("B");
        p.add_object("A"); // duplicate
        assert_eq!(p.objects.len(), 2);
    }

    #[test]
    fn test_poset_cycle_detection() {
        let mut p = Poset::default();
        p.add_morphism_edge("A", "B");
        p.add_morphism_edge("B", "C");
        p.add_morphism_edge("C", "A");
        assert!(p.has_cycle("morphism").is_some());
    }

    #[test]
    fn test_poset_no_cycle() {
        let mut p = Poset::default();
        p.add_morphism_edge("A", "B");
        p.add_morphism_edge("B", "C");
        assert!(p.has_cycle("morphism").is_none());
    }

    #[test]
    fn test_connected_components() {
        let mut p = Poset::default();
        p.add_morphism_edge("A", "B");
        p.add_morphism_edge("C", "D");
        assert_eq!(p.connected_components("morphism"), 2);
    }

    #[test]
    fn test_simplicial_complex_closure() {
        let mut sc = SimplicialComplex::new(vec!["A".into(), "B".into(), "C".into()]);
        sc.add_simplex(vec![0, 1, 2]);
        // Should have: {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2} = 7
        assert_eq!(sc.simplices.len(), 7);
    }

    #[test]
    fn test_f_vector_triangle() {
        let mut sc = SimplicialComplex::new(vec!["A".into(), "B".into(), "C".into()]);
        sc.add_simplex(vec![0, 1, 2]);
        assert_eq!(sc.f_vector(), vec![3, 3, 1]);
    }

    #[test]
    fn test_euler_characteristic() {
        let mut sc = SimplicialComplex::new(vec!["A".into(), "B".into(), "C".into()]);
        sc.add_simplex(vec![0, 1, 2]);
        assert_eq!(sc.euler_characteristic(), 1); // 3 - 3 + 1
    }

    #[test]
    fn test_parse_atp_manifold() {
        let source = "manifold M {\n}\n";
        let parsed = parse_atp(source);
        assert!(parsed.poset.objects.contains(&"M".to_string()));
        assert!(parsed.poset.objects.contains(&"__global__".to_string()));
    }

    #[test]
    fn test_parse_atp_morphism() {
        let source = "morphism f : A -> B\n";
        let parsed = parse_atp(source);
        assert!(parsed
            .poset
            .morphism_edges
            .contains(&("A".to_string(), "B".to_string())));
    }

    #[test]
    fn test_compile_clean() {
        let source = "manifold M {\n  morphism f : A -> B\n}\n";
        let result = compile_atp_source(source);
        assert!(result.d_squared_zero);
    }

    #[test]
    fn test_betti_numbers_point() {
        let simplices = vec![vec![vec![0]]];
        let betti = compute_betti_numbers(&simplices);
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_boundary_matrix_edge() {
        let s0: Vec<Vec<usize>> = vec![vec![0], vec![1]];
        let s1: Vec<Vec<usize>> = vec![vec![0, 1]];
        let partial = boundary_matrix(&s1, &s0);
        assert_eq!(partial.nrows(), 2);
        assert_eq!(partial.ncols(), 1);
    }
}
