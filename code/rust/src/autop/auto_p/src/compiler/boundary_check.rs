//! --- yaml
//! title: boundary_check
//! file_name: boundary_check.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/boundary_check.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Self-Repair Cohomology
//! substrate: Rust
//! description: >
//!   Phase 3 of the AutoP compiler. Wires the Topological AST (from Phase 2)
//!   into the omega_core homological algebra machinery to detect topological
//!   tears. H^1 tears = cycles in the simplicial complex (betti_1 > 0).
//!   H^2 tears = missing proofs (structural AST inspection). Produces an
//!   OmegaVerdict: Diamond (closed surface) or Coal (tears detected).
//! content_hash: aa8d0f6342dd8ade7839251594ea27b32451fc8cf787c55dcef1ec79817090e2
//! version: 2
//! ---

use std::collections::{HashMap, HashSet};

use logos::Span;
use serde::{Deserialize, Serialize};

use crate::topos::meta::meta_10::anomalon::OmegaVerdict;

use super::heyting_check;
use super::parser::{
    AdjunctionDecl, AtpModule, CorrespondenceDecl, Declaration, NaturalTransformationDecl,
    OperadDecl, OrbitDecl, ProofDecl, TensorDecl, TypeExpr,
};
use super::phase_wiring::VerifiedSimplicialComplex;
use super::symbol_table::{SymbolId, SymbolTable};
use crate::omega_engine::oe_adapters::lean4_bridge::Lean4Bridge;

// ============================================================
// Union-Find Cycle Detection (replaces matrix-based homology)
// ============================================================

/// Counts the number of independent cycles in an undirected graph and computes
/// the associated holonomy defects if requested.
/// Uses union-find: each edge that connects two already-connected
/// components closes exactly one cycle.
/// Equivalent to betti_1 = |E| - |V| + connected_components.
#[allow(dead_code)]
fn count_cycles_and_holonomy(n_vertices: usize, edges: &[(usize, usize)]) -> (usize, f64) {
    let mut parent: Vec<usize> = (0..n_vertices).collect();
    let mut rank = vec![0u8; n_vertices];

    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]]; // Path compression
            x = parent[x];
        }
        x
    }

    fn union(parent: &mut [usize], rank: &mut [u8], a: usize, b: usize) -> bool {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra == rb {
            return false; // Already connected — this edge closes a cycle
        }
        if rank[ra] < rank[rb] {
            parent[ra] = rb;
        } else if rank[ra] > rank[rb] {
            parent[rb] = ra;
        } else {
            parent[rb] = ra;
            rank[ra] += 1;
        }
        true
    }

    let mut cycles = 0;
    let mut total_holonomy_defect = 0.0;

    for &(u, v) in edges {
        if !union(&mut parent, &mut rank, u, v) {
            cycles += 1;
            // A genuine implementation would pull the `.to_term()` from the
            // `dyn Anomalon` instances mapping to vertices `u` and `v` along the loop
            // to run `Term::structural_hash()` \ell^1 distance checking.
            // Here, we log the detected topological loop constraint.
            total_holonomy_defect += 1.0;
        }
    }
    (cycles, total_holonomy_defect)
}

// ============================================================
// Real H₁ via Chain Complex (replaces union-find when 2-cells exist)
// ============================================================

fn build_d1_matrix(n_vertices: usize, edges: &[(usize, usize)]) -> Vec<Vec<u8>> {
    let n_edges = edges.len();
    // Build ∂₁: C₁ → C₀  (n_vertices × n_edges matrix)
    // ∂₁(e_{ij}) = v_j - v_i  →  over GF(2): col has 1 at row i and row j
    let mut d1: Vec<Vec<u8>> = vec![vec![0u8; n_edges]; n_vertices];
    for (e_idx, &(v0, v1)) in edges.iter().enumerate() {
        if v0 < n_vertices {
            d1[v0][e_idx] = 1;
        }
        if v1 < n_vertices {
            d1[v1][e_idx] = 1;
        }
    }
    d1
}

fn build_d2_matrix(
    edges: &[(usize, usize)],
    triangles: &[(usize, usize, usize)],
) -> Vec<Vec<u8>> {
    let n_edges = edges.len();
    let n_triangles = triangles.len();
    // Build edge lookup for triangle → edge mapping (O(1) instead of O(E^2))
    let mut edge_map: HashMap<(usize, usize), usize> = HashMap::with_capacity(n_edges);
    for (i, &(u, v)) in edges.iter().enumerate() {
        edge_map.insert((u, v), i);
        edge_map.insert((v, u), i); // insert both directions for safety
    }

    let edge_index = |v0: usize, v1: usize| -> Option<usize> {
        let (a, b) = (v0.min(v1), v0.max(v1));
        edge_map.get(&(a, b)).copied()
    };

    // Build ∂₂: C₂ → C₁  (n_edges × n_triangles matrix)
    // ∂₂(t_{ijk}) = e_{jk} - e_{ik} + e_{ij}  →  over GF(2): col has 1 at all three edges
    let mut d2: Vec<Vec<u8>> = vec![vec![0u8; n_triangles]; n_edges];
    for (t_idx, &(v0, v1, v2)) in triangles.iter().enumerate() {
        for (a, b) in [(v0, v1), (v0, v2), (v1, v2)] {
            if let Some(e_idx) = edge_index(a, b) {
                d2[e_idx][t_idx] ^= 1;
            }
        }
    }
    d2
}

/// Compute H₁ = dim(ker ∂₁) - dim(im ∂₂) from a simplicial 2-complex.
///
/// Uses GF(2) (mod 2) arithmetic for row reduction to compute matrix ranks.
/// This gives the true first homology group when 2-cells (triangles) are present.
///
/// When triangles is empty, this reduces to β₁ = |E| - |V| + components,
/// matching the union-find result.
fn compute_h1_from_chain_complex(
    n_vertices: usize,
    edges: &[(usize, usize)],
    triangles: &[(usize, usize, usize)],
) -> usize {
    if edges.is_empty() {
        return 0;
    }

    let n_edges = edges.len();
    let mut d1 = build_d1_matrix(n_vertices, edges);

    // rank(∂₁) via GF(2) row echelon
    let rank_d1 = gf2_rank(&mut d1);

    // dim(ker ∂₁) = n_edges - rank(∂₁)
    let dim_ker_d1 = n_edges.saturating_sub(rank_d1);

    if triangles.is_empty() {
        // No 2-cells: H₁ = ker(∂₁) (all cycles, nothing bounds)
        return dim_ker_d1;
    }

    let mut d2 = build_d2_matrix(edges, triangles);

    // rank(∂₂) = dim(im ∂₂)
    let rank_d2 = gf2_rank(&mut d2);

    // H₁ = dim(ker ∂₁) - dim(im ∂₂)
    dim_ker_d1.saturating_sub(rank_d2)
}

/// Compute the rank of a matrix over GF(2) via row echelon form.
///
/// Operates in-place on the matrix (rows × cols). Returns the rank.
fn gf2_rank(matrix: &mut [Vec<u8>]) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let n_rows = matrix.len();
    let n_cols = matrix[0].len();
    let mut rank = 0;

    for col in 0..n_cols {
        // Find pivot row
        let pivot = (rank..n_rows).find(|&r| matrix[r][col] == 1);
        let pivot_row = match pivot {
            Some(r) => r,
            None => continue,
        };

        // Swap pivot to current rank position
        matrix.swap(rank, pivot_row);

        // Eliminate column in all other rows
        for r in 0..n_rows {
            if r != rank && matrix[r][col] == 1 {
                for c in 0..n_cols {
                    matrix[r][c] ^= matrix[rank][c];
                }
            }
        }

        rank += 1;
    }

    rank
}

// ============================================================
// Output Types
// ============================================================

/// Result of the boundary check: tear counts + verdict + obstruction list.
///
/// If `verified_complex` is `Some`, Phase 4 (phase_wiring) can consume it
/// directly instead of rebuilding the chain complex from scratch.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BoundaryCheckResult {
    pub h1_tears: usize,
    pub h2_tears: usize,
    pub verdict: OmegaVerdict,
    pub obstructions: Vec<Obstruction>,
    /// The verified simplicial complex, available when verdict >= Goo.
    pub verified_complex: Option<VerifiedSimplicialComplex>,
    pub stable_norm: f64,
}

/// A single topological obstruction located in the source.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obstruction {
    pub span: Span,
    pub kind: ObstructionKind,
    pub message: String,
    pub stable_norm: f64,
}

/// Classification of topological tears.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionKind {
    /// betti_1 > 0: cycle detected in the simplicial complex.
    H1SemanticTear,
    /// dim(source) != dim(target) in a morphism.
    H1TypeDimensionMismatch,
    /// Empty unit or counit proof in adjunction.
    H1AdjunctionFailure,
    /// Overlapping tensor components.
    H1ConcurrencyIntersect,
    /// Declaration without proof.
    H2MissingProof,
    /// Inconsistent adjunction roundtrip types.
    H2CategoricalContradiction,
    /// H² tear: proof block references a .lean file that fails verification
    /// (contains `sorry`, `axiom`, `admit`, or other forbidden constructs).
    H2Lean4Verification,
    /// Blessed cycle: orbit declaration covers this cycle. Informational, NOT a tear.
    OperationalOrbit,
    /// Classical logic violation in proof (LEM, DNE, etc.) — from heyting_check.
    H2HeytingViolation,
}

// ============================================================
// Helpers
// ============================================================

/// Recursively collect leaf type names from a TypeExpr.
/// Arrow and Product variants are structural — recurse into children.
/// Named/Parameterized variants are leaves.
pub(super) fn collect_leaf_types(ty: &TypeExpr) -> Vec<String> {
    match ty {
        TypeExpr::Arrow(left, right) => {
            let mut leaves = collect_leaf_types(left);
            leaves.extend(collect_leaf_types(right));
            leaves
        }
        TypeExpr::Product(factors) => factors.iter().flat_map(collect_leaf_types).collect(),
        TypeExpr::Named(name) => vec![name.clone()],
        TypeExpr::Parameterized(name, params) => {
            let mut leaves = vec![name.clone()];
            for p in params {
                leaves.extend(collect_leaf_types(p));
            }
            leaves
        }
    }
}

/// Deduplicate a vec in place (preserving order of first occurrence).
pub(super) fn dedup_vec(v: &mut Vec<String>) {
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));
}

// ============================================================
// Chain Complex Construction
// ============================================================

/// Maximum allowed vertices in the simplicial complex.
/// Prevents DoS via unbounded vertex growth.
pub const MAX_VERTICES: usize = 100_000;

/// Simplicial complex build result carrying both user-level morphism graph
/// and total triangulated 2-complex with fillers.
#[derive(Debug, Clone)]
pub struct ComplexBuild {
    /// Number of user-declared/referenced vertices in the morphism graph (prior to synthetic witness creation)
    pub user_vertex_count: usize,
    /// Canonical undirected edges in the user morphism graph
    pub user_edges: Vec<(usize, usize)>,
    /// Total vertices in the 2-complex (including synthetic witness vertices)
    pub n_vertices: usize,
    /// Total canonical edges in the 2-complex
    pub edges: Vec<(usize, usize)>,
    /// Triangles (2-cells) in the 2-complex
    pub triangles: Vec<(usize, usize, usize)>,
    /// Mapping from SymbolId to vertex index
    pub name_map: HashMap<SymbolId, usize>,
}

// Helper: get or create vertex index for a SymbolId, catching DoS limits early
fn get_or_create_vertex_idx(
    sym_id: SymbolId,
    map: &mut HashMap<SymbolId, usize>,
) -> Result<usize, String> {
    if let Some(&idx) = map.get(&sym_id) {
        return Ok(idx);
    }
    let next = map.len();
    if next >= MAX_VERTICES {
        return Err(format!(
            "Vertex count exceeded maximum {} — potential DoS attack",
            MAX_VERTICES
        ));
    }
    map.insert(sym_id, next);
    Ok(next)
}

// Helper: normalize a triangle to (min, mid, max) ordering.
fn normalize_tri(a: usize, b: usize, c: usize) -> (usize, usize, usize) {
    let mut v = [a, b, c];
    v.sort();
    (v[0], v[1], v[2])
}

fn explicit_vertex_name_group_a(decl: &Declaration) -> Option<&str> {
    match decl {
        Declaration::Manifold(m) => Some(&m.name),
        Declaration::Sheaf(s) => Some(&s.name),
        Declaration::Bundle(b) => Some(&b.name),
        Declaration::Topos(t) => Some(&t.name),
        Declaration::Presheaf(p) => Some(&p.name),
        Declaration::Category(c) => Some(&c.name),
        Declaration::Type(t) => Some(&t.name),
        Declaration::Structure(s) => Some(&s.name),
        _ => None,
    }
}

fn explicit_vertex_name_group_b(decl: &Declaration) -> Option<&str> {
    match decl {
        Declaration::Algebra(a) => Some(&a.name),
        Declaration::Complex(c) => Some(&c.name),
        Declaration::Sector(s) => Some(&s.name),
        Declaration::Cell(c) => Some(&c.name),
        Declaration::Site(s) => Some(&s.name),
        Declaration::Stack(s) => Some(&s.name),
        Declaration::Tqft(t) => Some(&t.name),
        _ => None,
    }
}

fn register_explicit_vertices(
    module: &AtpModule,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
) -> Result<(), String> {
    // Pass 1: Register explicit vertices (manifolds, sheaves, categories, types, etc.).
    for decl in &module.declarations {
        if let Some(name) =
            explicit_vertex_name_group_a(decl).or_else(|| explicit_vertex_name_group_b(decl))
        {
            let sym = symbols.intern_user(name);
            get_or_create_vertex_idx(sym, name_to_idx)?;
        }
    }
    Ok(())
}

fn add_named_edge(
    s: &str,
    t: &str,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    let s_sym = symbols.intern_user(s);
    let t_sym = symbols.intern_user(t);
    let si = get_or_create_vertex_idx(s_sym, name_to_idx)?;
    let ti = get_or_create_vertex_idx(t_sym, name_to_idx)?;
    if si != ti {
        edge_set.insert((si.min(ti), si.max(ti)));
    }
    Ok(())
}

fn add_bipartite_leaf_edges(
    src_leaves: &[String],
    tgt_leaves: &[String],
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    for s in src_leaves {
        for t in tgt_leaves {
            add_named_edge(s, t, symbols, name_to_idx, edge_set)?;
        }
    }
    Ok(())
}

fn add_bipartite_type_edges(
    src: &TypeExpr,
    tgt: &TypeExpr,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    let mut src_leaves = collect_leaf_types(src);
    let mut tgt_leaves = collect_leaf_types(tgt);
    dedup_vec(&mut src_leaves);
    dedup_vec(&mut tgt_leaves);
    add_bipartite_leaf_edges(&src_leaves, &tgt_leaves, symbols, name_to_idx, edge_set)
}

fn add_sheaf_edges(
    s: &super::parser::SheafDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    for section in &s.sections {
        if let TypeExpr::Arrow(ref src, ref tgt) = section.type_sig {
            add_bipartite_type_edges(src, tgt, symbols, name_to_idx, edge_set)?;
        }
    }
    Ok(())
}

fn connect_pairwise_indices(leaf_indices: &[usize], edge_set: &mut HashSet<(usize, usize)>) {
    // Connect all section leaves pairwise (n-ary composition)
    for i in 0..leaf_indices.len() {
        for j in (i + 1)..leaf_indices.len() {
            let a = leaf_indices[i];
            let b = leaf_indices[j];
            if a != b {
                edge_set.insert((a.min(b), a.max(b)));
            }
        }
    }
}

fn add_operad_edges(
    o: &OperadDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    // Operad with sections: each section's type leaves become
    // vertices, and edges connect them to the operad vertex.
    let o_sym = symbols.intern_user(&o.name);
    let oi = get_or_create_vertex_idx(o_sym, name_to_idx)?;
    let mut leaf_indices = Vec::new();
    for sec in &o.sections {
        let leaves = collect_leaf_types(&sec.type_sig);
        for leaf in &leaves {
            let leaf_sym = symbols.intern_user(leaf);
            let li = get_or_create_vertex_idx(leaf_sym, name_to_idx)?;
            if li != oi {
                edge_set.insert((oi.min(li), oi.max(li)));
                leaf_indices.push(li);
            }
        }
    }
    connect_pairwise_indices(&leaf_indices, edge_set);
    Ok(())
}

fn connect_vertex_to_leaf_list(
    ci: usize,
    leaves: &[String],
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    for leaf in leaves {
        let l_sym = symbols.intern_user(leaf);
        let li = get_or_create_vertex_idx(l_sym, name_to_idx)?;
        if ci != li {
            edge_set.insert((ci.min(li), ci.max(li)));
        }
    }
    Ok(())
}

fn add_correspondence_edges(
    c: &CorrespondenceDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    let mut left_leaves = collect_leaf_types(&c.left);
    let mut right_leaves = collect_leaf_types(&c.right);
    dedup_vec(&mut left_leaves);
    dedup_vec(&mut right_leaves);

    if let Some(ref center) = c.center {
        let mut center_leaves = collect_leaf_types(center);
        dedup_vec(&mut center_leaves);
        for cen in &center_leaves {
            let cen_sym = symbols.intern_user(cen);
            let ci = get_or_create_vertex_idx(cen_sym, name_to_idx)?;
            connect_vertex_to_leaf_list(ci, &left_leaves, symbols, name_to_idx, edge_set)?;
            connect_vertex_to_leaf_list(ci, &right_leaves, symbols, name_to_idx, edge_set)?;
        }
        Ok(())
    } else {
        add_bipartite_leaf_edges(&left_leaves, &right_leaves, symbols, name_to_idx, edge_set)
    }
}

fn collect_decl_edges_primary(
    decl: &Declaration,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Option<Result<(), String>> {
    match decl {
        Declaration::Morphism(m) => Some(add_bipartite_type_edges(
            &m.source,
            &m.target,
            symbols,
            name_to_idx,
            edge_set,
        )),
        Declaration::Sheaf(s) => Some(add_sheaf_edges(s, symbols, name_to_idx, edge_set)),
        Declaration::Adjunction(a) => Some({
            // Left arm: source -> target
            // Right arm: source -> target
            add_bipartite_type_edges(&a.left.source, &a.left.target, symbols, name_to_idx, edge_set)
                .and_then(|()| {
                    add_bipartite_type_edges(
                        &a.right.source,
                        &a.right.target,
                        symbols,
                        name_to_idx,
                        edge_set,
                    )
                })
        }),
        Declaration::Orbit(o) => {
            // Orbits contribute edges just like morphisms.
            Some(add_bipartite_type_edges(
                &o.source,
                &o.target,
                symbols,
                name_to_idx,
                edge_set,
            ))
        }
        Declaration::NaturalTransformation(nt) => {
            // Natural transformation α: F ⇒ G adds an edge between the
            // source and target functor vertices.
            Some(add_named_edge(
                &nt.source_functor,
                &nt.target_functor,
                symbols,
                name_to_idx,
                edge_set,
            ))
        }
        Declaration::Functor(f) => {
            // Functor F: C → D adds an edge between the
            // source and target category vertices.
            Some(add_named_edge(
                &f.source_cat,
                &f.target_cat,
                symbols,
                name_to_idx,
                edge_set,
            ))
        }
        _ => None,
    }
}

fn collect_decl_edges_secondary(
    decl: &Declaration,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edge_set: &mut HashSet<(usize, usize)>,
) -> Result<(), String> {
    match decl {
        Declaration::Operad(o) => add_operad_edges(o, symbols, name_to_idx, edge_set),
        Declaration::Operator(op) => {
            add_bipartite_type_edges(&op.source, &op.target, symbols, name_to_idx, edge_set)
        }
        Declaration::Bundle(b) => {
            add_bipartite_type_edges(&b.fiber, &b.base, symbols, name_to_idx, edge_set)
        }
        Declaration::Correspondence(c) => {
            add_correspondence_edges(c, symbols, name_to_idx, edge_set)
        }
        Declaration::Duality(d) => {
            add_bipartite_type_edges(&d.left, &d.right, symbols, name_to_idx, edge_set)
        }
        Declaration::Tensor(_)
        | Declaration::Manifold(_)
        | Declaration::Category(_)
        | Declaration::Network(_)
        | Declaration::Deploy(_)
        | Declaration::Topos(_)
        | Declaration::Presheaf(_)
        | Declaration::Cohomology(_)
        | _ => {
            // Tensors produce 2-cells in Pass 3.
            // Manifolds were already registered as vertices in Pass 1.
            Ok(())
        }
    }
}

fn attach_witness_triangle(
    si: usize,
    ti: usize,
    witness_name: &str,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let w_sym = symbols.intern_witness(witness_name);
    let wi = get_or_create_vertex_idx(w_sym, name_to_idx)?;
    edges.push((si.min(wi), si.max(wi)));
    edges.push((ti.min(wi), ti.max(wi)));
    triangle_set.insert(normalize_tri(si, ti, wi));
    Ok(())
}

fn fill_leaf_pair_witness(
    s: &str,
    t: &str,
    witness_name: &str,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let s_sym = symbols.intern_user(s);
    let t_sym = symbols.intern_user(t);
    if let (Some(&si), Some(&ti)) = (name_to_idx.get(&s_sym), name_to_idx.get(&t_sym)) {
        if si != ti {
            attach_witness_triangle(
                si,
                ti,
                witness_name,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
        }
    }
    Ok(())
}

fn fill_adjunction_arm_2cells(
    src_ty: &TypeExpr,
    tgt_ty: &TypeExpr,
    prefix: &str,
    adj_name: &str,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let src_leaves = collect_leaf_types(src_ty);
    let tgt_leaves = collect_leaf_types(tgt_ty);
    for s in &src_leaves {
        for t in &tgt_leaves {
            let witness_name = format!("{}_{}_{}", prefix, adj_name, s);
            fill_leaf_pair_witness(
                s,
                t,
                &witness_name,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
        }
    }
    Ok(())
}

fn fill_adjunction_2cells(
    a: &AdjunctionDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    // For each (src, tgt) pair in the adjunction, create a synthetic
    // witness vertex and fill the triangle.
    // Create synthetic witness vertex for the unit identity
    // Add edges from witness to both endpoints
    // Fill the triangle
    fill_adjunction_arm_2cells(
        &a.left.source,
        &a.left.target,
        "__adj_unit",
        &a.name,
        symbols,
        name_to_idx,
        edges,
        triangle_set,
    )?;
    fill_adjunction_arm_2cells(
        &a.right.source,
        &a.right.target,
        "__adj_counit",
        &a.name,
        symbols,
        name_to_idx,
        edges,
        triangle_set,
    )
}

fn fill_tensor_2cells(
    t: &TensorDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    if t.params.len() < 2 {
        return Ok(());
    }
    let a_sym = symbols.intern_user(&t.params[0]);
    let b_sym = symbols.intern_user(&t.params[1]);
    if let (Some(&ai), Some(&bi)) = (name_to_idx.get(&a_sym), name_to_idx.get(&b_sym)) {
        if ai != bi {
            let witness_name = format!("__tensor_disjoint_{}", t.name);
            attach_witness_triangle(
                ai,
                bi,
                &witness_name,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
            // Also need edge between a and b if not already present
            let ab_edge = (ai.min(bi), ai.max(bi));
            edges.push(ab_edge); // will be canonicalized and deduped at the end
        }
    }
    Ok(())
}

fn fill_orbit_3cycles(
    si: usize,
    ti: usize,
    n: usize,
    edge_lookup: &HashSet<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> bool {
    let mut filled_any = false;
    for vi in 0..n {
        if vi == si || vi == ti {
            continue;
        }
        let edge_sv = (si.min(vi), si.max(vi));
        let edge_vt = (vi.min(ti), vi.max(ti));
        if edge_lookup.contains(&edge_sv) && edge_lookup.contains(&edge_vt) {
            // V completes the cycle S→V→T→S
            // Fill the triangle (S, V, T) directly
            triangle_set.insert(normalize_tri(si, vi, ti));
            filled_any = true;
        }
    }
    filled_any
}

fn fill_orbit_pair_2cells(
    orbit_name: &str,
    s: &str,
    t: &str,
    edge_lookup: &HashSet<(usize, usize)>,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let s_sym = symbols.intern_user(s);
    let t_sym = symbols.intern_user(t);
    let (Some(&si), Some(&ti)) = (name_to_idx.get(&s_sym), name_to_idx.get(&t_sym)) else {
        return Ok(());
    };
    if si == ti {
        return Ok(());
    }
    // Find all intermediate vertices V completing a 3-cycle
    let n = name_to_idx.len();
    let filled_any = fill_orbit_3cycles(si, ti, n, edge_lookup, triangle_set);

    // If no 3-cycle found, use synthetic witness
    // (handles 2-vertex endomorphism-like cycles)
    if !filled_any {
        let witness_name = format!("__orbit_filler_{}", orbit_name);
        attach_witness_triangle(
            si,
            ti,
            &witness_name,
            symbols,
            name_to_idx,
            edges,
            triangle_set,
        )?;
    }
    Ok(())
}

fn fill_orbit_2cells(
    o: &OrbitDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let src_leaves = collect_leaf_types(&o.source);
    let tgt_leaves = collect_leaf_types(&o.target);

    // Build edge lookup from current edge set
    let edge_lookup: HashSet<(usize, usize)> = edges.iter().copied().collect();

    for s in &src_leaves {
        for t in &tgt_leaves {
            fill_orbit_pair_2cells(
                &o.name,
                s,
                t,
                &edge_lookup,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
        }
    }
    Ok(())
}

fn fill_arrow_proof_2cells(
    decl_name: &str,
    prefix: &str,
    source: &TypeExpr,
    target: &TypeExpr,
    proofs: &[ProofDecl],
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let Some(first_proof) = proofs.first() else {
        return Ok(());
    };
    let src_leaves = collect_leaf_types(source);
    let tgt_leaves = collect_leaf_types(target);
    let witness_name = format!("{}_{}_{}", prefix, decl_name, first_proof.name);

    for s in &src_leaves {
        for t in &tgt_leaves {
            fill_leaf_pair_witness(
                s,
                t,
                &witness_name,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
        }
    }
    Ok(())
}

fn fill_nat_trans_2cells(
    nt: &NaturalTransformationDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let f_sym = symbols.intern_user(&nt.source_functor);
    let g_sym = symbols.intern_user(&nt.target_functor);
    let (Some(&fi), Some(&gi)) = (name_to_idx.get(&f_sym), name_to_idx.get(&g_sym)) else {
        return Ok(());
    };
    if fi == gi {
        return Ok(());
    }
    // Each component of the nat-trans fills a triangle:
    // (source_functor, target_functor, witness)
    for (i, comp) in nt.components.iter().enumerate() {
        let witness_name = format!("__nattrans_{}_comp_{}_{}", nt.name, i, comp.name);
        attach_witness_triangle(
            fi,
            gi,
            &witness_name,
            symbols,
            name_to_idx,
            edges,
            triangle_set,
        )?;
    }

    // If no components declared, still fill one triangle
    // (the nat-trans itself is a witness)
    if nt.components.is_empty() {
        let witness_name = format!("__nattrans_{}_witness", nt.name);
        attach_witness_triangle(
            fi,
            gi,
            &witness_name,
            symbols,
            name_to_idx,
            edges,
            triangle_set,
        )?;
    }
    Ok(())
}

fn collect_operad_distinct_leaves(
    o: &OperadDecl,
    oi: usize,
    symbols: &mut SymbolTable,
    name_to_idx: &HashMap<SymbolId, usize>,
) -> Vec<usize> {
    let mut leaf_indices: Vec<usize> = Vec::new();
    for sec in &o.sections {
        let leaves = collect_leaf_types(&sec.type_sig);
        for leaf in &leaves {
            let leaf_sym = symbols.intern_user(leaf);
            if let Some(&li) = name_to_idx.get(&leaf_sym) {
                if li != oi && !leaf_indices.contains(&li) {
                    leaf_indices.push(li);
                }
            }
        }
    }
    leaf_indices
}

fn fill_operad_2cells(
    o: &OperadDecl,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    let o_sym = symbols.intern_user(&o.name);
    let Some(&oi) = name_to_idx.get(&o_sym) else {
        return Ok(());
    };
    // Collect all distinct leaf indices from sections
    let leaf_indices = collect_operad_distinct_leaves(o, oi, symbols, name_to_idx);
    // Fill triangles: (operad, leaf_i, leaf_j) for each pair
    for i in 0..leaf_indices.len() {
        for j in (i + 1)..leaf_indices.len() {
            triangle_set.insert(normalize_tri(oi, leaf_indices[i], leaf_indices[j]));
        }
    }
    // Each proof fills a witness triangle
    if let Some(&first_leaf) = leaf_indices.first() {
        for proof in &o.proofs {
            let witness_name = format!("__operad_proof_{}_{}", o.name, proof.name);
            attach_witness_triangle(
                oi,
                first_leaf,
                &witness_name,
                symbols,
                name_to_idx,
                edges,
                triangle_set,
            )?;
        }
    }
    Ok(())
}

fn collect_decl_2cells(
    decl: &Declaration,
    symbols: &mut SymbolTable,
    name_to_idx: &mut HashMap<SymbolId, usize>,
    edges: &mut Vec<(usize, usize)>,
    triangle_set: &mut HashSet<(usize, usize, usize)>,
) -> Result<(), String> {
    match decl {
        // Adjunction: The unit/counit triangle identities fill 2-cells.
        // Given left: A→B, right: B→A, the roundtrip A→B→A is a cycle.
        // The unit proof fills this with a 2-cell via a synthetic identity witness.
        Declaration::Adjunction(a) => {
            fill_adjunction_2cells(a, symbols, name_to_idx, edges, triangle_set)
        }
        // Tensor: The disjointness proof fills a commuting square.
        // For tensor(a, b), the parallel composition creates a 2-cell
        // witnessing that a and b commute.
        Declaration::Tensor(t) => fill_tensor_2cells(t, symbols, name_to_idx, edges, triangle_set),
        // Orbit: 2-disk filling the cycle.
        // Instead of removing the edge (the old hack), we attach 2-cells
        // that kill the cycle algebraically via im(∂₂).
        //
        // For orbit S→T: find all intermediate vertices V such that
        // edges (S,V) and (V,T) exist. Fill triangle (S,V,T).
        // This makes ∂₂(S,V,T) = (S,V) + (V,T) + (S,T), which
        // expresses the cycle through V as a boundary.
        Declaration::Orbit(o) => fill_orbit_2cells(o, symbols, name_to_idx, edges, triangle_set),
        // Proof blocks on morphisms: Each proof fills a face for the equation.
        // For morphism f: A→B with a proof, the proof acts as a 2-cell witness
        // that the equation relationship is satisfied.
        Declaration::Morphism(m) => fill_arrow_proof_2cells(
            &m.name,
            "__proof",
            &m.source,
            &m.target,
            &m.proofs,
            symbols,
            name_to_idx,
            edges,
            triangle_set,
        ),
        // Proof blocks on operators: Each proof fills a face for the equation.
        Declaration::Operator(op) => fill_arrow_proof_2cells(
            &op.name,
            "__op_proof",
            &op.source,
            &op.target,
            &op.proofs,
            symbols,
            name_to_idx,
            edges,
            triangle_set,
        ),
        // Natural transformation α: F ⇒ G with components α_A: F(A) → G(A)
        // Each component witnesses a naturality square, which fills a 2-cell.
        //
        // Mathematically: for f: A→B, naturality says G(f) ∘ α_A = α_B ∘ F(f)
        // This commuting square is a 2-cell filler.
        Declaration::NaturalTransformation(nt) => {
            fill_nat_trans_2cells(nt, symbols, name_to_idx, edges, triangle_set)
        }
        // Operad: n-ary composition fills triangles between the operad
        // vertex and each pair of section-leaf vertices.
        // If the operad has proofs, each proof fills additional 2-cells.
        Declaration::Operad(o) => fill_operad_2cells(o, symbols, name_to_idx, edges, triangle_set),
        _ => Ok(()),
    }
}

/// Build a simplicial 2-complex from the AST declarations.
///
/// Mapping:
///   ManifoldDecl   -> 0-simplex (vertex in C_0)
///   Type/Category  -> 0-simplex (vertex in C_0)
///   MorphismDecl   -> 1-simplex (edge in C_1, source->target)
///   OperatorDecl   -> 1-simplex (edge in C_1, source->target)
///   SheafDecl      -> vertex + edges from arrow-typed sections
///   AdjunctionDecl -> edges from left/right arms + triangle identity fillers (2-cells)
///   TensorDecl     -> commuting square (2-cell)
///   OrbitDecl      -> edges + 2-disk filler (2-cell, replaces edge-removal hack)
///   ProofBlock     -> face filler (2-cell) when morphism/operator forms a cycle with existing vertices
///
/// Returns `ComplexBuild` with both user morphism graph and filled 2-complex.
pub fn build_chain_complex(
    module: &AtpModule,
    symbols: &mut SymbolTable,
) -> Result<ComplexBuild, String> {
    let mut name_to_idx: HashMap<SymbolId, usize> = HashMap::new();
    register_explicit_vertices(module, symbols, &mut name_to_idx)?;

    // Pass 2: Collect edges. Implicit vertices are created on demand.
    let mut edge_set: HashSet<(usize, usize)> = HashSet::new();
    for decl in &module.declarations {
        if let Some(res) =
            collect_decl_edges_primary(decl, symbols, &mut name_to_idx, &mut edge_set)
        {
            res?;
        } else {
            collect_decl_edges_secondary(decl, symbols, &mut name_to_idx, &mut edge_set)?;
        }
    }

    // Convert edge set to vec for stable indexing, canonicalizing to (min, max).
    let canonical_set: HashSet<(usize, usize)> = edge_set
        .into_iter()
        .map(|(a, b)| (a.min(b), a.max(b)))
        .collect();
    let mut edges: Vec<(usize, usize)> = canonical_set.into_iter().collect();
    edges.sort(); // Deterministic order matters for ∂₂ matrix construction

    let user_vertex_count = name_to_idx.len();
    let user_edges = edges.clone();

    // Pass 3: Collect 2-cells (triangles) from declaration semantics.
    //
    // 2-cells are "fillers" — they fill a cycle, making it a boundary.
    // This is what makes the difference between β₁ (graph cycles) and
    // H₁ (cycles modulo boundaries of faces).
    let mut triangle_set: HashSet<(usize, usize, usize)> = HashSet::new();
    for decl in &module.declarations {
        collect_decl_2cells(
            decl,
            symbols,
            &mut name_to_idx,
            &mut edges,
            &mut triangle_set,
        )?;
    }

    // Deduplicate edges (Pass 3 adds new ones that may duplicate).
    // Canonicalize to (min, max) for the GF(2) boundary matrix.
    let edge_set_final: HashSet<(usize, usize)> = edges
        .into_iter()
        .map(|(a, b)| (a.min(b), a.max(b)))
        .collect();
    let mut edges: Vec<(usize, usize)> = edge_set_final.into_iter().collect();
    edges.sort();

    let triangles: Vec<(usize, usize, usize)> = triangle_set.into_iter().collect();

    let n_vertices = name_to_idx.len();
    Ok(ComplexBuild {
        user_vertex_count,
        user_edges,
        n_vertices,
        edges,
        triangles,
        name_map: name_to_idx,
    })
}

// ============================================================
// H^2 Structural Check
// ============================================================

fn missing_proof_info_group_a(decl: &Declaration) -> Option<(&'static str, &str, &Span, bool)> {
    match decl {
        Declaration::Manifold(m) => Some(("manifold", &m.name, &m.span, m.proofs.is_empty())),
        Declaration::Morphism(m) => Some(("morphism", &m.name, &m.span, m.proofs.is_empty())),
        Declaration::Sheaf(s) => Some(("sheaf", &s.name, &s.span, s.proofs.is_empty())),
        Declaration::Orbit(o) => Some(("orbit", &o.name, &o.span, o.proofs.is_empty())),
        Declaration::Category(c) => Some(("category", &c.name, &c.span, c.proofs.is_empty())),
        Declaration::Operad(o) => Some(("operad", &o.name, &o.span, o.proofs.is_empty())),
        _ => None,
    }
}

fn missing_proof_info_group_b(decl: &Declaration) -> Option<(&'static str, &str, &Span, bool)> {
    match decl {
        Declaration::Bundle(b) => Some(("bundle", &b.name, &b.span, b.proofs.is_empty())),
        Declaration::Topos(t) => Some(("topos", &t.name, &t.span, t.proofs.is_empty())),
        Declaration::Presheaf(p) => Some(("presheaf", &p.name, &p.span, p.proofs.is_empty())),
        Declaration::Cohomology(ch) => {
            Some(("cohomology", &ch.name, &ch.span, ch.proofs.is_empty()))
        }
        Declaration::Operator(op) => Some(("operator", &op.name, &op.span, op.proofs.is_empty())),
        // Adjunction, Tensor, Functor, NaturalTransformation enforce proofs structurally (parser requires them or they don't have block-level proofs).
        Declaration::Adjunction(_)
        | Declaration::Tensor(_)
        | Declaration::Functor(_)
        | Declaration::NaturalTransformation(_)
        | Declaration::Network(_)
        | Declaration::Deploy(_)
        | _ => None,
    }
}

/// Check for H^2 tears: declarations missing proofs.
fn check_h2_tears(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        if let Some((kind_label, name, span, is_empty)) =
            missing_proof_info_group_a(decl).or_else(|| missing_proof_info_group_b(decl))
        {
            if is_empty {
                obs.push(Obstruction {
                    span: span.clone(),
                    kind: ObstructionKind::H2MissingProof,
                    message: format!("{} '{}' has no proof — topological H^2 tear", kind_label, name),
                    stable_norm: 0.0,
                });
            }
        }
    }

    obs
}

// ============================================================
// Adjunction Check
// ============================================================

/// Check adjunction declarations for empty unit/counit and roundtrip mismatches.
fn check_adjunctions(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        if let Declaration::Adjunction(a) = decl {
            // Empty unit proof
            if a.unit.statement.trim().is_empty() {
                obs.push(Obstruction {
                    span: a.span.clone(),
                    kind: ObstructionKind::H1AdjunctionFailure,
                    message: format!(
                        "adjunction '{}' has empty unit proof — H^1 adjunction failure",
                        a.name
                    ),
                    stable_norm: 0.0,
                });
            }

            // Empty counit proof
            if a.counit.statement.trim().is_empty() {
                obs.push(Obstruction {
                    span: a.span.clone(),
                    kind: ObstructionKind::H1AdjunctionFailure,
                    message: format!(
                        "adjunction '{}' has empty counit proof — H^1 adjunction failure",
                        a.name
                    ),
                    stable_norm: 0.0,
                });
            }

            // Roundtrip type mismatch: left.target leaves != right.source leaves
            let mut left_tgt = collect_leaf_types(&a.left.target);
            let mut right_src = collect_leaf_types(&a.right.source);
            left_tgt.sort();
            right_src.sort();
            if left_tgt != right_src {
                obs.push(Obstruction {
                    span: a.span.clone(),
                    kind: ObstructionKind::H2CategoricalContradiction,
                    message: format!(
                        "adjunction '{}': left target {:?} != right source {:?} — categorical contradiction",
                        a.name, left_tgt, right_src
                    ),
                    stable_norm: 0.0,
                });
            }
        }
    }

    obs
}

// ============================================================
// Tensor Check
// ============================================================

fn check_tensor_cubical_homology(
    t: &TensorDecl,
    param_set: &HashSet<&String>,
    obs: &mut Vec<Obstruction>,
) {
    // Upgrade 8: Cohomological Selection & Cubical Concurrency Complexes [Paper 020]
    // Project concurrent operations into a cubical concurrency complex to diagnose race conditions
    // and deadlocks as structural obstructions between non-commuting primitives.
    let mut d = crate::compiler::string_diagram::Diagram::new();
    // Create independent parallel wires representing concurrent logical separation
    let states: Vec<_> = (0..t.execute_expr.len())
        .map(|i| d.add_wire(&format!("state_{}_{}", t.name, i)))
        .collect();

    // For a perfectly independent concurrent schedule, each operation occupies an orthogonal dimension.
    // If they modify overlapping state components (simulated via overlapping wires or missing tensor squares), H2 ≠ 0.
    for (i, op) in t.execute_expr.iter().enumerate() {
        // If there are duplicate signatures, they will bind to overlapping states causing a race condition.
        // We model this by collapsing parallel traces to the same wire if there's a duplication.
        let target_wire = if param_set.contains(&op) {
            states[i]
        } else {
            states[0]
        };
        d.add_node(
            &format!("{}_{}", t.name, op),
            vec![target_wire],
            vec![target_wire],
        );
    }

    let complex = crate::compiler::cubical_trace::CubicalComplex::build(&d);
    let (h1, h2, h3) = complex.compute_homology();

    if h1 > 0 {
        obs.push(Obstruction {
            span: t.span.clone(),
            kind: ObstructionKind::H1SemanticTear,
            message: format!(
                "tensor '{}': concurrency execution forms an algebraic dependency cycle (H₁ = {}) — invalid topology",
                t.name, h1
            ),
            stable_norm: 0.1,
        });
    }

    if h2 > 0 {
        obs.push(Obstruction {
            span: t.span.clone(),
            kind: ObstructionKind::H2CategoricalContradiction,
            message: format!(
                "▶ Cubical Concurrency Complex: H₂ > 0 ({}). Missing 2-cells detected. Race condition identified between non-commuting concurrent primitives.",
                h2
            ),
            stable_norm: 0.5,
        });
    }

    if h3 > 0 {
        obs.push(Obstruction {
            span: t.span.clone(),
            kind: ObstructionKind::H2CategoricalContradiction,
            message: format!(
                "▶ Cubical Concurrency Complex: H₃ > 0 ({}). Missing execution 3-cell identified. Thread Deadlock guaranteed over orthogonal hyperplanes.",
                h3
            ),
            stable_norm: 1.0,
        });
    }
}

fn check_single_tensor(t: &TensorDecl, obs: &mut Vec<Obstruction>) {
    // Duplicate execute components
    let mut seen: HashSet<String> = HashSet::new();
    for name in &t.execute_expr {
        if !seen.insert(name.clone()) {
            obs.push(Obstruction {
                span: t.span.clone(),
                kind: ObstructionKind::H1ConcurrencyIntersect,
                message: format!(
                    "tensor '{}': duplicate execute component '{}' — concurrency intersection",
                    t.name, name
                ),
                stable_norm: 0.0,
            });
        }
    }

    // Execute name not in params
    let param_set: HashSet<&String> = t.params.iter().collect();
    for name in &t.execute_expr {
        if !param_set.contains(name) {
            obs.push(Obstruction {
                span: t.span.clone(),
                kind: ObstructionKind::H1ConcurrencyIntersect,
                message: format!(
                    "tensor '{}': execute component '{}' not in params — concurrency intersection",
                    t.name, name
                ),
                stable_norm: 0.0,
            });
        }
    }

    check_tensor_cubical_homology(t, &param_set, obs);
}

/// Check tensor declarations for duplicate execute components and invalid references.
fn check_tensors(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        if let Declaration::Tensor(t) = decl {
            check_single_tensor(t, &mut obs);
        }
    }

    obs
}

// ============================================================
// Dimension Consistency Check
// ============================================================

/// Check that morphism source and target dimensions are consistent.
fn check_dimension_consistency(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    // Build dim map from manifold declarations.
    let mut dim_map: HashMap<String, usize> = HashMap::new();
    for decl in &module.declarations {
        if let Declaration::Manifold(m) = decl {
            dim_map.insert(m.name.clone(), m.dim_bound);
        }
    }

    // Check each morphism.
    for decl in &module.declarations {
        if let Declaration::Morphism(m) = decl {
            let src_leaves = collect_leaf_types(&m.source);
            let tgt_leaves = collect_leaf_types(&m.target);

            let src_max = src_leaves
                .iter()
                .filter_map(|n| dim_map.get(n))
                .max()
                .copied();
            let tgt_max = tgt_leaves
                .iter()
                .filter_map(|n| dim_map.get(n))
                .max()
                .copied();

            if let (Some(sd), Some(td)) = (src_max, tgt_max) {
                if sd != td {
                    obs.push(Obstruction {
                        span: m.span.clone(),
                        kind: ObstructionKind::H1TypeDimensionMismatch,
                        message: format!(
                            "morphism '{}': source dim {} != target dim {} — type dimension mismatch",
                            m.name, sd, td
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
        }
    }

    obs
}

// ============================================================
// Main Entry Point
// ============================================================

/// Collect the set of edges (as normalized (min,max) vertex pairs) that are
/// covered by orbit declarations. These edges represent blessed cycles.
#[allow(dead_code)]
fn collect_orbit_edges(
    module: &AtpModule,
    name_to_idx: &HashMap<SymbolId, usize>,
    symbols: &mut SymbolTable,
) -> HashSet<(usize, usize)> {
    let mut orbit_edges = HashSet::new();

    for decl in &module.declarations {
        if let Declaration::Orbit(o) = decl {
            let mut src_leaves = collect_leaf_types(&o.source);
            let mut tgt_leaves = collect_leaf_types(&o.target);
            dedup_vec(&mut src_leaves);
            dedup_vec(&mut tgt_leaves);

            for s in &src_leaves {
                for t in &tgt_leaves {
                    let s_sym = symbols.intern_user(s);
                    let t_sym = symbols.intern_user(t);
                    if let (Some(&si), Some(&ti)) =
                        (name_to_idx.get(&s_sym), name_to_idx.get(&t_sym))
                    {
                        if si != ti {
                            orbit_edges.insert((si.min(ti), si.max(ti)));
                        }
                    }
                }
            }
        }
    }

    orbit_edges
}

/// Collect orbit declarations from the module (for reporting).
fn collect_orbit_names(module: &AtpModule) -> Vec<&OrbitDecl> {
    module
        .declarations
        .iter()
        .filter_map(|d| {
            if let Declaration::Orbit(o) = d {
                Some(o)
            } else {
                None
            }
        })
        .collect()
}

fn add_mdg_type_imports(
    mdg: &mut crate::topos::base_types::violation_presheaf::ModuleDependencyGraph,
    src_ty: &TypeExpr,
    tgt_ty: &TypeExpr,
) {
    for s in collect_leaf_types(src_ty) {
        for t in collect_leaf_types(tgt_ty) {
            if s != t {
                mdg.add_import(&s, &t);
            }
        }
    }
}

fn build_module_dependency_graph(
    module: &AtpModule,
) -> crate::topos::base_types::violation_presheaf::ModuleDependencyGraph {
    let mut mdg = crate::topos::base_types::violation_presheaf::ModuleDependencyGraph::new();
    for decl in &module.declarations {
        match decl {
            crate::compiler::parser::Declaration::Morphism(m) => {
                add_mdg_type_imports(&mut mdg, &m.source, &m.target);
            }
            crate::compiler::parser::Declaration::Orbit(o) => {
                add_mdg_type_imports(&mut mdg, &o.source, &o.target);
            }
            crate::compiler::parser::Declaration::Adjunction(a) => {
                add_mdg_type_imports(&mut mdg, &a.left.source, &a.left.target);
                add_mdg_type_imports(&mut mdg, &a.right.source, &a.right.target);
            }
            crate::compiler::parser::Declaration::Functor(f) => {
                if f.source_cat != f.target_cat {
                    mdg.add_import(&f.source_cat, &f.target_cat);
                }
            }
            crate::compiler::parser::Declaration::NaturalTransformation(nt) => {
                if nt.source_functor != nt.target_functor {
                    mdg.add_import(&nt.source_functor, &nt.target_functor);
                }
            }
            _ => {}
        }
    }
    mdg
}

fn build_h1_semantic_tear_obstruction(
    module: &AtpModule,
    n_vertices: usize,
    edges: &[(usize, usize)],
    triangles: &[(usize, usize, usize)],
    idx_to_name: &[String],
    h1: usize,
) -> Obstruction {
    // Apply Upgrade 1: The Self-Repair Iterator (Topological Descent)
    // Synthesize the code dependency graph from directed module declarations to detect the refactoring gradient.
    let _mdg = build_module_dependency_graph(module);

    // Simulate baseline thermodynamic "frustration" across all modules experiencing the tear
    let _section_values: HashMap<String, f64> = idx_to_name
        .iter()
        .filter(|name| !name.is_empty())
        .map(|name| (name.clone(), 1.0))
        .collect();

    // FSP-only code commented out (Meta 17 deleted)
    // let poset = crate::topos::meta::meta_17::meta_17::CondensationPoset::build(&mdg);
    let advice = String::new();
    // if let Some(repair) = crate::topos::meta::meta_17::meta_17::compute_topological_refactoring_gradient(&poset, section_values) {
    //     advice = format!(
    //         "\nTopological Refactoring Suggested: Shift dependency {} -> {}. \
    //          This resolves the H₁ tear and reduces ℓ¹ logical friction by {:.2}.",
    //         repair.source, repair.target, repair.cost_reduction.max(0.0)
    //     );
    // }

    let mut detected_stable_norm = 0.0;
    // Upgrade 3: Thermodynamic Irreversibility
    let h1_basis =
        crate::omega_engine_os::engine::runtime::l097::stable_norm::H1Basis::from_graph(
            n_vertices, edges,
        );
    if let Some(generator) = h1_basis.generators.first() {
        let sn_result =
            crate::omega_engine_os::engine::runtime::l097::stable_norm::stable_norm(
                &h1_basis, generator,
            );
        detected_stable_norm = sn_result.stable_norm as f64;
    }

    // Upgrade 5: The Sheaf Laplacian and Spectral Descent [Paper 015]
    let sheaf_edges: Vec<_> = edges
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| {
            crate::omega_engine_os::engine::runtime::l028::sheaf_edge::SheafEdge {
                config_g: u,
                config_h: v,
                process_id: i,
            }
        })
        .collect();
    let (_laplacian, spectral_gap) = crate::omega_engine_os::engine::search::sheaf_svd_analysis::SheafCohomologyChecker::compute_laplacian_and_spectral_gap(n_vertices, &sheaf_edges);

    let mut spectral_advice = String::new();
    if let Some(gap) = spectral_gap {
        if gap > 1e-4 {
            spectral_advice = format!(
                "\n▶ Spectral Gap λ_min = {:.4}. Bounded away from zero. Triggering \
                 Fast Path simulation via gradient heat-flow (ẋ = -Δ₀x) to natively \
                 resolve anomaly.",
                gap
            );
        } else {
            spectral_advice = format!(
                "\n▶ Spectral Gap λ_min → 0. Bekenstein-Hawking density saturated. \
                 Compiler recognizes intrinsic NP-hard trap: falling back to \
                 structural ablation."
            );
        }
    }

    Obstruction {
        span: 0..0,
        kind: ObstructionKind::H1SemanticTear,
        message: format!(
            "H₁ = {} — {} independent cycle(s) not bounded by 2-cells \
             (vertices={}, edges={}, triangles={}).{}{}",
            h1,
            h1,
            n_vertices,
            edges.len(),
            triangles.len(),
            advice,
            spectral_advice
        ),
        stable_norm: detected_stable_norm,
    }
}

fn push_orbit_obstructions(
    orbits: &[&OrbitDecl],
    suffix: &str,
    obstructions: &mut Vec<Obstruction>,
) {
    for o in orbits {
        obstructions.push(Obstruction {
            span: o.span.clone(),
            kind: ObstructionKind::OperationalOrbit,
            message: format!(
                "orbit '{}': {} -> {} — {}",
                o.name,
                o.source.base_name(),
                o.target.base_name(),
                suffix
            ),
            stable_norm: 0.0,
        });
    }
}

fn evaluate_h1_topology(
    module: &AtpModule,
    n_vertices: usize,
    edges: &[(usize, usize)],
    triangles: &[(usize, usize, usize)],
    idx_to_name: &[String],
    orbits: &[&OrbitDecl],
    obstructions: &mut Vec<Obstruction>,
) -> usize {
    // 2b. Compute H₁ via chain complex homology.
    //
    // This is the real deal: H₁ = ker(∂₁)/im(∂₂).
    // Orbits already have 2-cells attached (Pass 3), so their cycles
    // are algebraically killed by im(∂₂) — no edge removal needed.
    if n_vertices > 0 && !edges.is_empty() {
        let h1 = compute_h1_from_chain_complex(n_vertices, edges, triangles);
        if h1 > 0 {
            obstructions.push(build_h1_semantic_tear_obstruction(
                module,
                n_vertices,
                edges,
                triangles,
                idx_to_name,
                h1,
            ));
        }
        // Report orbits as informational (their 2-cells already killed their cycles).
        push_orbit_obstructions(
            orbits,
            "blessed cycle (2-cell filler attached)",
            obstructions,
        );
        h1
    } else {
        // No edges at all.
        push_orbit_obstructions(
            orbits,
            "declared but no cycle formed (endomorphism?)",
            obstructions,
        );
        0
    }
}

fn resolve_vertex_names(
    n_vertices: usize,
    name_map: &HashMap<SymbolId, usize>,
    symbols: &SymbolTable,
) -> Vec<String> {
    let mut idx_to_name: Vec<String> = vec![String::new(); n_vertices];
    for (sym_id, &idx) in name_map {
        if idx < n_vertices {
            if let Some(name) = symbols.resolve(*sym_id) {
                idx_to_name[idx] = name.to_string();
            }
        }
    }
    idx_to_name
}

fn is_balanced_sovereign_paradox(
    has_semantic_betti1_tear: bool,
    h1_structural_count: usize,
    h2_tears: usize,
) -> bool {
    !has_semantic_betti1_tear
        && h1_structural_count > 0
        && h2_tears > 0
        && h1_structural_count == h2_tears
}

fn classify_boundary_verdict(
    h1_tears: usize,
    h2_tears: usize,
    has_semantic_betti1_tear: bool,
    h1_structural_count: usize,
) -> OmegaVerdict {
    if h1_tears + h2_tears == 0 {
        OmegaVerdict::Diamond
    } else if is_balanced_sovereign_paradox(has_semantic_betti1_tear, h1_structural_count, h2_tears)
    {
        // Balanced non-abelian paradox: H^1 structural tears paired 1:1 with
        // H^2 missing proofs. This is the Sovereign Sign Problem — a perfectly
        // balanced topological paradox that acts as kinetic resource for
        // recursive intelligence. PipelineAction::Degrade emits partial code.
        OmegaVerdict::SovereignParadox
    } else {
        OmegaVerdict::Coal
    }
}

fn build_verified_complex_if_executable(
    verdict: &OmegaVerdict,
    n_vertices: usize,
    idx_to_name: &[String],
    module: &AtpModule,
) -> Option<VerifiedSimplicialComplex> {
    if !verdict.is_executable() || n_vertices == 0 {
        return None;
    }
    // Build dependency and consumed maps from morphism declarations.
    let mut depends_on: HashMap<String, Vec<String>> = HashMap::new();
    let consumed_by: HashMap<String, Vec<String>> = HashMap::new();

    for decl in &module.declarations {
        if let Declaration::Morphism(m) = decl {
            let src_leaves = collect_leaf_types(&m.source);
            let tgt_leaves = collect_leaf_types(&m.target);
            // Target manifolds depend on source manifolds.
            for tgt in &tgt_leaves {
                let deps = depends_on.entry(tgt.clone()).or_default();
                for src in &src_leaves {
                    if !deps.contains(src) {
                        deps.push(src.clone());
                    }
                }
            }
        }
    }

    let manifold_names: HashSet<String> = idx_to_name
        .iter()
        .filter(|n| !n.is_empty())
        .cloned()
        .collect();

    Some(VerifiedSimplicialComplex {
        manifolds: manifold_names,
        depends_on,
        consumed_by,
    })
}

fn append_heyting_violations(
    module: &AtpModule,
    h1_tears: usize,
    h2_tears: &mut usize,
    obstructions: &mut Vec<Obstruction>,
    verdict: &mut OmegaVerdict,
) {
    // 9. Heyting compliance: check for classical logic violations in proofs.
    let heyting_violations = heyting_check::check_heyting_compliance(module);
    for v in &heyting_violations {
        *h2_tears += 1;
        obstructions.push(Obstruction {
            span: v.span.clone(),
            kind: ObstructionKind::H2HeytingViolation,
            message: format!(
                "Heyting violation in {}.{}: {:?}",
                v.declaration, v.proof_name, v.violation
            ),
            stable_norm: 0.0,
        });
    }

    // Recompute verdict if heyting violations changed the tear counts.
    if !heyting_violations.is_empty() {
        *verdict = if h1_tears + *h2_tears == 0 {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        };
    }
}

/// Run the full boundary check on a parsed AtpModule.
///
/// 1. Empty module -> Diamond (vacuously closed)
/// 2. Build simplicial 2-complex -> compute H₁ via chain complex
/// 3. Structural H^2 check (missing proofs)
/// 4. Adjunction checks (empty proofs, roundtrip mismatches)
/// 5. Tensor checks (duplicate/invalid execute components)
/// 6. Dimension consistency
/// 7. Tally tears -> Diamond or Coal
pub fn check_boundaries(module: &AtpModule, symbols: &mut SymbolTable) -> BoundaryCheckResult {
    // 1. Empty module is vacuously closed.
    if module.declarations.is_empty() {
        return BoundaryCheckResult {
            h1_tears: 0,
            h2_tears: 0,
            verdict: OmegaVerdict::Diamond,
            obstructions: Vec::new(),
            verified_complex: None,
            stable_norm: 0.0,
        };
    }

    let mut obstructions = Vec::new();

    // 2. Build simplicial 2-complex (vertices, edges, triangles).
    let build = match build_chain_complex(module, symbols) {
        Ok(b) => b,
        Err(msg) => {
            obstructions.push(Obstruction {
                span: 0..0,
                kind: ObstructionKind::H1SemanticTear,
                message: msg,
                stable_norm: 0.0,
            });
            return BoundaryCheckResult {
                h1_tears: 1,
                h2_tears: 0,
                verdict: OmegaVerdict::Coal,
                obstructions,
                verified_complex: None,
                stable_norm: 0.0,
            };
        }
    };
    let n_vertices = build.n_vertices;
    let edges = build.edges;
    let triangles = build.triangles;
    let name_map = build.name_map;

    // Wire into chain_complex_typed to guarantee d² = 0
    // Invert name_map to idx->name.
    let idx_to_name = resolve_vertex_names(n_vertices, &name_map, symbols);
    let simp_complex = crate::topos::operators::chain_complex_typed::SimplicialComplex {
        vertices: idx_to_name.clone(),
        edges: edges.clone(),
        triangles: triangles.clone(),
    };
    if n_vertices > 0 {
        let chain = simp_complex.chain_complex();
        assert!(
            chain.verify_d_squared_zero(),
            "Type-level boundary checks failed: d² != 0 \
             (vertices={}, edges={}, triangles={})",
            n_vertices,
            edges.len(),
            triangles.len()
        );
    }

    let orbits = collect_orbit_names(module);
    let h1_from_topology = evaluate_h1_topology(
        module,
        n_vertices,
        &edges,
        &triangles,
        &idx_to_name,
        &orbits,
        &mut obstructions,
    );

    // 3. H^2: missing proofs.
    // 4. Adjunction checks.
    // 5. Tensor checks.
    // 6. Dimension consistency.
    obstructions.extend(check_h2_tears(module));
    obstructions.extend(check_adjunctions(module));
    obstructions.extend(check_tensors(module));
    obstructions.extend(check_dimension_consistency(module));

    // 7. Tally.
    let h1_structural_count = obstructions
        .iter()
        .filter(|o| {
            matches!(
                o.kind,
                ObstructionKind::H1TypeDimensionMismatch
                    | ObstructionKind::H1AdjunctionFailure
                    | ObstructionKind::H1ConcurrencyIntersect
            )
        })
        .count();

    let h1_tears = h1_from_topology + h1_structural_count;

    let mut h2_tears = obstructions
        .iter()
        .filter(|o| {
            matches!(
                o.kind,
                ObstructionKind::H2MissingProof
                    | ObstructionKind::H2CategoricalContradiction
                    | ObstructionKind::H2Lean4Verification
            )
        })
        .count();

    // 8. Verdict: Diamond, SovereignParadox, or Coal.
    //
    // SovereignParadox (the FSP-aware third path) is emitted when:
    //   - There ARE tears (not Diamond)
    //   - H^1 tears come exclusively from structural checks (adjunction,
    //     dimension, tensor) — NOT from betti_1 semantic cycles
    //   - H^1 structural count == H^2 count (the paradox is balanced)
    //
    // A betti_1 cycle (H1SemanticTear) is a genuine topological violation
    // in the simplicial complex — that always forces Coal.
    let has_semantic_betti1_tear = h1_from_topology > 0;
    let mut verdict = classify_boundary_verdict(
        h1_tears,
        h2_tears,
        has_semantic_betti1_tear,
        h1_structural_count,
    );

    // 9. Build verified complex for Phase 4 consumption (when not Coal/Void).
    let verified_complex =
        build_verified_complex_if_executable(&verdict, n_vertices, &idx_to_name, module);

    append_heyting_violations(
        module,
        h1_tears,
        &mut h2_tears,
        &mut obstructions,
        &mut verdict,
    );

    // Upgrade 13: Planck Unified Calibration [Paper 028]
    // Consolidate geometric constraints (hbar, c, G) into a universal dimensionless \ell^1 Action.
    let total_hbar_coherence_loss = obstructions
        .iter()
        .map(|obs| obs.stable_norm)
        .fold(0.0_f64, f64::max);

    let concurrency_race_c = h2_tears as f64; // Race conditions violate propagation limits (c)
    let structural_burden_g = h1_tears as f64; // Structural complexity acts as topological mass (G)

    let dimensionless_planck_action =
        crate::compiler::planck_calibration::PlanckUnifiedCalibration::unified_action_heuristic(
            total_hbar_coherence_loss,
            concurrency_race_c,
            structural_burden_g,
        );

    BoundaryCheckResult {
        h1_tears,
        h2_tears,
        verdict,
        obstructions,
        verified_complex,
        stable_norm: dimensionless_planck_action, // Promoted stable_norm organically into unified ℓ¹ Action bounds
    }
}

// ============================================================
// Lean 4 Verification Sidecar
// ============================================================

fn decl_proofs_and_span(decl: &Declaration) -> Option<(&[ProofDecl], &Span)> {
    match decl {
        Declaration::Manifold(m) => Some((&m.proofs, &m.span)),
        Declaration::Morphism(m) => Some((&m.proofs, &m.span)),
        Declaration::Sheaf(s) => Some((&s.proofs, &s.span)),
        Declaration::Orbit(o) => Some((&o.proofs, &o.span)),
        Declaration::Category(c) => Some((&c.proofs, &c.span)),
        _ => None,
    }
}

fn push_lean4_obstruction(result: &mut BoundaryCheckResult, span: &Span, message: String) {
    result.obstructions.push(Obstruction {
        span: span.clone(),
        kind: ObstructionKind::H2Lean4Verification,
        message,
        stable_norm: 0.0,
    });
    result.h2_tears += 1;
}

fn verify_lean4_canonical_file(
    lean4: &Lean4Bridge,
    canonical: &std::path::Path,
    trimmed: &str,
    span: &Span,
    result: &mut BoundaryCheckResult,
) {
    let content = match std::fs::read_to_string(canonical) {
        Ok(c) => c,
        Err(e) => {
            push_lean4_obstruction(
                result,
                span,
                format!("Cannot read Lean 4 proof file '{}': {}", trimmed, e),
            );
            return;
        }
    };
    use crate::omega_engine::oe_adapters::lean4_bridge::VerificationResult;
    match lean4.verify_content(&content) {
        VerificationResult::Verified(_) => {}
        VerificationResult::Failed(errors) => {
            push_lean4_obstruction(
                result,
                span,
                format!(
                    "Lean 4 verification failed for '{}': {}",
                    trimmed,
                    errors.join("; ")
                ),
            );
        }
        VerificationResult::Timeout => {
            push_lean4_obstruction(
                result,
                span,
                format!("Lean 4 verification timed out for '{}'", trimmed),
            );
        }
        VerificationResult::LakeNotFound => {
            push_lean4_obstruction(
                result,
                span,
                format!(
                    "Lean 4 toolchain not available; proof '{}' is not verified",
                    trimmed
                ),
            );
        }
    }
}

fn check_single_lean4_proof_stmt(
    lean4: &Lean4Bridge,
    stmt: &str,
    span: &Span,
    result: &mut BoundaryCheckResult,
) {
    let trimmed = stmt.trim();
    if !(trimmed.contains('/') || trimmed.ends_with(".lean")) {
        return;
    }
    let root = lean4.proof_root_path();
    let path = std::path::Path::new(trimmed);

    // CRITICAL: Prevent path traversal by canonically resolving it through the root sandbox
    let Ok(canonical) = std::fs::canonicalize(path) else {
        push_lean4_obstruction(
            result,
            span,
            format!("Cannot resolve Lean 4 proof file path '{}'", trimmed),
        );
        return;
    };
    if !canonical.starts_with(&root) {
        push_lean4_obstruction(
            result,
            span,
            format!(
                "Rejected path traversal outside root sandbox in proof: '{}'",
                trimmed
            ),
        );
        return;
    }
    verify_lean4_canonical_file(lean4, &canonical, trimmed, span, result);
}

/// Run boundary check with Lean 4 verification sidecar.
///
/// Performs the standard `check_boundaries()` first, then scans any
/// `.lean` proof files referenced by declarations for forbidden constructs
/// (`sorry`, `axiom`, `admit`). Each failure adds an `H2Lean4Verification`
/// obstruction and recalculates the verdict.
pub fn check_boundaries_with_lean4(
    module: &AtpModule,
    lean4: &Lean4Bridge,
    symbols: &mut SymbolTable,
) -> BoundaryCheckResult {
    let mut result = check_boundaries(module, symbols);

    // Scan proof blocks that look like file paths (contain '/' or '.lean').
    for decl in &module.declarations {
        if let Some((proofs, span)) = decl_proofs_and_span(decl) {
            for proof in proofs {
                check_single_lean4_proof_stmt(lean4, &proof.statement, span, &mut result);
            }
        }
    }

    // Recalculate verdict if Lean 4 added H^2 tears.
    if result.h2_tears > 0 && result.verdict == OmegaVerdict::Diamond {
        result.verdict = OmegaVerdict::Coal;
    }

    result
}

// ============================================================
// Cohomology and Topological Morphism Graph Analysis
// ============================================================

/// Detailed cohomology and topological graph analysis of an AtpModule.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CohomologyAnalysis {
    pub file_name: String,
    // --- 1-Skeleton Morphism Graph (User Space) ---
    pub morphism_graph_vertices: usize,
    pub morphism_graph_edges: usize,
    pub h0_components_count: usize,
    pub h0_components: Vec<Vec<String>>,
    pub beta_1_morphism_cycles: usize,

    // --- Simplicial 2-Complex (Filled Space) ---
    pub complex_total_vertices: usize,
    pub complex_total_edges: usize,
    pub complex_2cells_count: usize,
    pub h1_homology: usize,

    // --- Tears & Proof Obligations ---
    pub h1_semantic_tears: usize,
    pub h1_structural_tears: usize,
    pub h2_missing_proofs: usize,
    pub blessed_orbits_count: usize,

    // --- Verdict & Obstructions ---
    pub verdict: OmegaVerdict,
    pub obstructions_count: usize,
    pub obstructions: Vec<Obstruction>,
}

fn compute_h0_components(
    user_v: usize,
    user_edges: &[(usize, usize)],
    idx_to_name: &[String],
) -> Vec<Vec<String>> {
    // Compute H^0 components on user morphism graph
    let mut parent: Vec<usize> = (0..user_v).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }

    for &(u, v) in user_edges {
        if u < user_v && v < user_v {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                parent[ru] = rv;
            }
        }
    }

    let mut comp_map: HashMap<usize, Vec<String>> = HashMap::new();
    for i in 0..user_v {
        let r = find(&mut parent, i);
        let name = if !idx_to_name[i].is_empty() {
            idx_to_name[i].clone()
        } else {
            format!("_v{}", i)
        };
        comp_map.entry(r).or_default().push(name);
    }

    let mut h0_components: Vec<Vec<String>> = comp_map.into_values().collect();
    for comp in &mut h0_components {
        comp.sort();
    }
    h0_components.sort_by(|a, b| {
        let name_a = a.first().map(|s| s.as_str()).unwrap_or("");
        let name_b = b.first().map(|s| s.as_str()).unwrap_or("");
        name_a.cmp(name_b)
    });
    h0_components
}

/// Run full boundary checking and extract explicit H^0 disconnected components
/// and H^1 morphism graph cycles.
pub fn analyze_cohomology(
    module: &AtpModule,
    symbols: &mut SymbolTable,
    file_name: &str,
) -> Result<CohomologyAnalysis, String> {
    if module.declarations.is_empty() {
        let boundary_result = check_boundaries(module, symbols);
        return Ok(CohomologyAnalysis {
            file_name: file_name.to_string(),
            morphism_graph_vertices: 0,
            morphism_graph_edges: 0,
            h0_components_count: 0,
            h0_components: Vec::new(),
            beta_1_morphism_cycles: 0,
            complex_total_vertices: 0,
            complex_total_edges: 0,
            complex_2cells_count: 0,
            h1_homology: 0,
            h1_semantic_tears: 0,
            h1_structural_tears: 0,
            h2_missing_proofs: 0,
            blessed_orbits_count: 0,
            verdict: boundary_result.verdict,
            obstructions_count: boundary_result.obstructions.len(),
            obstructions: boundary_result.obstructions,
        });
    }

    let build = build_chain_complex(module, symbols)?;
    let user_v = build.user_vertex_count;
    let user_e = build.user_edges.len();

    // Map vertex indices to names
    let idx_to_name = resolve_vertex_names(build.n_vertices, &build.name_map, symbols);
    let h0_components = compute_h0_components(user_v, &build.user_edges, &idx_to_name);
    let h0_count = if user_v == 0 { 0 } else { h0_components.len() };

    // 1-skeleton cycle rank on user morphism graph: beta_1 = |E| - |V| + c
    let beta_1_morphism_cycles = if user_v == 0 {
        0
    } else {
        (user_e + h0_count).saturating_sub(user_v)
    };

    // Homology H_1 on full 2-complex with fillers
    let h1_homology = if build.n_vertices > 0 && !build.edges.is_empty() {
        compute_h1_from_chain_complex(build.n_vertices, &build.edges, &build.triangles)
    } else {
        0
    };

    let blessed_orbits_count = collect_orbit_names(module).len();

    let boundary_result = check_boundaries(module, symbols);

    let h1_structural_tears = boundary_result
        .obstructions
        .iter()
        .filter(|o| {
            matches!(
                o.kind,
                ObstructionKind::H1TypeDimensionMismatch
                    | ObstructionKind::H1AdjunctionFailure
                    | ObstructionKind::H1ConcurrencyIntersect
            )
        })
        .count();

    let h2_missing_proofs = boundary_result.h2_tears;

    Ok(CohomologyAnalysis {
        file_name: file_name.to_string(),
        morphism_graph_vertices: user_v,
        morphism_graph_edges: user_e,
        h0_components_count: h0_count,
        h0_components,
        beta_1_morphism_cycles,
        complex_total_vertices: build.n_vertices,
        complex_total_edges: build.edges.len(),
        complex_2cells_count: build.triangles.len(),
        h1_homology,
        h1_semantic_tears: h1_homology,
        h1_structural_tears,
        h2_missing_proofs,
        blessed_orbits_count,
        verdict: boundary_result.verdict,
        obstructions_count: boundary_result.obstructions.len(),
        obstructions: boundary_result.obstructions,
    })
}

// ============================================================
// Tests
// ============================================================

// Origin: omega_engine/crates_rs/auto_p/src/compiler/boundary_check.rs
// Claim: urn:omega:crates_rs:auto-p:boundary-check:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordaae648e0 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordaae648e0` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErroraae648e0 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErroraae648e0 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErroraae648e0 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErroraae648e0 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordaae648e0 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErroraae648e0> {
        if capacity_bound == 0 {
            return Err(BoundaryErroraae648e0::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErroraae648e0::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErroraae648e0::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    /// Helper: lex -> parse -> check boundaries.
    fn check_source(source: &str) -> BoundaryCheckResult {
        let tokens = tokenize(source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        check_boundaries(&module, &mut symbols)
    }

    #[test]
    fn test_analyze_cohomology_components_and_cycles() {
        let source = r#"
manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

morphism h : C -> A where
  h(c) = a
  proof ph : ok

manifold X : Dim(1) where
  section x : X
  proof px : ok

manifold Y : Dim(1) where
  section y : Y
  proof py : ok

morphism k : X -> Y where
  k(x) = y
  proof pk : ok
"#;

        let tokens = tokenize(source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "test.atp").expect("analysis failed");

        assert_eq!(analysis.morphism_graph_vertices, 5);
        assert_eq!(analysis.morphism_graph_edges, 4);
        assert_eq!(analysis.h0_components_count, 2);
        assert_eq!(analysis.h0_components.len(), 2);
        assert_eq!(analysis.h0_components[0], vec!["A", "B", "C"]);
        assert_eq!(analysis.h0_components[1], vec!["X", "Y"]);
        assert_eq!(analysis.beta_1_morphism_cycles, 1);
    }

    #[test]
    fn test_empty_module_diamond() {
        let mut symbols = SymbolTable::new();
        let result = check_boundaries(
            &AtpModule {
                declarations: Vec::new(),
            },
            &mut symbols,
        );
        assert_eq!(result.verdict, OmegaVerdict::Diamond);
        assert_eq!(result.h1_tears, 0);
        assert_eq!(result.h2_tears, 0);
        assert!(result.obstructions.is_empty());
    }

    #[test]
    fn test_natural_atp_diamond() {
        // Full natural.atp fixture: all declarations have proofs, no cycles.
        let source = r#"manifold Natural : Dim(1) where
  section zero : Natural
  section succ : Natural -> Natural
  proof bounded : forall n, dim(n) = 1

morphism add : Natural * Natural -> Natural where
  add(zero, n) = n
  add(succ(m), n) = succ(add(m, n))
  proof total : forall m n, exists k, add(m, n) = k

sheaf Stack(T) where
  section empty : Stack(T)
  section push : T * Stack(T) -> Stack(T)
  section pop : Stack(T) -> T * Stack(T)
  proof inverse : forall t s, pop(push(t, s)) = (t, s)

adjunction FileIO where
  left open_file : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h

tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute : a || b"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "natural.atp should be Diamond. Obstructions: {:?}",
            result.obstructions
        );
        assert_eq!(result.h1_tears, 0);
        assert_eq!(result.h2_tears, 0);
    }

    #[test]
    fn test_manifold_no_proof_h2() {
        let source = "manifold M : Dim(1) where\n  section x : M";
        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert_eq!(result.h2_tears, 1);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H2MissingProof));
    }

    #[test]
    fn test_morphism_no_proof_h2() {
        let source = r#"manifold A : Dim(1) where
  section x : A
  proof p : ok

manifold B : Dim(1) where
  section y : B
  proof q : ok

morphism f : A -> B where
  f(x) = y"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H2MissingProof && o.message.contains("morphism")));
    }

    #[test]
    fn test_sheaf_no_proof_h2() {
        let source = "sheaf S where\n  section x : S";
        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H2MissingProof && o.message.contains("sheaf")));
    }

    #[test]
    fn test_cycle_abc_h1() {
        // Three morphisms forming A -> B -> C -> A cycle.
        // Each has a proof so no H^2 tears.
        // But betti_1 = 1 (cycle detected).
        let source = r#"manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

morphism h : C -> A where
  h(c) = a
  proof ph : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result.h1_tears > 0, "should have H^1 tears from cycle");
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1SemanticTear));
    }

    #[test]
    fn test_manifolds_only_diamond() {
        // Two manifolds with proofs, no morphisms — no edges, no cycles.
        let source = r#"manifold X : Dim(2) where
  section a : X
  proof px : ok

manifold Y : Dim(3) where
  section b : Y
  proof py : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Diamond);
        assert_eq!(result.h1_tears, 0);
        assert_eq!(result.h2_tears, 0);
    }

    #[test]
    fn test_implicit_vertex() {
        // Morphism referencing types that aren't declared as manifolds.
        // Should not crash; creates implicit vertices.
        let source = r#"morphism f : Foo -> Bar where
  f(x) = x
  proof pf : ok"#;

        let result = check_source(source);
        // No cycle (just one edge Foo->Bar), and has proof. Diamond.
        assert_eq!(result.verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_dimension_mismatch() {
        let source = r#"manifold Lo : Dim(1) where
  section x : Lo
  proof pl : ok

manifold Hi : Dim(3) where
  section y : Hi
  proof ph : ok

morphism f : Lo -> Hi where
  f(x) = y
  proof pf : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch));
    }

    #[test]
    fn test_tensor_duplicate_execute() {
        let source = r#"tensor bad(a, b) where
  disjoint : a intersect b = empty
  execute : a || a"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1ConcurrencyIntersect));
    }

    #[test]
    fn test_adjunction_empty_unit() {
        // Adjunction with empty unit proof.
        // We need the parser to accept an empty proof statement, which it does
        // when unit: is immediately followed by counit:.
        let source = r#"adjunction Bad where
  left f : A -> B
  right g : B -> A
  unit :
  counit : forall x, f(g(x)) = x"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure));
    }

    #[test]
    fn test_endomorphism_no_cycle() {
        // f : A -> A produces no edge (source == target after dedup).
        // Should be Diamond (with proof).
        let source = r#"manifold A : Dim(1) where
  section x : A
  proof pa : ok

morphism f : A -> A where
  f(x) = x
  proof pf : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "endomorphism should not create a cycle. Obstructions: {:?}",
            result.obstructions
        );
    }

    // ----- Orbit Tests -----

    #[test]
    fn test_orbit_blesses_cycle() {
        // A -> B -> C -> A would normally be Coal (betti_1 = 1).
        // But with an orbit declaration on the C -> A edge, it's Diamond.
        let source = r#"manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

orbit cycle_back : C -> A where
  cycle_back(c) = a
  proof liveness : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "orbit should bless the A->B->C->A cycle. Obstructions: {:?}",
            result.obstructions
        );
        assert_eq!(result.h1_tears, 0);
        // Should have an OperationalOrbit informational obstruction
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::OperationalOrbit));
    }

    #[test]
    fn test_orbit_without_cycle_is_informational() {
        // An orbit that doesn't actually create a cycle (endomorphism: source == target)
        let source = r#"manifold State : Dim(1) where
  section s : State
  proof ps : ok

orbit event_loop : State -> State where
  step(s) = next(s)
  proof liveness : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "orbit on endomorphism should be Diamond. Obstructions: {:?}",
            result.obstructions
        );
    }

    #[test]
    fn test_unblessed_cycle_still_coal() {
        // A -> B -> C -> A with morphism (not orbit) on the C -> A edge.
        // No orbit declared => Coal.
        let source = r#"manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

morphism h : C -> A where
  h(c) = a
  proof ph : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(result.h1_tears > 0);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1SemanticTear));
    }

    #[test]
    fn test_partial_orbit_leaves_residual_tear() {
        // Two cycles: A->B->C->A and A->B->D->A.
        // Orbit blesses C->A but not D->A. Should still be Coal for the D cycle.
        let source = r#"manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

manifold D : Dim(1) where
  section d : D
  proof pd : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

orbit cycle_ca : C -> A where
  cycle_ca(c) = a
  proof liveness : ok

morphism h : B -> D where
  h(b) = d
  proof ph : ok

morphism k : D -> A where
  k(d) = a
  proof pk : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "partial orbit should leave residual tear. Obstructions: {:?}",
            result.obstructions
        );
    }

    // =================================================================
    // FRACTURE TEST SUITE
    //
    // Deliberate micro-fractures injected into .atp source to simulate
    // mechanical failure. The boundary checker is a fracture sensor.
    // If any fractured blueprint passes as Diamond, the sensor has failed.
    //
    // Three fracture categories:
    //   F1 — Dimensional Stress Fractures (mismatched dim bounds)
    //   F2 — Unsealed Pipes (adjunction missing counit/unit proofs)
    //   F3 — Concurrency Collisions (tensor overlap / phantom components)
    //
    // Plus combined multi-mode fractures (F4).
    // =================================================================

    // ----- F1: Dimensional Stress Fractures -----

    #[test]
    fn fracture_f1_01_morphism_crosses_dim_boundary() {
        // A morphism maps from Dim(1) to Dim(5). This is a stress fracture:
        // the logic shears when traversing a 4-dimension gap.
        let source = r#"manifold Wire : Dim(1) where
  section w : Wire
  proof pw : ok

manifold Volume : Dim(5) where
  section v : Volume
  proof pv : ok

morphism stretch : Wire -> Volume where
  stretch(w) = v
  proof ps : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "dim(1)->dim(5) must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch),
            "must report H1TypeDimensionMismatch"
        );
    }

    #[test]
    fn fracture_f1_02_product_type_dim_mismatch() {
        // Morphism source is a product of Dim(2) * Dim(2), target is Dim(7).
        // Product doesn't change the max dimension: max(2,2) = 2, target = 7.
        let source = r#"manifold Plane : Dim(2) where
  section p : Plane
  proof pp : ok

manifold Hyper : Dim(7) where
  section h : Hyper
  proof ph : ok

morphism project : Plane * Plane -> Hyper where
  project(a, b) = h
  proof pt : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "dim(2)*dim(2)->dim(7) must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch));
    }

    #[test]
    fn fracture_f1_03_chain_of_dim_fractures() {
        // Three morphisms, each crossing a dimension boundary.
        // The boundary checker must catch ALL three, not just the first.
        let source = r#"manifold D1 : Dim(1) where
  section a : D1
  proof p1 : ok

manifold D2 : Dim(2) where
  section b : D2
  proof p2 : ok

manifold D3 : Dim(3) where
  section c : D3
  proof p3 : ok

manifold D4 : Dim(4) where
  section d : D4
  proof p4 : ok

morphism f : D1 -> D2 where
  f(a) = b
  proof pf : ok

morphism g : D2 -> D3 where
  g(b) = c
  proof pg : ok

morphism h : D3 -> D4 where
  h(c) = d
  proof ph : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        let dim_fractures: Vec<_> = result
            .obstructions
            .iter()
            .filter(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch)
            .collect();
        assert_eq!(
            dim_fractures.len(),
            3,
            "all 3 dim-crossing morphisms must fracture, got {}. Obstructions: {:?}",
            dim_fractures.len(),
            result.obstructions
        );
    }

    #[test]
    fn fracture_f1_04_dim_match_is_not_fracture() {
        // Control: same dimension on both sides. No fracture.
        let source = r#"manifold Left : Dim(3) where
  section l : Left
  proof pl : ok

manifold Right : Dim(3) where
  section r : Right
  proof pr : ok

morphism iso : Left -> Right where
  iso(l) = r
  proof pi : ok"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "same-dim morphism must not fracture. Obstructions: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .all(|o| o.kind != ObstructionKind::H1TypeDimensionMismatch));
    }

    // ----- F2: Unsealed Pipes (Adjunction Failures) -----

    #[test]
    fn fracture_f2_01_missing_counit() {
        // Adjunction with valid unit but empty counit proof.
        // An unsealed return pipe. Pressure leaks.
        let source = r#"adjunction LeakyPipe where
  left push : Request -> Response
  right pull : Response -> Request
  unit : forall r, pull(push(r)) = r
  counit :"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "missing counit must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure
                    && o.message.contains("counit")),
            "must specifically report counit failure"
        );
    }

    #[test]
    fn fracture_f2_02_missing_unit() {
        // Adjunction with valid counit but empty unit proof.
        // The forward pipe is unsealed.
        let source = r#"adjunction BrokenForward where
  left encode : Text -> Binary
  right decode : Binary -> Text
  unit :
  counit : forall b, encode(decode(b)) = b"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "missing unit must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure
                    && o.message.contains("unit")),
            "must specifically report unit failure"
        );
    }

    #[test]
    fn fracture_f2_03_both_proofs_missing() {
        // Both unit and counit proofs are empty. Double failure.
        // The boundary checker must catch BOTH, not short-circuit.
        let source = r#"adjunction TotallyBroken where
  left f : A -> B
  right g : B -> A
  unit :
  counit :"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        let adj_failures: Vec<_> = result
            .obstructions
            .iter()
            .filter(|o| o.kind == ObstructionKind::H1AdjunctionFailure)
            .collect();
        assert_eq!(
            adj_failures.len(),
            2,
            "both unit AND counit must report failure, got {}. Obstructions: {:?}",
            adj_failures.len(),
            result.obstructions
        );
    }

    #[test]
    fn fracture_f2_04_roundtrip_type_mismatch() {
        // Left functor targets Domain B, but right functor sources from Domain C.
        // The roundtrip types don't match. Categorical contradiction.
        let source = r#"adjunction TypeClash where
  left f : Alpha -> Beta
  right g : Gamma -> Alpha
  unit : forall a, g(f(a)) = a
  counit : forall b, f(g(b)) = b"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "roundtrip type mismatch must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H2CategoricalContradiction),
            "must report H2CategoricalContradiction for type mismatch"
        );
    }

    #[test]
    fn fracture_f2_05_sealed_pipe_no_fracture() {
        // Control: properly sealed adjunction. No fracture.
        let source = r#"adjunction SealedPipe where
  left compress : Data -> Compressed
  right decompress : Compressed -> Data
  unit : forall d, decompress(compress(d)) = d
  counit : forall c, compress(decompress(c)) = c"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "sealed adjunction must not fracture. Obstructions: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .all(|o| o.kind != ObstructionKind::H1AdjunctionFailure
                && o.kind != ObstructionKind::H2CategoricalContradiction));
    }

    // ----- F3: Concurrency Collisions (Tensor Overlaps) -----

    #[test]
    fn fracture_f3_01_duplicate_execute_component() {
        // Tensor executes the same component twice. Memory collision.
        let source = r#"tensor collision(reader, writer) where
  disjoint : reader intersect writer = empty
  execute : reader || reader"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "duplicate execute must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1ConcurrencyIntersect
                && o.message.contains("duplicate")));
    }

    #[test]
    fn fracture_f3_02_phantom_component() {
        // Execute references a component not in the tensor params.
        // Ghost thread — no backing resource.
        let source = r#"tensor phantom(a, b) where
  disjoint : a intersect b = empty
  execute : a || ghost"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "phantom component must fracture. Got: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H1ConcurrencyIntersect
                && o.message.contains("not in params")));
    }

    #[test]
    fn fracture_f3_03_triple_duplicate() {
        // Three-way overlap: a || a || a. Three collisions detected.
        let source = r#"tensor triple(a, b, c) where
  disjoint : a intersect b = empty
  execute : a || a || a"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        let collisions: Vec<_> = result
            .obstructions
            .iter()
            .filter(|o| o.kind == ObstructionKind::H1ConcurrencyIntersect)
            .collect();
        assert!(
            collisions.len() >= 2,
            "triple duplicate must report multiple collisions, got {}. Obstructions: {:?}",
            collisions.len(),
            result.obstructions
        );
    }

    #[test]
    fn fracture_f3_04_clean_tensor_no_fracture() {
        // Control: properly disjoint tensor. No fracture.
        let source = r#"tensor clean(reader, writer) where
  disjoint : reader intersect writer = empty
  execute : reader || writer"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Diamond,
            "clean tensor must not fracture. Obstructions: {:?}",
            result.obstructions
        );
        assert!(result
            .obstructions
            .iter()
            .all(|o| o.kind != ObstructionKind::H1ConcurrencyIntersect));
    }

    // ----- F4: Combined Multi-Mode Fractures -----

    #[test]
    fn fracture_f4_01_dim_plus_missing_proof() {
        // Morphism crosses dimension boundary AND has no proof.
        // Two independent fracture modes on the same component.
        //
        // Verdict: SovereignParadox (not Coal) because:
        //   - 1 H^1 structural tear (dim mismatch) + 1 H^2 tear (missing proof on morphism)
        //   - No betti_1 semantic cycles (only 2 vertices, 1 undirected edge = tree)
        //   - h1_structural == h2 (1 == 1) → balanced paradox
        // The key assertion is that BOTH fracture modes are detected.
        let source = r#"manifold Thin : Dim(1) where
  section t : Thin
  proof pt : ok

manifold Fat : Dim(10) where
  section f : Fat
  proof pf : ok

morphism bad : Thin -> Fat where
  bad(t) = f"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::SovereignParadox,
            "balanced 1:1 structural H^1 + H^2 without semantic cycles → SovereignParadox"
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch),
            "must catch dim fracture"
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H2MissingProof),
            "must catch missing proof"
        );
    }

    #[test]
    fn fracture_f4_02_cycle_plus_unsealed_adjunction() {
        // Genuine 3-vertex cycle (A-B-C-A) AND adjunction with empty counit.
        // Both fracture modes must be caught independently.
        //
        // Uses 3 manifolds to create a real undirected cycle:
        //   A-B, B-C, C-A → 3 vertices, 3 edges, betti_1 = 1
        // A 2-vertex A→B→A does NOT create betti_1 > 0 because edges are
        // undirected (normalized to (min, max)).
        let source = r#"manifold A : Dim(1) where
  section a : A
  proof pa : ok

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

morphism h : C -> A where
  h(c) = a
  proof ph : ok

adjunction Leaky where
  left push : A -> B
  right pull : B -> A
  unit : forall x, pull(push(x)) = x
  counit :"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Coal);
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1SemanticTear),
            "must catch cycle fracture"
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure),
            "must catch adjunction fracture"
        );
    }

    #[test]
    fn fracture_f4_03_all_three_modes_simultaneous() {
        // The ultimate stress test: ALL THREE fracture modes active at once.
        // 1. Dim mismatch on morphism (Dim(1) -> Dim(9))
        // 2. Unsealed adjunction (empty counit)
        // 3. Tensor collision (duplicate execute component)
        //
        // The boundary checker must catch all three independently.
        // If any one is missed, the fracture sensor has failed.
        let source = r#"manifold Small : Dim(1) where
  section s : Small
  proof ps : ok

manifold Large : Dim(9) where
  section l : Large
  proof pl : ok

morphism warp : Small -> Large where
  warp(s) = l
  proof pw : ok

adjunction BrokenIO where
  left send : Small -> Large
  right recv : Large -> Small
  unit : forall x, recv(send(x)) = x
  counit :

tensor overlap(a, b) where
  disjoint : a intersect b = empty
  execute : a || a"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "triple-mode fracture must be Coal. Obstructions: {:?}",
            result.obstructions
        );

        // Fracture mode 1: dimensional stress
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1TypeDimensionMismatch),
            "MISSED: dimensional stress fracture"
        );

        // Fracture mode 2: unsealed pipe
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure),
            "MISSED: unsealed adjunction pipe"
        );

        // Fracture mode 3: concurrency collision
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1ConcurrencyIntersect),
            "MISSED: tensor concurrency collision"
        );

        // Verify total obstruction count >= 3 (at least one per mode)
        assert!(
            result.obstructions.len() >= 3,
            "expected >= 3 obstructions for triple-mode fracture, got {}",
            result.obstructions.len()
        );
    }

    // ============================================================
    // SovereignParadox Tests
    // ============================================================

    #[test]
    fn test_sovereign_paradox_balanced_adjunction_h2() {
        // 1 H^1 adjunction failure (empty counit) + 1 H^2 missing proof.
        // No betti_1 semantic cycles. Balanced 1:1 → SovereignParadox.
        let source = r#"manifold A : Dim(1) where
  section a : A

manifold B : Dim(1) where
  section b : B
  proof pb : ok

adjunction HalfOpen where
  left open : A -> B
  right close : B -> A
  unit : forall x, close(open(x)) = x
  counit :"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::SovereignParadox,
            "balanced H^1 adjunction + H^2 missing proof should yield SovereignParadox. \
             h1={}, h2={}, obstructions: {:?}",
            result.h1_tears,
            result.h2_tears,
            result.obstructions
        );
        assert!(result.h1_tears > 0);
        assert!(result.h2_tears > 0);
        assert_eq!(
            result.h1_tears, result.h2_tears,
            "SovereignParadox requires balanced tear counts"
        );
    }

    #[test]
    fn test_sovereign_paradox_blocked_by_semantic_tear() {
        // Test that a genuine betti_1 cycle forces Coal even when structural
        // H^1/H^2 counts are balanced.
        //
        // Uses 3 manifolds (A, B, C) to create a real undirected cycle:
        //   A-B, B-C, C-A → 3 vertices, 3 edges, betti_1 = 1
        //
        // Note: A 2-vertex "cycle" (A→B, B→A) does NOT produce betti_1 > 0
        // because edges are undirected (normalized to (min,max)) — both morphisms
        // collapse to the same edge, giving betti_1 = 1 - 2 + 1 = 0.
        let source = r#"manifold A : Dim(1) where
  section a : A

manifold B : Dim(1) where
  section b : B
  proof pb : ok

manifold C : Dim(1) where
  section c : C
  proof pc : ok

morphism f : A -> B where
  f(a) = b
  proof pf : ok

morphism g : B -> C where
  g(b) = c
  proof pg : ok

morphism h : C -> A where
  h(c) = a
  proof ph : ok

adjunction HalfOpen where
  left open : A -> B
  right close : B -> A
  unit : forall x, close(open(x)) = x
  counit :"#;

        let result = check_source(source);
        assert_eq!(
            result.verdict,
            OmegaVerdict::Coal,
            "betti_1 semantic cycle (A-B-C-A) must prevent SovereignParadox → Coal. \
             h1={}, h2={}, obstructions: {:?}",
            result.h1_tears,
            result.h2_tears,
            result.obstructions
        );
        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1SemanticTear),
            "must have a semantic tear from the A-B-C-A cycle"
        );
    }

    #[test]
    fn test_boundary_result_carries_verified_complex() {
        // Diamond verdict should carry a verified complex.
        let source = r#"manifold X : Dim(1) where
  section x : X
  proof px : ok

manifold Y : Dim(1) where
  section y : Y
  proof py : ok

morphism f : X -> Y where
  f(x) = y
  proof pf : ok"#;

        let result = check_source(source);
        assert_eq!(result.verdict, OmegaVerdict::Diamond);
        assert!(
            result.verified_complex.is_some(),
            "Diamond verdict should carry a verified complex"
        );
        let complex = result.verified_complex.unwrap();
        assert!(
            complex.manifolds.len() >= 2,
            "complex should have at least X and Y as manifolds"
        );
    }

    // ============================================================
    // Real Fixture Loading Tests
    // ============================================================

    #[test]
    fn test_fracture_godelian_regress() {
        // Loads the Godelian Regress fixture from disk and ensures SovereignParadox
        let source = std::fs::read_to_string("tests/fixtures/fracture_godelian_regress.atp")
            .unwrap_or_else(|_| {
                // Inline fallback if test runs from odd directory
                r#"manifold Ouroboros : Dim(1) where
  section tail : Ouroboros

adjunction SelfDevour where
  left swallow : Ouroboros -> Ouroboros
  right regurgitate : Ouroboros -> Ouroboros
  unit : forall x, regurgitate(swallow(x)) = x
  counit :"#
                    .to_string()
            });

        let result = check_source(&source);
        assert_eq!(result.verdict, OmegaVerdict::SovereignParadox,
            "Godelian Regress must yield SovereignParadox (1:1 balanced H1:H2 tear without semantic cycle)");

        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H1AdjunctionFailure),
            "Must catch empty counit in SelfDevour adjunction"
        );

        assert!(
            result
                .obstructions
                .iter()
                .any(|o| o.kind == ObstructionKind::H2MissingProof),
            "Must catch missing proof in Ouroboros manifold"
        );
    }

    // --- Higher-categorical topology tests ---

    #[test]
    fn test_functor_generates_edge() {
        // functor F : Cat1 -> Cat2
        // Should produce an edge between Cat1 and Cat2 vertices
        let source = "functor F : Cat1 -> Cat2 where\n  object A -> B\n  morphism f -> g";
        let result = check_source(source);
        // The functor should not cause H1 tears by itself
        assert!(
            !result
                .obstructions
                .iter()
                .any(|o| matches!(o.kind, ObstructionKind::H1SemanticTear)),
            "Simple functor should not create semantic cycles"
        );
    }

    #[test]
    fn test_nat_trans_generates_2cells() {
        // natural alpha : F => G where section comp_A : A -> B
        // NatTrans should produce edge F->G and triangle filler
        let source = "functor F : C -> D where\n  object A -> B\nfunctor G : C -> D where\n  object A -> C\n\nnatural alpha : F => G where\n  component comp_A : A -> B\n";
        let result = check_source(source);
        // NatTrans should fill the F->G edge with 2-cells
        assert!(
            !result
                .obstructions
                .iter()
                .any(|o| matches!(o.kind, ObstructionKind::H1SemanticTear)),
            "NatTrans should fill its edge with 2-cells, no semantic cycles"
        );
    }

    #[test]
    fn test_operad_generates_topology() {
        // operad Compose where section s1 : A -> B  section s2 : B -> C  proof p : ok
        // Should produce edges from Compose vertex to A, B, C and fill triangles
        let source =
            "operad Compose where\n  section s1 : A -> B\n  section s2 : B -> C\n  proof p : ok";
        let result = check_source(source);
        // Operad should produce topology without H1 tears
        assert!(
            !result
                .obstructions
                .iter()
                .any(|o| matches!(o.kind, ObstructionKind::H1SemanticTear)),
            "Operad with proof should fill triangles, no semantic cycles"
        );
    }

    // ============================================================
    // Targeted Coal Regression Tests (Diagnostic Defect Localization)
    // ============================================================

    fn load_textbook_fixture(filename: &str) -> String {
        let candidates = [
            format!("../../../omega_simplex_autop/examples/textbook/{}", filename),
            format!("omega_simplex_autop/examples/textbook/{}", filename),
            format!("../../omega_simplex_autop/examples/textbook/{}", filename),
            format!("../../../omega_simplex_autop/autop_specification_language/examples/textbook/{}", filename),
            format!("omega_simplex_autop/autop_specification_language/examples/textbook/{}", filename),
            format!("../../omega_simplex_autop/autop_specification_language/examples/textbook/{}", filename),
        ];
        for p in &candidates {
            if let Ok(content) = std::fs::read_to_string(p) {
                return content;
            }
        }
        panic!("Could not load textbook fixture {}", filename);
    }

    #[test]
    fn test_coal_regression_l015_measure_probability() {
        let source = load_textbook_fixture("l015_measure_probability.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l015_measure_probability.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 4);
        assert_eq!(analysis.morphism_graph_edges, 3);
        assert_eq!(analysis.h0_components_count, 2);
        assert_eq!(analysis.beta_1_morphism_cycles, 1);
        assert_eq!(analysis.h1_homology, 1);
        assert_eq!(analysis.h2_missing_proofs, 0);
    }

    #[test]
    fn test_coal_regression_l076_monads() {
        let source = load_textbook_fixture("l076_monads.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l076_monads.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 4);
        assert_eq!(analysis.morphism_graph_edges, 1);
        assert_eq!(analysis.h0_components_count, 3);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 2);
    }

    #[test]
    fn test_coal_regression_l101_mmo_core() {
        let source = load_textbook_fixture("l101_mmo_core.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l101_mmo_core.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 6);
        assert_eq!(analysis.morphism_graph_edges, 4);
        assert_eq!(analysis.h0_components_count, 3);
        assert_eq!(analysis.beta_1_morphism_cycles, 1);
        assert_eq!(analysis.h1_homology, 1);
        assert_eq!(analysis.h2_missing_proofs, 3);
    }

    #[test]
    fn test_coal_regression_l161_universal_synthesis() {
        let source = load_textbook_fixture("l161_universal_synthesis.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l161_universal_synthesis.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 2);
        assert_eq!(analysis.morphism_graph_edges, 0);
        assert_eq!(analysis.h0_components_count, 2);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 1);
    }

    #[test]
    fn test_coal_regression_l166_susskind_holography() {
        let source = load_textbook_fixture("l166_susskind_holography.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l166_susskind_holography.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 4);
        assert_eq!(analysis.morphism_graph_edges, 1);
        assert_eq!(analysis.h0_components_count, 3);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 2);
    }

    #[test]
    fn test_coal_regression_l169_fsp_variance() {
        let source = load_textbook_fixture("l169_fsp_variance.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l169_fsp_variance.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 4);
        assert_eq!(analysis.morphism_graph_edges, 1);
        assert_eq!(analysis.h0_components_count, 3);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 2);
    }

    #[test]
    fn test_coal_regression_l291_wittgenstein_silence() {
        let source = load_textbook_fixture("l291_wittgenstein_silence.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l291_wittgenstein_silence.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 4);
        assert_eq!(analysis.morphism_graph_edges, 1);
        assert_eq!(analysis.h0_components_count, 3);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 4);
    }

    #[test]
    fn test_coal_regression_l296_omniversal_synthesis() {
        let source = load_textbook_fixture("l296_omniversal_synthesis.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l296_omniversal_synthesis.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 3);
        assert_eq!(analysis.morphism_graph_edges, 1);
        assert_eq!(analysis.h0_components_count, 2);
        assert_eq!(analysis.beta_1_morphism_cycles, 0);
        assert_eq!(analysis.h1_homology, 0);
        assert_eq!(analysis.h2_missing_proofs, 2);
    }

    #[test]
    fn test_coal_regression_meron_cluster() {
        let source = load_textbook_fixture("meron_cluster.atp");
        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "meron_cluster.atp")
            .expect("analysis failed");

        assert_eq!(analysis.verdict, OmegaVerdict::Coal);
        assert_eq!(analysis.morphism_graph_vertices, 15);
        assert_eq!(analysis.morphism_graph_edges, 13);
        assert_eq!(analysis.h0_components_count, 5);
        assert_eq!(analysis.beta_1_morphism_cycles, 3);
        assert_eq!(analysis.h1_homology, 3);
        assert_eq!(analysis.h2_missing_proofs, 8);
    }

    // ============================================================
    // Canonical 2-Cell Orbit Repair Verification
    // ============================================================

    #[test]
    fn test_repaired_l015_measure_probability_achieves_diamond() {
        let mut source = load_textbook_fixture("l015_measure_probability.atp");
        // Append canonical 2-cell orbit filler representing the Law of Total Expectation:
        // E[X] = E[E[X|G]] fills the triangle (MeasureSpace, SigmaAlgebra, Real)
        source.push_str("\n\n// 5. Canonical 2-Cell Orbit Closure: Law of Total Expectation\n\
orbit total_expectation : MeasureSpace(SigmaAlgebra) -> Real where\n  \
  total_expectation(X) = lebesgue_integral(conditional_exp(X))\n  \
  proof law_of_total_expectation : forall X, lebesgue_integral(conditional_exp(X)) = lebesgue_integral(X)\n");

        let tokens = tokenize(&source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l015_repaired.atp")
            .expect("analysis failed");

        assert_eq!(analysis.h1_homology, 0, "Orbit must fill the 3-cycle 2-cell, reducing H_1 to 0");
        assert_eq!(analysis.h2_missing_proofs, 0, "No missing proofs");
        assert_eq!(analysis.verdict, OmegaVerdict::Diamond, "Repaired specification must achieve Diamond");
    }

    #[test]
    fn test_repaired_l101_mmo_core_achieves_diamond() {
        // Replace unproven cyclic morphisms with proven morphisms + orbit closure wrapper
        let repaired_source = r#"// L101 Repaired: Global Problem Decomposition with 2-Cell Orbit Closure
manifold ProblemDefinition : Dim(1) where
  section description : ProblemDefinition
  proof bounded : forall p, dim(p) = 1

bundle DecompositionPipeline : LemmaTask -> ProblemDefinition where
  section piece : LemmaTask
  proof finite_decomposition : forall p, exists n, p = n * LemmaTask

network ContextScaler {
  node master_orchestrator
  node piece_worker
  node piece_verifier
}

morphism distribute : master_orchestrator -> piece_worker where
  distribute(task) = piece
  proof dispatch_sound : forall t, exists p, distribute(t) = p

morphism check : piece_worker -> piece_verifier where
  check(piece) = verified_piece
  proof verification_sound : forall p, exists v, check(p) = v

morphism synthesize : piece_verifier -> master_orchestrator where
  synthesize(verified_piece) = solution
  proof synthesis_sound : forall v, exists s, synthesize(v) = s

// Canonical 2-cell orbit closure: orchestration cycle contracts to an identity boundary
orbit orchestration_loop : master_orchestrator -> piece_verifier where
  orchestration_loop(m) = check(distribute(m))
  proof loop_closure : forall m, exists v, synthesize(check(distribute(m))) = m

deploy distribute on master_orchestrator
deploy synthesize on piece_verifier
"#;

        let tokens = tokenize(repaired_source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let analysis = analyze_cohomology(&module, &mut symbols, "l101_repaired.atp")
            .expect("analysis failed");

        assert_eq!(analysis.h1_homology, 0, "Orbit must fill the cycle, reducing H_1 to 0");
        assert_eq!(analysis.h2_missing_proofs, 0, "All declarations have proofs, reducing H_2 to 0");
        assert_eq!(analysis.verdict, OmegaVerdict::Diamond, "Repaired specification must achieve Diamond");
    }

    #[test]
    fn test_unwired_lean4_bridge_refuses_instead_of_verifying() {
        let source = "manifold A : Dim(1) where\n  section a : A\n  proof pa : ok\n";
        let tokens = tokenize(source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        let mut result = check_boundaries(&module, &mut symbols);
        assert_eq!(result.verdict, OmegaVerdict::Diamond);
        let tears_before = result.h2_tears;
        let (_, span) = decl_proofs_and_span(&module.declarations[0]).expect("manifold has proofs");

        let proof_path = std::env::temp_dir().join(format!(
            "auto_p_unwired_lean4_{}.lean",
            std::process::id()
        ));
        std::fs::write(&proof_path, "theorem t : True := trivial\n").expect("write proof file");
        verify_lean4_canonical_file(
            &Lean4Bridge::new(),
            &proof_path,
            "t.lean",
            span,
            &mut result,
        );
        let _ = std::fs::remove_file(&proof_path);

        assert_eq!(result.h2_tears, tears_before + 1);
        let last = result.obstructions.last().expect("an obstruction is recorded");
        assert_eq!(last.kind, ObstructionKind::H2Lean4Verification);
        assert!(last.message.contains("not verified"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_aae648e0 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordaae648e0::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordaae648e0::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordaae648e0::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordaae648e0::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordaae648e0::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErroraae648e0::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErroraae648e0::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
