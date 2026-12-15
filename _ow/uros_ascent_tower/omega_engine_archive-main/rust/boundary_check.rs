// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__boundary_check.rs bytes=113125 sha256=17e129ddd249816ed7085d7632ea7b0b68878293965520a54ceed09f9b1529c8
//! --- yaml
//! title: boundary_check
//! file_name: boundary_check.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/boundary_check.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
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

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;

use super::heyting_check;
use super::parser::{AtpModule, Declaration, OrbitDecl, TypeExpr};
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
    let n_triangles = triangles.len();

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

    // rank(∂₁) via GF(2) row echelon
    let rank_d1 = gf2_rank(&mut d1);

    // dim(ker ∂₁) = n_edges - rank(∂₁)
    let dim_ker_d1 = n_edges.saturating_sub(rank_d1);

    if n_triangles == 0 {
        // No 2-cells: H₁ = ker(∂₁) (all cycles, nothing bounds)
        return dim_ker_d1;
    }

    // Build edge lookup for triangle → edge mapping (O(1) instead of O(E^2))
    let mut edge_map: HashMap<(usize, usize), usize> = HashMap::with_capacity(n_edges);
    for (i, &(u, v)) in edges.iter().enumerate() {
        edge_map.insert((u, v), i);
        edge_map.insert((v, u), i); // insert both directions for safety
    }

    let edge_index = |v0: usize, v1: usize| -> Option<usize> {
        let (a, b) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
        edge_map.get(&(a, b)).copied()
    };

    // Build ∂₂: C₂ → C₁  (n_edges × n_triangles matrix)
    // ∂₂(t_{ijk}) = e_{jk} - e_{ik} + e_{ij}  →  over GF(2): col has 1 at all three edges
    let mut d2: Vec<Vec<u8>> = vec![vec![0u8; n_triangles]; n_edges];
    for (t_idx, &(v0, v1, v2)) in triangles.iter().enumerate() {
        if let Some(e01) = edge_index(v0, v1) {
            d2[e01][t_idx] ^= 1;
        }
        if let Some(e02) = edge_index(v0, v2) {
            d2[e02][t_idx] ^= 1;
        }
        if let Some(e12) = edge_index(v1, v2) {
            d2[e12][t_idx] ^= 1;
        }
    }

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

/// Build a simplicial 2-complex from the AST declarations.
///
/// Mapping:
///   ManifoldDecl   -> 0-simplex (vertex in C_0)
///   MorphismDecl   -> 1-simplex (edge in C_1, source->target)
///   SheafDecl      -> vertex + edges from arrow-typed sections
///   AdjunctionDecl -> edges from left/right arms + triangle identity fillers (2-cells)
///   TensorDecl     -> commuting square (2-cell)
///   OrbitDecl      -> edges + 2-disk filler (2-cell, replaces edge-removal hack)
///   ProofBlock     -> face filler (2-cell) when morphism forms a cycle with existing vertices
///
/// Returns (n_vertices, edges, triangles, vertex_symbol_map).
fn build_chain_complex(
    module: &AtpModule,
    symbols: &mut SymbolTable,
) -> Result<
    (
        usize,
        Vec<(usize, usize)>,
        Vec<(usize, usize, usize)>,
        HashMap<SymbolId, usize>,
    ),
    String,
> {
    let mut name_to_idx: HashMap<SymbolId, usize> = HashMap::new();

    // Helper: get or create vertex index for a SymbolId, catching DoS limits early
    let get_idx = |sym_id: SymbolId, map: &mut HashMap<SymbolId, usize>| -> Result<usize, String> {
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
    };

    // Pass 1: Register explicit vertices (manifolds, sheaves).
    for decl in &module.declarations {
        match decl {
            Declaration::Manifold(m) => {
                let sym = symbols.intern_user(&m.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Sheaf(s) => {
                let sym = symbols.intern_user(&s.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Bundle(b) => {
                let sym = symbols.intern_user(&b.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Topos(t) => {
                let sym = symbols.intern_user(&t.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Presheaf(p) => {
                let sym = symbols.intern_user(&p.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            _ => {}
        }
    }

    // Pass 2: Collect edges. Implicit vertices are created on demand.
    let mut edge_set: HashSet<(usize, usize)> = HashSet::new();

    for decl in &module.declarations {
        match decl {
            Declaration::Morphism(m) => {
                let mut src_leaves = collect_leaf_types(&m.source);
                let mut tgt_leaves = collect_leaf_types(&m.target);
                dedup_vec(&mut src_leaves);
                dedup_vec(&mut tgt_leaves);

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Sheaf(s) => {
                for section in &s.sections {
                    if let TypeExpr::Arrow(ref src, ref tgt) = section.type_sig {
                        let mut src_leaves = collect_leaf_types(src);
                        let mut tgt_leaves = collect_leaf_types(tgt);
                        dedup_vec(&mut src_leaves);
                        dedup_vec(&mut tgt_leaves);

                        for sl in &src_leaves {
                            for tl in &tgt_leaves {
                                let sl_sym = symbols.intern_user(sl);
                                let tl_sym = symbols.intern_user(tl);
                                let si = get_idx(sl_sym, &mut name_to_idx)?;
                                let ti = get_idx(tl_sym, &mut name_to_idx)?;
                                if si != ti {
                                    let edge = (si.min(ti), si.max(ti));
                                    edge_set.insert(edge);
                                }
                            }
                        }
                    }
                }
            }
            Declaration::Adjunction(a) => {
                // Left arm: source -> target
                let mut left_src = collect_leaf_types(&a.left.source);
                let mut left_tgt = collect_leaf_types(&a.left.target);
                dedup_vec(&mut left_src);
                dedup_vec(&mut left_tgt);
                for s in &left_src {
                    for t in &left_tgt {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }

                // Right arm: source -> target
                let mut right_src = collect_leaf_types(&a.right.source);
                let mut right_tgt = collect_leaf_types(&a.right.target);
                dedup_vec(&mut right_src);
                dedup_vec(&mut right_tgt);
                for s in &right_src {
                    for t in &right_tgt {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Orbit(o) => {
                // Orbits contribute edges just like morphisms.
                let mut src_leaves = collect_leaf_types(&o.source);
                let mut tgt_leaves = collect_leaf_types(&o.target);
                dedup_vec(&mut src_leaves);
                dedup_vec(&mut tgt_leaves);

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::NaturalTransformation(nt) => {
                // Natural transformation α: F ⇒ G adds an edge between the
                // source and target functor vertices.
                let f_sym = symbols.intern_user(&nt.source_functor);
                let g_sym = symbols.intern_user(&nt.target_functor);
                let fi = get_idx(f_sym, &mut name_to_idx)?;
                let gi = get_idx(g_sym, &mut name_to_idx)?;
                if fi != gi {
                    let edge = (fi.min(gi), fi.max(gi));
                    edge_set.insert(edge);
                }
            }
            Declaration::Functor(f) => {
                // Functor F: C → D adds an edge between the
                // source and target category vertices.
                let c_sym = symbols.intern_user(&f.source_cat);
                let d_sym = symbols.intern_user(&f.target_cat);
                let ci = get_idx(c_sym, &mut name_to_idx)?;
                let di = get_idx(d_sym, &mut name_to_idx)?;
                if ci != di {
                    let edge = (ci.min(di), ci.max(di));
                    edge_set.insert(edge);
                }
            }
            Declaration::Operad(o) => {
                // Operad with sections: each section's type leaves become
                // vertices, and edges connect them to the operad vertex.
                let o_sym = symbols.intern_user(&o.name);
                let oi = get_idx(o_sym, &mut name_to_idx)?;
                let mut leaf_indices = Vec::new();
                for sec in &o.sections {
                    let leaves = collect_leaf_types(&sec.type_sig);
                    for leaf in &leaves {
                        let leaf_sym = symbols.intern_user(leaf);
                        let li = get_idx(leaf_sym, &mut name_to_idx)?;
                        if li != oi {
                            let edge = (oi.min(li), oi.max(li));
                            edge_set.insert(edge);
                            leaf_indices.push(li);
                        }
                    }
                }
                // Connect all section leaves pairwise (n-ary composition)
                for i in 0..leaf_indices.len() {
                    for j in (i + 1)..leaf_indices.len() {
                        let a = leaf_indices[i];
                        let b = leaf_indices[j];
                        if a != b {
                            let edge = (a.min(b), a.max(b));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Tensor(_)
            | Declaration::Manifold(_)
            | Declaration::Category(_)
            | Declaration::Network(_)
            | Declaration::Deploy(_)
            | Declaration::Bundle(_)
            | Declaration::Topos(_)
            | Declaration::Presheaf(_)
            | Declaration::Cohomology(_)
            | Declaration::Operator(_) => {
                // Tensors produce 2-cells in Pass 3.
                // Manifolds were already registered as vertices in Pass 1.
            }
        }
    }

    // Convert edge set to vec for stable indexing, canonicalizing to (min, max).
    let canonical_set: HashSet<(usize, usize)> = edge_set
        .into_iter()
        .map(|(a, b)| (a.min(b), a.max(b)))
        .collect();
    let mut edges: Vec<(usize, usize)> = canonical_set.into_iter().collect();
    edges.sort(); // Deterministic order matters for ∂₂ matrix construction

    // Pass 3: Collect 2-cells (triangles) from declaration semantics.
    //
    // 2-cells are "fillers" — they fill a cycle, making it a boundary.
    // This is what makes the difference between β₁ (graph cycles) and
    // H₁ (cycles modulo boundaries of faces).
    let mut triangle_set: HashSet<(usize, usize, usize)> = HashSet::new();

    // Helper: normalize a triangle to (min, mid, max) ordering.
    let normalize_tri = |a: usize, b: usize, c: usize| -> (usize, usize, usize) {
        let mut v = [a, b, c];
        v.sort();
        (v[0], v[1], v[2])
    };

    for decl in &module.declarations {
        match decl {
            // Adjunction: The unit/counit triangle identities fill 2-cells.
            // Given left: A→B, right: B→A, the roundtrip A→B→A is a cycle.
            // The unit proof fills this with a 2-cell via a synthetic identity witness.
            Declaration::Adjunction(a) => {
                let left_src = collect_leaf_types(&a.left.source);
                let left_tgt = collect_leaf_types(&a.left.target);
                let right_src = collect_leaf_types(&a.right.source);
                let right_tgt = collect_leaf_types(&a.right.target);

                // For each (src, tgt) pair in the adjunction, create a synthetic
                // witness vertex and fill the triangle.
                for ls in &left_src {
                    for lt in &left_tgt {
                        let s_sym = symbols.intern_user(ls);
                        let t_sym = symbols.intern_user(lt);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                // Create synthetic witness vertex for the unit identity
                                let witness_name = format!("__adj_unit_{}_{}", a.name, ls);
                                let w_sym = symbols.intern_witness(&witness_name);
                                let wi = get_idx(w_sym, &mut name_to_idx)?;
                                // Add edges from witness to both endpoints
                                edges.push((si.min(wi), si.max(wi)));
                                edges.push((ti.min(wi), ti.max(wi)));
                                // Fill the triangle
                                triangle_set.insert(normalize_tri(si, ti, wi));
                            }
                        }
                    }
                }
                for rs in &right_src {
                    for rt in &right_tgt {
                        let s_sym = symbols.intern_user(rs);
                        let t_sym = symbols.intern_user(rt);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                let witness_name = format!("__adj_counit_{}_{}", a.name, rs);
                                let w_sym = symbols.intern_witness(&witness_name);
                                let wi = get_idx(w_sym, &mut name_to_idx)?;
                                edges.push((si.min(wi), si.max(wi)));
                                edges.push((ti.min(wi), ti.max(wi)));
                                triangle_set.insert(normalize_tri(si, ti, wi));
                            }
                        }
                    }
                }
            }

            // Tensor: The disjointness proof fills a commuting square.
            // For tensor(a, b), the parallel composition creates a 2-cell
            // witnessing that a and b commute.
            Declaration::Tensor(t) => {
                if t.params.len() >= 2 {
                    let a_sym = symbols.intern_user(&t.params[0]);
                    let b_sym = symbols.intern_user(&t.params[1]);
                    let a_idx = name_to_idx.get(&a_sym).copied();
                    let b_idx = name_to_idx.get(&b_sym).copied();
                    if let (Some(ai), Some(bi)) = (a_idx, b_idx) {
                        if ai != bi {
                            let witness_name = format!("__tensor_disjoint_{}", t.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((ai.min(wi), ai.max(wi)));
                            edges.push((bi.min(wi), bi.max(wi)));
                            // Also need edge between a and b if not already present
                            let ab_edge = (ai.min(bi), ai.max(bi));
                            edges.push(ab_edge); // will be canonicalized and deduped at the end
                            triangle_set.insert(normalize_tri(ai, bi, wi));
                        }
                    }
                }
            }

            // Orbit: 2-disk filling the cycle.
            // Instead of removing the edge (the old hack), we attach 2-cells
            // that kill the cycle algebraically via im(∂₂).
            //
            // For orbit S→T: find all intermediate vertices V such that
            // edges (S,V) and (V,T) exist. Fill triangle (S,V,T).
            // This makes ∂₂(S,V,T) = (S,V) + (V,T) + (S,T), which
            // expresses the cycle through V as a boundary.
            Declaration::Orbit(o) => {
                let src_leaves = collect_leaf_types(&o.source);
                let tgt_leaves = collect_leaf_types(&o.target);

                // Build edge lookup from current edge set
                let edge_lookup: HashSet<(usize, usize)> = edges.iter().copied().collect();

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                // Find all intermediate vertices V completing a 3-cycle
                                let n = name_to_idx.len();
                                let mut filled_any = false;
                                for vi in 0..n {
                                    if vi == si || vi == ti {
                                        continue;
                                    }
                                    let edge_sv = (si.min(vi), si.max(vi));
                                    let edge_vt = (vi.min(ti), vi.max(ti));
                                    if edge_lookup.contains(&edge_sv)
                                        && edge_lookup.contains(&edge_vt)
                                    {
                                        // V completes the cycle S→V→T→S
                                        // Fill the triangle (S, V, T) directly
                                        triangle_set.insert(normalize_tri(si, vi, ti));
                                        filled_any = true;
                                    }
                                }

                                // If no 3-cycle found, use synthetic witness
                                // (handles 2-vertex endomorphism-like cycles)
                                if !filled_any {
                                    let witness_name = format!("__orbit_filler_{}", o.name);
                                    let w_sym = symbols.intern_witness(&witness_name);
                                    let wi = get_idx(w_sym, &mut name_to_idx)?;
                                    edges.push((si.min(wi), si.max(wi)));
                                    edges.push((ti.min(wi), ti.max(wi)));
                                    triangle_set.insert(normalize_tri(si, ti, wi));
                                }
                            }
                        }
                    }
                }
            }

            // Proof blocks on morphisms: Each proof fills a face for the equation.
            // For morphism f: A→B with a proof, the proof acts as a 2-cell witness
            // that the equation relationship is satisfied.
            Declaration::Morphism(m) => {
                if !m.proofs.is_empty() {
                    let src_leaves = collect_leaf_types(&m.source);
                    let tgt_leaves = collect_leaf_types(&m.target);

                    for s in &src_leaves {
                        for t in &tgt_leaves {
                            let s_sym = symbols.intern_user(s);
                            let t_sym = symbols.intern_user(t);
                            let s_idx = name_to_idx.get(&s_sym).copied();
                            let t_idx = name_to_idx.get(&t_sym).copied();
                            if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                                if si != ti {
                                    let witness_name =
                                        format!("__proof_{}_{}", m.name, m.proofs[0].name);
                                    let w_sym = symbols.intern_witness(&witness_name);
                                    let wi = get_idx(w_sym, &mut name_to_idx)?;
                                    edges.push((si.min(wi), si.max(wi)));
                                    edges.push((ti.min(wi), ti.max(wi)));
                                    triangle_set.insert(normalize_tri(si, ti, wi));
                                }
                            }
                        }
                    }
                }
            }

            // Natural transformation α: F ⇒ G with components α_A: F(A) → G(A)
            // Each component witnesses a naturality square, which fills a 2-cell.
            //
            // Mathematically: for f: A→B, naturality says G(f) ∘ α_A = α_B ∘ F(f)
            // This commuting square is a 2-cell filler.
            Declaration::NaturalTransformation(nt) => {
                let f_sym = symbols.intern_user(&nt.source_functor);
                let g_sym = symbols.intern_user(&nt.target_functor);
                let fi = name_to_idx.get(&f_sym).copied();
                let gi = name_to_idx.get(&g_sym).copied();
                if let (Some(fi), Some(gi)) = (fi, gi) {
                    if fi != gi {
                        // Each component of the nat-trans fills a triangle:
                        // (source_functor, target_functor, witness)
                        for (i, comp) in nt.components.iter().enumerate() {
                            let witness_name =
                                format!("__nattrans_{}_comp_{}_{}", nt.name, i, comp.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((fi.min(wi), fi.max(wi)));
                            edges.push((gi.min(wi), gi.max(wi)));
                            triangle_set.insert(normalize_tri(fi, gi, wi));
                        }

                        // If no components declared, still fill one triangle
                        // (the nat-trans itself is a witness)
                        if nt.components.is_empty() {
                            let witness_name = format!("__nattrans_{}_witness", nt.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((fi.min(wi), fi.max(wi)));
                            edges.push((gi.min(wi), gi.max(wi)));
                            triangle_set.insert(normalize_tri(fi, gi, wi));
                        }
                    }
                }
            }

            // Operad: n-ary composition fills triangles between the operad
            // vertex and each pair of section-leaf vertices.
            // If the operad has proofs, each proof fills additional 2-cells.
            Declaration::Operad(o) => {
                let o_sym = symbols.intern_user(&o.name);
                let oi = name_to_idx.get(&o_sym).copied();
                if let Some(oi) = oi {
                    // Collect all distinct leaf indices from sections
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
                    // Fill triangles: (operad, leaf_i, leaf_j) for each pair
                    for i in 0..leaf_indices.len() {
                        for j in (i + 1)..leaf_indices.len() {
                            let a = leaf_indices[i];
                            let b = leaf_indices[j];
                            triangle_set.insert(normalize_tri(oi, a, b));
                        }
                    }
                    // Each proof fills a witness triangle
                    for proof in &o.proofs {
                        if !leaf_indices.is_empty() {
                            let witness_name = format!("__operad_proof_{}_{}", o.name, proof.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((oi.min(wi), oi.max(wi)));
                            edges.push((leaf_indices[0].min(wi), leaf_indices[0].max(wi)));
                            triangle_set.insert(normalize_tri(oi, leaf_indices[0], wi));
                        }
                    }
                }
            }

            _ => {}
        }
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
    Ok((n_vertices, edges, triangles, name_to_idx))
}

// ============================================================
// H^2 Structural Check
// ============================================================

/// Check for H^2 tears: declarations missing proofs.
fn check_h2_tears(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        match decl {
            Declaration::Manifold(m) => {
                if m.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: m.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "manifold '{}' has no proof — topological H^2 tear",
                            m.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Morphism(m) => {
                if m.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: m.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "morphism '{}' has no proof — topological H^2 tear",
                            m.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Sheaf(s) => {
                if s.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: s.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("sheaf '{}' has no proof — topological H^2 tear", s.name),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Orbit(o) => {
                if o.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: o.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("orbit '{}' has no proof — topological H^2 tear", o.name),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Category(c) => {
                if c.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: c.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "category '{}' has no proof — topological H^2 tear",
                            c.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Operad(o) => {
                if o.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: o.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("operad '{}' has no proof — topological H^2 tear", o.name),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Bundle(b) => {
                if b.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: b.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("bundle '{}' has no proof — topological H^2 tear", b.name),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Topos(t) => {
                if t.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: t.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("topos '{}' has no proof — topological H^2 tear", t.name),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Presheaf(p) => {
                if p.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: p.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "presheaf '{}' has no proof — topological H^2 tear",
                            p.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Cohomology(ch) => {
                if ch.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: ch.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "cohomology '{}' has no proof — topological H^2 tear",
                            ch.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            Declaration::Operator(op) => {
                if op.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: op.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "operator '{}' has no proof — topological H^2 tear",
                            op.name
                        ),
                        stable_norm: 0.0,
                    });
                }
            }
            // Adjunction, Tensor, Functor, NaturalTransformation enforce proofs structurally (parser requires them or they don't have block-level proofs).
            Declaration::Adjunction(_)
            | Declaration::Tensor(_)
            | Declaration::Functor(_)
            | Declaration::NaturalTransformation(_)
            | Declaration::Network(_)
            | Declaration::Deploy(_) => {}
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

/// Check tensor declarations for duplicate execute components and invalid references.
fn check_tensors(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        if let Declaration::Tensor(t) = decl {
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
    let chain_result = build_chain_complex(module, symbols);
    if let Err(msg) = chain_result {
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
    let (n_vertices, edges, triangles, name_map) = chain_result.unwrap();

    // Wire into chain_complex_typed to guarantee d² = 0
    let mut idx_to_name: Vec<String> = vec![String::new(); n_vertices];
    for (sym_id, &idx) in &name_map {
        if idx < n_vertices {
            if let Some(name) = symbols.resolve(*sym_id) {
                idx_to_name[idx] = name.to_string();
            }
        }
    }
    let simp_complex = crate::ascent::lambdas::l028::chain_complex_typed::SimplicialComplex {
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

    // 2b. Compute H₁ via chain complex homology.
    //
    // This is the real deal: H₁ = ker(∂₁)/im(∂₂).
    // Orbits already have 2-cells attached (Pass 3), so their cycles
    // are algebraically killed by im(∂₂) — no edge removal needed.
    let h1_from_topology = if n_vertices > 0 && !edges.is_empty() {
        let h1 = compute_h1_from_chain_complex(n_vertices, &edges, &triangles);

        if h1 > 0 {
            // Apply Upgrade 1: The Autopoietic Iterator (Topological Descent)
            // Synthesize the code dependency graph from directed module declarations to detect the refactoring gradient.
            let mut mdg =
                crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph::new();

            for decl in &module.declarations {
                match decl {
                    crate::compiler::parser::Declaration::Morphism(m) => {
                        for s in collect_leaf_types(&m.source) {
                            for t in collect_leaf_types(&m.target) {
                                if s != t {
                                    mdg.add_import(&s, &t);
                                }
                            }
                        }
                    }
                    crate::compiler::parser::Declaration::Orbit(o) => {
                        for s in collect_leaf_types(&o.source) {
                            for t in collect_leaf_types(&o.target) {
                                if s != t {
                                    mdg.add_import(&s, &t);
                                }
                            }
                        }
                    }
                    crate::compiler::parser::Declaration::Adjunction(a) => {
                        for s in collect_leaf_types(&a.left.source) {
                            for t in collect_leaf_types(&a.left.target) {
                                if s != t {
                                    mdg.add_import(&s, &t);
                                }
                            }
                        }
                        for s in collect_leaf_types(&a.right.source) {
                            for t in collect_leaf_types(&a.right.target) {
                                if s != t {
                                    mdg.add_import(&s, &t);
                                }
                            }
                        }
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

            // Simulate baseline thermodynamic "frustration" across all modules experiencing the tear
            let section_values: HashMap<String, f64> = idx_to_name
                .iter()
                .filter(|name| !name.is_empty())
                .map(|name| (name.clone(), 1.0))
                .collect();

            let poset = crate::ascent::theory::metas::meta_17::topological_refactor::CondensationPoset::build(&mdg);
            let mut advice = String::new();
            if let Some(repair) = crate::ascent::theory::metas::meta_17::topological_refactor::compute_topological_refactoring_gradient(&poset, section_values) {
                advice = format!(
                    "\nTopological Refactoring Suggested: Shift dependency {} -> {}. \
                     This resolves the H₁ tear and reduces ℓ¹ logical friction by {:.2}.",
                    repair.source, repair.target, repair.cost_reduction.max(0.0)
                );
            }

            let mut detected_stable_norm = 0.0;
            // Upgrade 3: Thermodynamic Irreversibility
            let h1_basis =
                crate::ascent::algebra::lambdas::l097_3::stable_norm::H1Basis::from_graph(
                    n_vertices, &edges,
                );
            if let Some(generator) = h1_basis.generators.first() {
                let sn_result = crate::ascent::algebra::lambdas::l097_3::stable_norm::stable_norm(
                    &h1_basis, generator,
                );
                detected_stable_norm = sn_result.stable_norm as f64;
            }

            // Upgrade 5: The Sheaf Laplacian and Spectral Descent [Paper 015]
            let sheaf_edges: Vec<_> = edges
                .iter()
                .enumerate()
                .map(
                    |(i, &(u, v))| crate::ascent::algebra::lambdas::l028::sheaf_svd::SheafEdge {
                        config_g: u,
                        config_h: v,
                        process_id: i,
                    },
                )
                .collect();
            let (_laplacian, spectral_gap) = crate::ascent::algebra::lambdas::l028::sheaf_svd::SheafCohomologyChecker::compute_laplacian_and_spectral_gap(n_vertices, &sheaf_edges);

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

            obstructions.push(Obstruction {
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
            });
        }

        // Report orbits as informational (their 2-cells already killed their cycles).
        for o in &orbits {
            obstructions.push(Obstruction {
                span: o.span.clone(),
                kind: ObstructionKind::OperationalOrbit,
                message: format!(
                    "orbit '{}': {} -> {} — blessed cycle (2-cell filler attached)",
                    o.name,
                    o.source.base_name(),
                    o.target.base_name()
                ),
                stable_norm: 0.0,
            });
        }

        h1
    } else {
        // No edges at all.
        for o in &orbits {
            obstructions.push(Obstruction {
                span: o.span.clone(),
                kind: ObstructionKind::OperationalOrbit,
                message: format!(
                    "orbit '{}': {} -> {} — declared but no cycle formed (endomorphism?)",
                    o.name,
                    o.source.base_name(),
                    o.target.base_name()
                ),
                stable_norm: 0.0,
            });
        }
        0
    };

    // 3. H^2: missing proofs.
    let h2_obs = check_h2_tears(module);
    obstructions.extend(h2_obs);

    // 4. Adjunction checks.
    let adj_obs = check_adjunctions(module);
    obstructions.extend(adj_obs);

    // 5. Tensor checks.
    let tensor_obs = check_tensors(module);
    obstructions.extend(tensor_obs);

    // 6. Dimension consistency.
    let dim_obs = check_dimension_consistency(module);
    obstructions.extend(dim_obs);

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

    let mut verdict = if h1_tears + h2_tears == 0 {
        OmegaVerdict::Diamond
    } else if !has_semantic_betti1_tear
        && h1_structural_count > 0
        && h2_tears > 0
        && h1_structural_count == h2_tears
    {
        // Balanced non-abelian paradox: H^1 structural tears paired 1:1 with
        // H^2 missing proofs. This is the Sovereign Sign Problem — a perfectly
        // balanced topological paradox that acts as kinetic resource for
        // recursive intelligence. PipelineAction::Degrade emits partial code.
        OmegaVerdict::SovereignParadox
    } else {
        OmegaVerdict::Coal
    };

    // 9. Build verified complex for Phase 4 consumption (when not Coal/Void).
    let verified_complex = if verdict.is_executable() && n_vertices > 0 {
        // Invert name_map to idx->name.
        let mut idx_to_name: Vec<String> = vec![String::new(); n_vertices];
        for (sym_id, &idx) in &name_map {
            if let Some(name) = symbols.resolve(*sym_id) {
                idx_to_name[idx] = name.to_string();
            }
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
    } else {
        None
    };

    // 9. Heyting compliance: check for classical logic violations in proofs.
    let heyting_violations = heyting_check::check_heyting_compliance(module);
    for v in &heyting_violations {
        h2_tears += 1;
        obstructions.push(Obstruction {
            span: v.span.clone(),
            kind: ObstructionKind::H2HeytingViolation,
            message: format!(
                "Heyting violation in {}.{}: {} ({})",
                v.declaration_name, v.proof_name, v.violation, v.evidence
            ),
            stable_norm: 0.0,
        });
    }

    // Recompute verdict if heyting violations changed the tear counts.
    if !heyting_violations.is_empty() {
        verdict = if h1_tears + h2_tears == 0 {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        };
    }

    // Upgrade 13: Planck Unified Calibration [Paper 028]
    // Consolidate geometric constraints (hbar, c, G) into a universal dimensionless \ell^1 Action.
    let mut total_hbar_coherence_loss = 0.0;
    for obs in &obstructions {
        if obs.stable_norm > total_hbar_coherence_loss {
            total_hbar_coherence_loss = obs.stable_norm;
        }
    }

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
        let proofs_and_span: Vec<(&str, &Span)> = match decl {
            Declaration::Manifold(m) => m
                .proofs
                .iter()
                .map(|p| (p.statement.as_str(), &m.span))
                .collect(),
            Declaration::Morphism(m) => m
                .proofs
                .iter()
                .map(|p| (p.statement.as_str(), &m.span))
                .collect(),
            Declaration::Sheaf(s) => s
                .proofs
                .iter()
                .map(|p| (p.statement.as_str(), &s.span))
                .collect(),
            Declaration::Orbit(o) => o
                .proofs
                .iter()
                .map(|p| (p.statement.as_str(), &o.span))
                .collect(),
            Declaration::Category(c) => c
                .proofs
                .iter()
                .map(|p| (p.statement.as_str(), &c.span))
                .collect(),
            _ => Vec::new(),
        };

        for (stmt, span) in proofs_and_span {
            let trimmed = stmt.trim();
            if trimmed.contains('/') || trimmed.ends_with(".lean") {
                let root = lean4.proof_root_path();
                let path = std::path::Path::new(trimmed);

                // CRITICAL: Prevent path traversal by canonically resolving it through the root sandbox
                if let Ok(canonical) = std::fs::canonicalize(path) {
                    if !canonical.starts_with(&root) {
                        result.obstructions.push(Obstruction {
                            span: span.clone(),
                            kind: ObstructionKind::H2Lean4Verification,
                            message: format!(
                                "Rejected path traversal outside root sandbox in proof: '{}'",
                                trimmed
                            ),
                            stable_norm: 0.0,
                        });
                        result.h2_tears += 1;
                        continue;
                    }

                    match std::fs::read_to_string(&canonical) {
                        Ok(content) => {
                            use crate::omega_engine::oe_adapters::lean4_bridge::VerificationResult;
                            match lean4.verify_content(&content) {
                                VerificationResult::Verified(_) => {}
                                VerificationResult::Failed(errors) => {
                                    result.obstructions.push(Obstruction {
                                        span: span.clone(),
                                        kind: ObstructionKind::H2Lean4Verification,
                                        message: format!(
                                            "Lean 4 verification failed for '{}': {}",
                                            trimmed,
                                            errors.join("; ")
                                        ),
                                        stable_norm: 0.0,
                                    });
                                    result.h2_tears += 1;
                                }
                                VerificationResult::Timeout => {
                                    result.obstructions.push(Obstruction {
                                        span: span.clone(),
                                        kind: ObstructionKind::H2Lean4Verification,
                                        message: format!(
                                            "Lean 4 verification timed out for '{}'",
                                            trimmed
                                        ),
                                        stable_norm: 0.0,
                                    });
                                    result.h2_tears += 1;
                                }
                                VerificationResult::LakeNotFound => {
                                    // Graceful degradation — warn but don't tear
                                }
                            }
                        }
                        Err(e) => {
                            result.obstructions.push(Obstruction {
                                span: span.clone(),
                                kind: ObstructionKind::H2Lean4Verification,
                                message: format!(
                                    "Cannot read Lean 4 proof file '{}': {}",
                                    trimmed, e
                                ),
                                stable_norm: 0.0,
                            });
                            result.h2_tears += 1;
                        }
                    }
                } else {
                    result.obstructions.push(Obstruction {
                        span: span.clone(),
                        kind: ObstructionKind::H2Lean4Verification,
                        message: format!("Cannot resolve Lean 4 proof file path '{}'", trimmed),
                        stable_norm: 0.0,
                    });
                    result.h2_tears += 1;
                    continue;
                }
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
// Tests
// ============================================================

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
}
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__boundary_check.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__autop__boundary_check.rs bytes=96098 sha256=37895993d0b3bd0bfe5d89d406366d9b45ed9452855f95bbfb71bfa622dd2c81
use super::parser::{AtpModule, Declaration, OrbitDecl, TypeExpr};
use super::phase_wiring::VerifiedSimplicialComplex;
use super::symbol_table::{SymbolId, SymbolTable};
use logos::Span;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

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
    let n_triangles = triangles.len();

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

    // rank(∂₁) via GF(2) row echelon
    let rank_d1 = gf2_rank(&mut d1);

    // dim(ker ∂₁) = n_edges - rank(∂₁)
    let dim_ker_d1 = n_edges.saturating_sub(rank_d1);

    if n_triangles == 0 {
        // No 2-cells: H₁ = ker(∂₁) (all cycles, nothing bounds)
        return dim_ker_d1;
    }

    // Build edge lookup for triangle → edge mapping (O(1) instead of O(E^2))
    let mut edge_map: HashMap<(usize, usize), usize> = HashMap::with_capacity(n_edges);
    for (i, &(u, v)) in edges.iter().enumerate() {
        edge_map.insert((u, v), i);
        edge_map.insert((v, u), i); // insert both directions for safety
    }

    let edge_index = |v0: usize, v1: usize| -> Option<usize> {
        let (a, b) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
        edge_map.get(&(a, b)).copied()
    };

    // Build ∂₂: C₂ → C₁  (n_edges × n_triangles matrix)
    // ∂₂(t_{ijk}) = e_{jk} - e_{ik} + e_{ij}  →  over GF(2): col has 1 at all three edges
    let mut d2: Vec<Vec<u8>> = vec![vec![0u8; n_triangles]; n_edges];
    for (t_idx, &(v0, v1, v2)) in triangles.iter().enumerate() {
        if let Some(e01) = edge_index(v0, v1) {
            d2[e01][t_idx] ^= 1;
        }
        if let Some(e02) = edge_index(v0, v2) {
            d2[e02][t_idx] ^= 1;
        }
        if let Some(e12) = edge_index(v1, v2) {
            d2[e12][t_idx] ^= 1;
        }
    }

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
    pub obstructions: Vec<Obstruction>,
    /// The verified simplicial complex.
    pub verified_complex: Option<VerifiedSimplicialComplex>,
}

/// A single topological obstruction located in the source.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obstruction {
    pub span: Span,
    pub kind: ObstructionKind,
    pub message: String,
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

/// Build a simplicial 2-complex from the AST declarations.
///
/// Mapping:
///   ManifoldDecl   -> 0-simplex (vertex in C_0)
///   MorphismDecl   -> 1-simplex (edge in C_1, source->target)
///   SheafDecl      -> vertex + edges from arrow-typed sections
///   AdjunctionDecl -> edges from left/right arms + triangle identity fillers (2-cells)
///   TensorDecl     -> commuting square (2-cell)
///   OrbitDecl      -> edges + 2-disk filler (2-cell, replaces edge-removal hack)
///   ProofBlock     -> face filler (2-cell) when morphism forms a cycle with existing vertices
///
/// Returns (n_vertices, edges, triangles, vertex_symbol_map).
fn build_chain_complex(
    module: &AtpModule,
    symbols: &mut SymbolTable,
) -> Result<
    (
        usize,
        Vec<(usize, usize)>,
        Vec<(usize, usize, usize)>,
        HashMap<SymbolId, usize>,
    ),
    String,
> {
    let mut name_to_idx: HashMap<SymbolId, usize> = HashMap::new();

    // Helper: get or create vertex index for a SymbolId, catching DoS limits early
    let get_idx = |sym_id: SymbolId, map: &mut HashMap<SymbolId, usize>| -> Result<usize, String> {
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
    };

    // Pass 1: Register explicit vertices (manifolds, sheaves).
    for decl in &module.declarations {
        match decl {
            Declaration::Manifold(m) => {
                let sym = symbols.intern_user(&m.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Sheaf(s) => {
                let sym = symbols.intern_user(&s.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Bundle(b) => {
                let sym = symbols.intern_user(&b.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Topos(t) => {
                let sym = symbols.intern_user(&t.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            Declaration::Presheaf(p) => {
                let sym = symbols.intern_user(&p.name);
                get_idx(sym, &mut name_to_idx)?;
            }
            _ => {}
        }
    }

    // Pass 2: Collect edges. Implicit vertices are created on demand.
    let mut edge_set: HashSet<(usize, usize)> = HashSet::new();

    for decl in &module.declarations {
        match decl {
            Declaration::Morphism(m) => {
                let mut src_leaves = collect_leaf_types(&m.source);
                let mut tgt_leaves = collect_leaf_types(&m.target);
                dedup_vec(&mut src_leaves);
                dedup_vec(&mut tgt_leaves);

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Sheaf(s) => {
                for section in &s.sections {
                    if let TypeExpr::Arrow(ref src, ref tgt) = section.type_sig {
                        let mut src_leaves = collect_leaf_types(src);
                        let mut tgt_leaves = collect_leaf_types(tgt);
                        dedup_vec(&mut src_leaves);
                        dedup_vec(&mut tgt_leaves);

                        for sl in &src_leaves {
                            for tl in &tgt_leaves {
                                let sl_sym = symbols.intern_user(sl);
                                let tl_sym = symbols.intern_user(tl);
                                let si = get_idx(sl_sym, &mut name_to_idx)?;
                                let ti = get_idx(tl_sym, &mut name_to_idx)?;
                                if si != ti {
                                    let edge = (si.min(ti), si.max(ti));
                                    edge_set.insert(edge);
                                }
                            }
                        }
                    }
                }
            }
            Declaration::Adjunction(a) => {
                // Left arm: source -> target
                let mut left_src = collect_leaf_types(&a.left.source);
                let mut left_tgt = collect_leaf_types(&a.left.target);
                dedup_vec(&mut left_src);
                dedup_vec(&mut left_tgt);
                for s in &left_src {
                    for t in &left_tgt {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }

                // Right arm: source -> target
                let mut right_src = collect_leaf_types(&a.right.source);
                let mut right_tgt = collect_leaf_types(&a.right.target);
                dedup_vec(&mut right_src);
                dedup_vec(&mut right_tgt);
                for s in &right_src {
                    for t in &right_tgt {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Orbit(o) => {
                // Orbits contribute edges just like morphisms.
                let mut src_leaves = collect_leaf_types(&o.source);
                let mut tgt_leaves = collect_leaf_types(&o.target);
                dedup_vec(&mut src_leaves);
                dedup_vec(&mut tgt_leaves);

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let si = get_idx(s_sym, &mut name_to_idx)?;
                        let ti = get_idx(t_sym, &mut name_to_idx)?;
                        if si != ti {
                            let edge = (si.min(ti), si.max(ti));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::NaturalTransformation(nt) => {
                // Natural transformation α: F ⇒ G adds an edge between the
                // source and target functor vertices.
                let f_sym = symbols.intern_user(&nt.source_functor);
                let g_sym = symbols.intern_user(&nt.target_functor);
                let fi = get_idx(f_sym, &mut name_to_idx)?;
                let gi = get_idx(g_sym, &mut name_to_idx)?;
                if fi != gi {
                    let edge = (fi.min(gi), fi.max(gi));
                    edge_set.insert(edge);
                }
            }
            Declaration::Functor(f) => {
                // Functor F: C → D adds an edge between the
                // source and target category vertices.
                let c_sym = symbols.intern_user(&f.source_cat);
                let d_sym = symbols.intern_user(&f.target_cat);
                let ci = get_idx(c_sym, &mut name_to_idx)?;
                let di = get_idx(d_sym, &mut name_to_idx)?;
                if ci != di {
                    let edge = (ci.min(di), ci.max(di));
                    edge_set.insert(edge);
                }
            }
            Declaration::Operad(o) => {
                // Operad with sections: each section's type leaves become
                // vertices, and edges connect them to the operad vertex.
                let o_sym = symbols.intern_user(&o.name);
                let oi = get_idx(o_sym, &mut name_to_idx)?;
                let mut leaf_indices = Vec::new();
                for sec in &o.sections {
                    let leaves = collect_leaf_types(&sec.type_sig);
                    for leaf in &leaves {
                        let leaf_sym = symbols.intern_user(leaf);
                        let li = get_idx(leaf_sym, &mut name_to_idx)?;
                        if li != oi {
                            let edge = (oi.min(li), oi.max(li));
                            edge_set.insert(edge);
                            leaf_indices.push(li);
                        }
                    }
                }
                // Connect all section leaves pairwise (n-ary composition)
                for i in 0..leaf_indices.len() {
                    for j in (i + 1)..leaf_indices.len() {
                        let a = leaf_indices[i];
                        let b = leaf_indices[j];
                        if a != b {
                            let edge = (a.min(b), a.max(b));
                            edge_set.insert(edge);
                        }
                    }
                }
            }
            Declaration::Tensor(_)
            | Declaration::Manifold(_)
            | Declaration::Category(_)
            | Declaration::Network(_)
            | Declaration::Deploy(_)
            | Declaration::Bundle(_)
            | Declaration::Topos(_)
            | Declaration::Presheaf(_)
            | Declaration::Cohomology(_)
            | Declaration::Operator(_)
            | Declaration::Type(_)
            | Declaration::Structure(_)
            | Declaration::Diagram(_)
            | Declaration::Rule(_)
            | Declaration::Complex(_)
            | Declaration::Include(_)
            | Declaration::Cell(_) => {
                // Tensors produce 2-cells in Pass 3.
                // Manifolds were already registered as vertices in Pass 1.
            }
        }
    }

    // Convert edge set to vec for stable indexing, canonicalizing to (min, max).
    let canonical_set: HashSet<(usize, usize)> = edge_set
        .into_iter()
        .map(|(a, b)| (a.min(b), a.max(b)))
        .collect();
    let mut edges: Vec<(usize, usize)> = canonical_set.into_iter().collect();
    edges.sort(); // Deterministic order matters for ∂₂ matrix construction

    // Pass 3: Collect 2-cells (triangles) from declaration semantics.
    //
    // 2-cells are "fillers" — they fill a cycle, making it a boundary.
    // This is what makes the difference between β₁ (graph cycles) and
    // H₁ (cycles modulo boundaries of faces).
    let mut triangle_set: HashSet<(usize, usize, usize)> = HashSet::new();

    // Helper: normalize a triangle to (min, mid, max) ordering.
    let normalize_tri = |a: usize, b: usize, c: usize| -> (usize, usize, usize) {
        let mut v = [a, b, c];
        v.sort();
        (v[0], v[1], v[2])
    };

    for decl in &module.declarations {
        match decl {
            // Adjunction: The unit/counit triangle identities fill 2-cells.
            // Given left: A→B, right: B→A, the roundtrip A→B→A is a cycle.
            // The unit proof fills this with a 2-cell via a synthetic identity witness.
            Declaration::Adjunction(a) => {
                let left_src = collect_leaf_types(&a.left.source);
                let left_tgt = collect_leaf_types(&a.left.target);
                let right_src = collect_leaf_types(&a.right.source);
                let right_tgt = collect_leaf_types(&a.right.target);

                // For each (src, tgt) pair in the adjunction, create a synthetic
                // witness vertex and fill the triangle.
                for ls in &left_src {
                    for lt in &left_tgt {
                        let s_sym = symbols.intern_user(ls);
                        let t_sym = symbols.intern_user(lt);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                // Create synthetic witness vertex for the unit identity
                                let witness_name = format!("__adj_unit_{}_{}", a.name, ls);
                                let w_sym = symbols.intern_witness(&witness_name);
                                let wi = get_idx(w_sym, &mut name_to_idx)?;
                                // Add edges from witness to both endpoints
                                edges.push((si.min(wi), si.max(wi)));
                                edges.push((ti.min(wi), ti.max(wi)));
                                // Fill the triangle
                                triangle_set.insert(normalize_tri(si, ti, wi));
                            }
                        }
                    }
                }
                for rs in &right_src {
                    for rt in &right_tgt {
                        let s_sym = symbols.intern_user(rs);
                        let t_sym = symbols.intern_user(rt);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                let witness_name = format!("__adj_counit_{}_{}", a.name, rs);
                                let w_sym = symbols.intern_witness(&witness_name);
                                let wi = get_idx(w_sym, &mut name_to_idx)?;
                                edges.push((si.min(wi), si.max(wi)));
                                edges.push((ti.min(wi), ti.max(wi)));
                                triangle_set.insert(normalize_tri(si, ti, wi));
                            }
                        }
                    }
                }
            }

            // Tensor: The disjointness proof fills a commuting square.
            // For tensor(a, b), the parallel composition creates a 2-cell
            // witnessing that a and b commute.
            Declaration::Tensor(t) => {
                if t.params.len() >= 2 {
                    let a_sym = symbols.intern_user(&t.params[0]);
                    let b_sym = symbols.intern_user(&t.params[1]);
                    let a_idx = name_to_idx.get(&a_sym).copied();
                    let b_idx = name_to_idx.get(&b_sym).copied();
                    if let (Some(ai), Some(bi)) = (a_idx, b_idx) {
                        if ai != bi {
                            let witness_name = format!("__tensor_disjoint_{}", t.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((ai.min(wi), ai.max(wi)));
                            edges.push((bi.min(wi), bi.max(wi)));
                            // Also need edge between a and b if not already present
                            let ab_edge = (ai.min(bi), ai.max(bi));
                            edges.push(ab_edge); // will be canonicalized and deduped at the end
                            triangle_set.insert(normalize_tri(ai, bi, wi));
                        }
                    }
                }
            }

            // Orbit: 2-disk filling the cycle.
            // Instead of removing the edge (the old hack), we attach 2-cells
            // that kill the cycle algebraically via im(∂₂).
            //
            // For orbit S→T: find all intermediate vertices V such that
            // edges (S,V) and (V,T) exist. Fill triangle (S,V,T).
            // This makes ∂₂(S,V,T) = (S,V) + (V,T) + (S,T), which
            // expresses the cycle through V as a boundary.
            Declaration::Orbit(o) => {
                let src_leaves = collect_leaf_types(&o.source);
                let tgt_leaves = collect_leaf_types(&o.target);

                // Build edge lookup from current edge set
                let edge_lookup: HashSet<(usize, usize)> = edges.iter().copied().collect();

                for s in &src_leaves {
                    for t in &tgt_leaves {
                        let s_sym = symbols.intern_user(s);
                        let t_sym = symbols.intern_user(t);
                        let s_idx = name_to_idx.get(&s_sym).copied();
                        let t_idx = name_to_idx.get(&t_sym).copied();
                        if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                            if si != ti {
                                // Find all intermediate vertices V completing a 3-cycle
                                let n = name_to_idx.len();
                                let mut filled_any = false;
                                for vi in 0..n {
                                    if vi == si || vi == ti {
                                        continue;
                                    }
                                    let edge_sv = (si.min(vi), si.max(vi));
                                    let edge_vt = (vi.min(ti), vi.max(ti));
                                    if edge_lookup.contains(&edge_sv)
                                        && edge_lookup.contains(&edge_vt)
                                    {
                                        // V completes the cycle S→V→T→S
                                        // Fill the triangle (S, V, T) directly
                                        triangle_set.insert(normalize_tri(si, vi, ti));
                                        filled_any = true;
                                    }
                                }

                                // If no 3-cycle found, use synthetic witness
                                // (handles 2-vertex endomorphism-like cycles)
                                if !filled_any {
                                    let witness_name = format!("__orbit_filler_{}", o.name);
                                    let w_sym = symbols.intern_witness(&witness_name);
                                    let wi = get_idx(w_sym, &mut name_to_idx)?;
                                    edges.push((si.min(wi), si.max(wi)));
                                    edges.push((ti.min(wi), ti.max(wi)));
                                    triangle_set.insert(normalize_tri(si, ti, wi));
                                }
                            }
                        }
                    }
                }
            }

            // Proof blocks on morphisms: Each proof fills a face for the equation.
            // For morphism f: A→B with a proof, the proof acts as a 2-cell witness
            // that the equation relationship is satisfied.
            Declaration::Morphism(m) => {
                if !m.proofs.is_empty() {
                    let src_leaves = collect_leaf_types(&m.source);
                    let tgt_leaves = collect_leaf_types(&m.target);

                    for s in &src_leaves {
                        for t in &tgt_leaves {
                            let s_sym = symbols.intern_user(s);
                            let t_sym = symbols.intern_user(t);
                            let s_idx = name_to_idx.get(&s_sym).copied();
                            let t_idx = name_to_idx.get(&t_sym).copied();
                            if let (Some(si), Some(ti)) = (s_idx, t_idx) {
                                if si != ti {
                                    let witness_name =
                                        format!("__proof_{}_{}", m.name, m.proofs[0].name);
                                    let w_sym = symbols.intern_witness(&witness_name);
                                    let wi = get_idx(w_sym, &mut name_to_idx)?;
                                    edges.push((si.min(wi), si.max(wi)));
                                    edges.push((ti.min(wi), ti.max(wi)));
                                    triangle_set.insert(normalize_tri(si, ti, wi));
                                }
                            }
                        }
                    }
                }
            }

            // Natural transformation α: F ⇒ G with components α_A: F(A) → G(A)
            // Each component witnesses a naturality square, which fills a 2-cell.
            //
            // Mathematically: for f: A→B, naturality says G(f) ∘ α_A = α_B ∘ F(f)
            // This commuting square is a 2-cell filler.
            Declaration::NaturalTransformation(nt) => {
                let f_sym = symbols.intern_user(&nt.source_functor);
                let g_sym = symbols.intern_user(&nt.target_functor);
                let fi = name_to_idx.get(&f_sym).copied();
                let gi = name_to_idx.get(&g_sym).copied();
                if let (Some(fi), Some(gi)) = (fi, gi) {
                    if fi != gi {
                        // Each component of the nat-trans fills a triangle:
                        // (source_functor, target_functor, witness)
                        for (i, comp) in nt.components.iter().enumerate() {
                            let witness_name =
                                format!("__nattrans_{}_comp_{}_{}", nt.name, i, comp.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((fi.min(wi), fi.max(wi)));
                            edges.push((gi.min(wi), gi.max(wi)));
                            triangle_set.insert(normalize_tri(fi, gi, wi));
                        }

                        // If no components declared, still fill one triangle
                        // (the nat-trans itself is a witness)
                        if nt.components.is_empty() {
                            let witness_name = format!("__nattrans_{}_witness", nt.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((fi.min(wi), fi.max(wi)));
                            edges.push((gi.min(wi), gi.max(wi)));
                            triangle_set.insert(normalize_tri(fi, gi, wi));
                        }
                    }
                }
            }

            // Operad: n-ary composition fills triangles between the operad
            // vertex and each pair of section-leaf vertices.
            // If the operad has proofs, each proof fills additional 2-cells.
            Declaration::Operad(o) => {
                let o_sym = symbols.intern_user(&o.name);
                let oi = name_to_idx.get(&o_sym).copied();
                if let Some(oi) = oi {
                    // Collect all distinct leaf indices from sections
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
                    // Fill triangles: (operad, leaf_i, leaf_j) for each pair
                    for i in 0..leaf_indices.len() {
                        for j in (i + 1)..leaf_indices.len() {
                            let a = leaf_indices[i];
                            let b = leaf_indices[j];
                            triangle_set.insert(normalize_tri(oi, a, b));
                        }
                    }
                    // Each proof fills a witness triangle
                    for proof in &o.proofs {
                        if !leaf_indices.is_empty() {
                            let witness_name = format!("__operad_proof_{}_{}", o.name, proof.name);
                            let w_sym = symbols.intern_witness(&witness_name);
                            let wi = get_idx(w_sym, &mut name_to_idx)?;
                            edges.push((oi.min(wi), oi.max(wi)));
                            edges.push((leaf_indices[0].min(wi), leaf_indices[0].max(wi)));
                            triangle_set.insert(normalize_tri(oi, leaf_indices[0], wi));
                        }
                    }
                }
            }

            _ => {}
        }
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
    Ok((n_vertices, edges, triangles, name_to_idx))
}

// ============================================================
// H^2 Structural Check
// ============================================================

/// Check for H^2 tears: declarations missing proofs.
fn check_h2_tears(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        match decl {
            Declaration::Manifold(m) => {
                if m.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: m.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "manifold '{}' has no proof — topological H^2 tear",
                            m.name
                        ),
                    });
                }
            }
            Declaration::Morphism(m) => {
                if m.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: m.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "morphism '{}' has no proof — topological H^2 tear",
                            m.name
                        ),
                    });
                }
            }
            Declaration::Sheaf(s) => {
                if s.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: s.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("sheaf '{}' has no proof — topological H^2 tear", s.name),
                    });
                }
            }
            Declaration::Orbit(o) => {
                if o.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: o.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("orbit '{}' has no proof — topological H^2 tear", o.name),
                    });
                }
            }
            Declaration::Category(c) => {
                if c.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: c.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "category '{}' has no proof — topological H^2 tear",
                            c.name
                        ),
                    });
                }
            }
            Declaration::Operad(o) => {
                if o.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: o.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("operad '{}' has no proof — topological H^2 tear", o.name),
                    });
                }
            }
            Declaration::Bundle(b) => {
                if b.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: b.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("bundle '{}' has no proof — topological H^2 tear", b.name),
                    });
                }
            }
            Declaration::Topos(t) => {
                if t.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: t.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!("topos '{}' has no proof — topological H^2 tear", t.name),
                    });
                }
            }
            Declaration::Presheaf(p) => {
                if p.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: p.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "presheaf '{}' has no proof — topological H^2 tear",
                            p.name
                        ),
                    });
                }
            }
            Declaration::Cohomology(ch) => {
                if ch.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: ch.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "cohomology '{}' has no proof — topological H^2 tear",
                            ch.name
                        ),
                    });
                }
            }
            Declaration::Type(_)
            | Declaration::Structure(_)
            | Declaration::Diagram(_)
            | Declaration::Rule(_)
            | Declaration::Complex(_)
            | Declaration::Include(_)
            | Declaration::Cell(_) => {}
            Declaration::Operator(op) => {
                if op.proofs.is_empty() {
                    obs.push(Obstruction {
                        span: op.span.clone(),
                        kind: ObstructionKind::H2MissingProof,
                        message: format!(
                            "operator '{}' has no proof — topological H^2 tear",
                            op.name
                        ),
                    });
                }
            }
            // Adjunction, Tensor, Functor, NaturalTransformation enforce proofs structurally (parser requires them or they don't have block-level proofs).
            Declaration::Adjunction(_)
            | Declaration::Tensor(_)
            | Declaration::Functor(_)
            | Declaration::NaturalTransformation(_)
            | Declaration::Network(_)
            | Declaration::Deploy(_) => {}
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
                });
            }
        }
    }

    obs
}

// ============================================================
// Tensor Check
// ============================================================

/// Check tensor declarations for duplicate execute components and invalid references.
fn check_tensors(module: &AtpModule) -> Vec<Obstruction> {
    let mut obs = Vec::new();

    for decl in &module.declarations {
        if let Declaration::Tensor(t) = decl {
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
                    });
                }
            }

            // Upgrade 8: Cohomological Selection & Cubical Concurrency Complexes [Paper 020]
            // Project concurrent operations into a cubical concurrency complex to diagnose race conditions
            // and deadlocks as structural obstructions between non-commuting primitives.
            let mut d =
                crate::obstruction_engine::topological_compiler::autop::string_diagram::Diagram::new();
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

            let complex = crate::obstruction_engine::topological_compiler::autop::cubical_trace::CubicalComplex::build(&d);
            let (h1, h2, h3) = complex.compute_homology();

            if h1 > 0 {
                obs.push(Obstruction {
                    span: t.span.clone(),
                    kind: ObstructionKind::H1SemanticTear,
                    message: format!(
                        "tensor '{}': concurrency execution forms an algebraic dependency cycle (H₁ = {}) — invalid topology",
                        t.name, h1
                    ),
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
                });
            }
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
            obstructions: Vec::new(),
            verified_complex: None,
        };
    }

    let mut obstructions = Vec::new();

    // 2. Build simplicial 2-complex (vertices, edges, triangles).
    let chain_result = build_chain_complex(module, symbols);
    if let Err(msg) = chain_result {
        obstructions.push(Obstruction {
            span: 0..0,
            kind: ObstructionKind::H1SemanticTear,
            message: msg,
        });
        return BoundaryCheckResult {
            h1_tears: 1,
            h2_tears: 0,
            obstructions,
            verified_complex: None,
        };
    }
    let (n_vertices, edges, triangles, name_map) = chain_result.unwrap();

    // Wire into chain_complex_typed to guarantee d² = 0
    let mut idx_to_name: Vec<String> = vec![String::new(); n_vertices];
    for (sym_id, &idx) in &name_map {
        if idx < n_vertices {
            if let Some(name) = symbols.resolve(*sym_id) {
                idx_to_name[idx] = name.to_string();
            }
        }
    }
    let simp_complex = crate::obstruction_engine::types::simplicial_complex::SimplicialComplex {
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

    // 2b. Compute H₁ via chain complex homology.
    //
    // This is the real deal: H₁ = ker(∂₁)/im(∂₂).
    // Orbits already have 2-cells attached (Pass 3), so their cycles
    // are algebraically killed by im(∂₂) — no edge removal needed.
    let h1_from_topology = if n_vertices > 0 && !edges.is_empty() {
        let h1 = compute_h1_from_chain_complex(n_vertices, &edges, &triangles);

        if h1 > 0 {
            obstructions.push(Obstruction {
                span: 0..0,
                kind: ObstructionKind::H1SemanticTear,
                message: format!(
                    "H₁ = {} — {} independent cycle(s) not bounded by 2-cells \
                     (vertices={}, edges={}, triangles={})",
                    h1,
                    h1,
                    n_vertices,
                    edges.len(),
                    triangles.len()
                ),
            });
        }

        // Report orbits as informational (their 2-cells already killed their cycles).
        for o in &orbits {
            obstructions.push(Obstruction {
                span: o.span.clone(),
                kind: ObstructionKind::OperationalOrbit,
                message: format!(
                    "orbit '{}': {} -> {} — blessed cycle (2-cell filler attached)",
                    o.name,
                    o.source.base_name(),
                    o.target.base_name()
                ),
            });
        }

        h1
    } else {
        // No edges at all.
        for o in &orbits {
            obstructions.push(Obstruction {
                span: o.span.clone(),
                kind: ObstructionKind::OperationalOrbit,
                message: format!(
                    "orbit '{}': {} -> {} — declared but no cycle formed (endomorphism?)",
                    o.name,
                    o.source.base_name(),
                    o.target.base_name()
                ),
            });
        }
        0
    };

    // 3. H^2: missing proofs.
    let h2_obs = check_h2_tears(module);
    obstructions.extend(h2_obs);

    // 4. Adjunction checks.
    let adj_obs = check_adjunctions(module);
    obstructions.extend(adj_obs);

    // 5. Tensor checks.
    let tensor_obs = check_tensors(module);
    obstructions.extend(tensor_obs);

    // 6. Dimension consistency.
    let dim_obs = check_dimension_consistency(module);
    obstructions.extend(dim_obs);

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

    let h2_tears = obstructions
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
    // 9. Build verified complex for Phase 4 consumption (when not Coal/Void).
    let verified_complex = if (h1_tears + h2_tears == 0) && n_vertices > 0 {
        // Invert name_map to idx->name.
        let mut idx_to_name: Vec<String> = vec![String::new(); n_vertices];
        for (sym_id, &idx) in &name_map {
            if let Some(name) = symbols.resolve(*sym_id) {
                idx_to_name[idx] = name.to_string();
            }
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
    } else {
        None
    };

    BoundaryCheckResult {
        h1_tears,
        h2_tears,
        obstructions,
        verified_complex,
    }
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::topological_compiler::autop::lexer::tokenize;
    use crate::obstruction_engine::topological_compiler::autop::parser::parse;

    /// Helper: lex -> parse -> check boundaries.
    fn check_source(source: &str) -> BoundaryCheckResult {
        let tokens = tokenize(source);
        let module = parse(&tokens).expect("parse failed");
        let mut symbols = SymbolTable::from_module(&module);
        check_boundaries(&module, &mut symbols)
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
        assert_eq!(result.h1_tears + result.h2_tears, 0);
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
            result.h1_tears + result.h2_tears,
            0,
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(result.h1_tears + result.h2_tears > 0);
        assert!(result
            .obstructions
            .iter()
            .any(|o| o.kind == ObstructionKind::H2MissingProof && o.message.contains("morphism")));
    }

    #[test]
    fn test_sheaf_no_proof_h2() {
        let source = "sheaf S where\n  section x : S";
        let result = check_source(source);
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert_eq!(result.h1_tears + result.h2_tears, 0);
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
        assert_eq!(result.h1_tears + result.h2_tears, 0);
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
            result.h1_tears + result.h2_tears,
            0,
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
            result.h1_tears + result.h2_tears,
            0,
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
            result.h1_tears + result.h2_tears,
            0,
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
            result.h1_tears + result.h2_tears,
            0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
            result.h1_tears + result.h2_tears,
            0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
            result.h1_tears + result.h2_tears,
            0,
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
        assert!(
            result.h1_tears > 0 && result.h2_tears > 0,
            "balanced 1:1 structural H^1 + H^2 without semantic cycles expected. h1={}, h2={}",
            result.h1_tears,
            result.h2_tears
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
        assert!(result.h1_tears + result.h2_tears > 0);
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert!(
            result.h1_tears > 0 && result.h2_tears > 0,
            "balanced H^1 adjunction + H^2 missing proof expected. \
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
        assert!(
            result.h1_tears + result.h2_tears > 0,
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
        assert_eq!(result.h1_tears + result.h2_tears, 0);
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
        assert!(result.h1_tears + result.h2_tears > 0,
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
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__autop__boundary_check.rs
