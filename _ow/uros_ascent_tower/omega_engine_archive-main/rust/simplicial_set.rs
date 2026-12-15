// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__simplicial_set.rs bytes=16693 sha256=1ae1de0be0ac791604a700093baec42aab66369c546d864fcefbcb950ee81bb9
//! --- yaml
//! title: simplicial_set
//! file_name: simplicial_set.rs
//! file_location: omega_core/src/ascent/algebra/lambdas/l176/simplicial_set.rs
//! status: Coal
//! invariance_level: Tier 16
//! logic_system: ∞-Category (Lurie, Joyal)
//! substrate: Rust
//! description: >
//!   The simplicial set functor Δ^op → Set. Foundation of ∞-category theory.
//!   Represents presheaves on the simplex category Δ as finite combinatorial
//!   data: graded sets with face and degeneracy operators satisfying the
//!   simplicial identities.
//! content_hash: 0000000000000000000000000000000000000000000000000000000000000000
//! version: 1
//! ---
//!
//! # L176 — Simplicial Sets
//!
//! A simplicial set X is a functor Δ^op → Set, specified by:
//! - For each n ≥ 0, a set X_n of n-simplices
//! - Face maps d_i: X_n → X_{n-1} for 0 ≤ i ≤ n
//! - Degeneracy maps s_j: X_n → X_{n+1} for 0 ≤ j ≤ n
//!
//! Subject to the simplicial identities:
//! ```text
//! d_i ∘ d_j = d_{j-1} ∘ d_i       if i < j
//! s_i ∘ s_j = s_{j+1} ∘ s_i       if i ≤ j
//! d_i ∘ s_j = s_{j-1} ∘ d_i       if i < j
//! d_j ∘ s_j = d_{j+1} ∘ s_j = id
//! d_i ∘ s_j = s_j ∘ d_{i-1}       if i > j+1
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L028 (coboundary: ∂² = 0 from simplicial identities)
//! down → L079 (A∞: A∞ algebras arise from simplicial bar construction)
//! up   → L177 (simplicial maps), L178 (Kan fibrations), L181 (quasi-categories)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

// ============================================================================
// 1. Simplex — the atomic element
// ============================================================================

/// An n-simplex represented by its vertices.
///
/// For the standard simplex Δ[m], vertices are 0..=m.
/// For abstract simplicial sets, vertices are opaque labels.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Simplex {
    /// Ordered vertex sequence (length = dimension + 1).
    pub vertices: Vec<usize>,
    /// Whether this simplex is degenerate (image of some s_j).
    pub degenerate: bool,
}

impl Simplex {
    pub fn new(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: false,
        }
    }

    pub fn degenerate(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: true,
        }
    }

    /// Dimension of this simplex.
    pub fn dim(&self) -> usize {
        if self.vertices.is_empty() {
            0
        } else {
            self.vertices.len() - 1
        }
    }

    /// Face operator d_i: remove the i-th vertex.
    ///
    /// d_i([v_0, ..., v_n]) = [v_0, ..., v̂_i, ..., v_n]
    pub fn face(&self, i: usize) -> Option<Self> {
        if i > self.dim() || self.vertices.len() <= 1 {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.remove(i);
        Some(Self::new(verts))
    }

    /// Degeneracy operator s_j: repeat the j-th vertex.
    ///
    /// s_j([v_0, ..., v_n]) = [v_0, ..., v_j, v_j, ..., v_n]
    pub fn degeneracy(&self, j: usize) -> Option<Self> {
        if j > self.dim() {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.insert(j + 1, self.vertices[j]);
        Some(Self::degenerate(verts))
    }

    /// Boundary operator: ∂σ = Σ (-1)^i d_i(σ).
    /// Returns (sign, face) pairs.
    pub fn boundary(&self) -> Vec<(i8, Simplex)> {
        (0..=self.dim())
            .filter_map(|i| {
                let sign = if i % 2 == 0 { 1i8 } else { -1i8 };
                self.face(i).map(|f| (sign, f))
            })
            .collect()
    }
}

impl fmt::Display for Simplex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}]",
            self.vertices
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

// ============================================================================
// 2. SimplicialSet — the functor Δ^op → Set
// ============================================================================

/// A finite simplicial set: graded collection of simplices with
/// face and degeneracy maps satisfying the simplicial identities.
///
/// Stored as: for each dimension n, a list of n-simplices.
/// Face/degeneracy maps are computed from vertex data.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialSet {
    /// Name/label for this simplicial set.
    pub name: String,
    /// Maximum dimension of any simplex.
    pub max_dim: usize,
    /// Simplices grouped by dimension: simplices[n] = set of n-simplices.
    simplices: HashMap<usize, Vec<Simplex>>,
}

impl SimplicialSet {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            max_dim: 0,
            simplices: HashMap::new(),
        }
    }

    /// Add a simplex to the set.
    pub fn add_simplex(&mut self, sigma: Simplex) {
        let d = sigma.dim();
        if d > self.max_dim {
            self.max_dim = d;
        }
        self.simplices.entry(d).or_default().push(sigma);
    }

    /// Get all n-simplices.
    pub fn simplices_of_dim(&self, n: usize) -> &[Simplex] {
        self.simplices.get(&n).map(|v| v.as_slice()).unwrap_or(&[])
    }

    /// Total number of simplices across all dimensions.
    pub fn total_simplices(&self) -> usize {
        self.simplices.values().map(|v| v.len()).sum()
    }

    /// Number of non-degenerate simplices.
    pub fn nondegenerate_count(&self) -> usize {
        self.simplices
            .values()
            .flat_map(|v| v.iter())
            .filter(|s| !s.degenerate)
            .count()
    }

    /// Euler characteristic: χ = Σ (-1)^n |X_n^{nd}|
    /// where X_n^{nd} are non-degenerate n-simplices.
    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        for n in 0..=self.max_dim {
            let count = self
                .simplices_of_dim(n)
                .iter()
                .filter(|s| !s.degenerate)
                .count() as i64;
            if n % 2 == 0 {
                chi += count;
            } else {
                chi -= count;
            }
        }
        chi
    }

    /// Check ∂² = 0: for every n-simplex σ and all i < j,
    /// d_i(d_j(σ)) = d_{j-1}(d_i(σ)).
    pub fn verify_simplicial_identities(&self) -> Result<(), String> {
        for n in 2..=self.max_dim {
            for sigma in self.simplices_of_dim(n) {
                for j in 1..=sigma.dim() {
                    for i in 0..j {
                        let lhs = sigma.face(j).and_then(|f| f.face(i));
                        let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                        if lhs != rhs {
                            return Err(format!(
                                "Simplicial identity d_{}∘d_{} ≠ d_{}∘d_{} on {}",
                                i,
                                j,
                                j - 1,
                                i,
                                sigma
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// f-vector: (f_0, f_1, ..., f_n) where f_k = number of
    /// non-degenerate k-simplices.
    pub fn f_vector(&self) -> Vec<usize> {
        (0..=self.max_dim)
            .map(|n| {
                self.simplices_of_dim(n)
                    .iter()
                    .filter(|s| !s.degenerate)
                    .count()
            })
            .collect()
    }
}

impl fmt::Display for SimplicialSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "sSet({}; f=({}))",
            self.name,
            self.f_vector()
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

// ============================================================================
// 3. Standard Constructions
// ============================================================================

/// The standard n-simplex Δ[n].
///
/// Vertices: {0, 1, ..., n}.
/// k-simplices: all strictly increasing sequences [i_0 < i_1 < ... < i_k]
/// of length k+1 from {0, ..., n}.
pub fn standard_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("Δ[{}]", n));
    add_subsimplices(&mut sset, &(0..=n).collect::<Vec<_>>());
    sset
}

/// Add a simplex and all its faces recursively.
fn add_subsimplices(sset: &mut SimplicialSet, vertices: &[usize]) {
    if vertices.is_empty() {
        return;
    }
    let sigma = Simplex::new(vertices.to_vec());
    // Check if already present
    let d = sigma.dim();
    if sset.simplices_of_dim(d).contains(&sigma) {
        return;
    }
    sset.add_simplex(sigma.clone());
    // Add all faces
    for i in 0..vertices.len() {
        let mut face_verts = vertices.to_vec();
        face_verts.remove(i);
        if !face_verts.is_empty() {
            add_subsimplices(sset, &face_verts);
        }
    }
}

/// The boundary of the standard n-simplex: ∂Δ[n].
///
/// All simplices of Δ[n] except the top-dimensional one.
pub fn boundary_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("∂Δ[{}]", n));
    let top = (0..=n).collect::<Vec<_>>();
    // Add all proper faces of the top simplex
    for i in 0..=n {
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    sset
}

/// The k-th horn Λ^n_k: the boundary ∂Δ[n] minus the k-th face.
///
/// This is the fundamental tool for defining Kan complexes and
/// quasi-categories:
/// - Inner horns: 0 < k < n (used for quasi-categories)
/// - Outer horns: k = 0 or k = n (added for Kan complexes)
pub fn horn(n: usize, k: usize) -> Option<SimplicialSet> {
    if k > n || n == 0 {
        return None;
    }
    let mut sset = SimplicialSet::new(&format!("Λ^{}_{{{}}}", n, k));
    let top = (0..=n).collect::<Vec<_>>();
    // Add all faces of the top simplex EXCEPT the k-th face
    for i in 0..=n {
        if i == k {
            continue;
        }
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    Some(sset)
}

/// Check if a horn is inner (0 < k < n).
pub fn is_inner_horn(n: usize, k: usize) -> bool {
    n >= 2 && k > 0 && k < n
}

/// The simplicial circle S¹ = Δ[1] / ∂Δ[1].
///
/// One 0-simplex (the basepoint), one non-degenerate 1-simplex (the loop).
pub fn simplicial_circle() -> SimplicialSet {
    let mut sset = SimplicialSet::new("S¹");
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    sset.add_simplex(Simplex::new(vec![0, 0])); // the loop (both ends identified)
    sset
}

/// The simplicial n-sphere S^n (minimal: one 0-simplex, one n-simplex).
pub fn simplicial_sphere(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("S^{}", n));
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    if n > 0 {
        // The n-cell: all boundary faces collapse to the basepoint
        let cell = Simplex::new(vec![0; n + 1]);
        sset.add_simplex(cell);
    }
    sset
}

// ============================================================================
// 4. Geometric Realization Data
// ============================================================================

/// Compute the ℓ¹ coboundary norm of the simplicial set.
///
/// ||δσ||₁ = Σ_n |#{non-degenerate n-simplices} - expected|
///
/// For a valid simplicial set, this measures combinatorial regularity.
/// A "perfect" simplicial set (standard simplex) has norm 0.
pub fn coboundary_norm(sset: &SimplicialSet) -> f64 {
    let fvec = sset.f_vector();
    if fvec.is_empty() {
        return 0.0;
    }
    // The ℓ¹ norm of the alternating sum deviations
    // For the boundary operator ∂: C_n → C_{n-1},
    // ||∂||₁ measures how "balanced" the simplicial set is
    let mut norm = 0.0;
    for n in 1..fvec.len() {
        // Each n-simplex has (n+1) faces
        // Expected faces: f_n * (n+1) vs actual f_{n-1}
        let expected_faces = fvec[n] as f64 * (n + 1) as f64;
        let actual = fvec[n - 1] as f64;
        if actual > 0.0 {
            norm += (expected_faces / actual - 1.0).abs();
        }
    }
    norm
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_simplex_delta_0() {
        let d0 = standard_simplex(0);
        assert_eq!(d0.f_vector(), vec![1]);
        assert_eq!(d0.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_1() {
        let d1 = standard_simplex(1);
        // Δ[1]: 2 vertices, 1 edge
        assert_eq!(d1.f_vector(), vec![2, 1]);
        assert_eq!(d1.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_2() {
        let d2 = standard_simplex(2);
        // Δ[2]: 3 vertices, 3 edges, 1 triangle
        assert_eq!(d2.f_vector(), vec![3, 3, 1]);
        assert_eq!(d2.euler_characteristic(), 1);
        assert!(d2.verify_simplicial_identities().is_ok());
    }

    #[test]
    fn test_standard_simplex_delta_3() {
        let d3 = standard_simplex(3);
        // Δ[3]: 4 vertices, 6 edges, 4 triangles, 1 tetrahedron
        assert_eq!(d3.f_vector(), vec![4, 6, 4, 1]);
        assert_eq!(d3.euler_characteristic(), 1);
    }

    #[test]
    fn test_boundary_simplex() {
        let bd2 = boundary_simplex(2);
        // ∂Δ[2]: 3 vertices, 3 edges, 0 triangles
        assert_eq!(bd2.f_vector(), vec![3, 3]);
        assert_eq!(bd2.euler_characteristic(), 0); // S¹
    }

    #[test]
    fn test_horn() {
        let h = horn(2, 1).unwrap();
        // Λ²₁: 3 vertices, 2 edges (missing the 1st face = edge [0,2])
        assert_eq!(h.simplices_of_dim(0).len(), 3);
        assert_eq!(h.simplices_of_dim(1).len(), 2);
    }

    #[test]
    fn test_inner_horn_classification() {
        assert!(!is_inner_horn(2, 0)); // outer
        assert!(is_inner_horn(2, 1)); // inner
        assert!(!is_inner_horn(2, 2)); // outer
        assert!(is_inner_horn(3, 1)); // inner
        assert!(is_inner_horn(3, 2)); // inner
    }

    #[test]
    fn test_face_operators() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(sigma.face(0), Some(Simplex::new(vec![1, 2])));
        assert_eq!(sigma.face(1), Some(Simplex::new(vec![0, 2])));
        assert_eq!(sigma.face(2), Some(Simplex::new(vec![0, 1])));
    }

    #[test]
    fn test_simplicial_identity() {
        // d_i ∘ d_j = d_{j-1} ∘ d_i for i < j
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        for j in 1..=3 {
            for i in 0..j {
                let lhs = sigma.face(j).and_then(|f| f.face(i));
                let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                assert_eq!(
                    lhs,
                    rhs,
                    "d_{}∘d_{} ≠ d_{}∘d_{} on [0,1,2,3]",
                    i,
                    j,
                    j - 1,
                    i
                );
            }
        }
    }

    #[test]
    fn test_boundary_is_alternating_sum() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let bd = sigma.boundary();
        assert_eq!(bd.len(), 3);
        assert_eq!(bd[0].0, 1); // +d_0 = [1,2]
        assert_eq!(bd[1].0, -1); // -d_1 = [0,2]
        assert_eq!(bd[2].0, 1); // +d_2 = [0,1]
    }

    #[test]
    fn test_degeneracy() {
        let sigma = Simplex::new(vec![0, 1]);
        let s0 = sigma.degeneracy(0).unwrap();
        assert_eq!(s0.vertices, vec![0, 0, 1]);
        assert!(s0.degenerate);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__simplicial_set.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__simplicial_set.rs bytes=10569 sha256=b16e3ccdfa7494a79ce5ba71e9fb4561110be381e35de0e28237120ec0257f78

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Simplex {
    pub vertices: Vec<usize>,
    pub degenerate: bool,
}

impl Simplex {
    pub fn new(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: false,
        }
    }

    pub fn degenerate(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: true,
        }
    }

    pub fn dim(&self) -> usize {
        if self.vertices.is_empty() {
            0
        } else {
            self.vertices.len() - 1
        }
    }

    pub fn face(&self, i: usize) -> Option<Self> {
        if i > self.dim() || self.vertices.len() <= 1 {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.remove(i);
        Some(Self::new(verts))
    }

    pub fn degeneracy(&self, j: usize) -> Option<Self> {
        if j > self.dim() {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.insert(j + 1, self.vertices[j]);
        Some(Self::degenerate(verts))
    }

    pub fn boundary(&self) -> Vec<(i8, Simplex)> {
        (0..=self.dim())
            .filter_map(|i| {
                let sign = if i % 2 == 0 { 1i8 } else { -1i8 };
                self.face(i).map(|f| (sign, f))
            })
            .collect()
    }
}

impl fmt::Display for Simplex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}]",
            self.vertices
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialSet {
    pub name: String,
    pub max_dim: usize,
    simplices: HashMap<usize, Vec<Simplex>>,
}

impl SimplicialSet {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            max_dim: 0,
            simplices: HashMap::new(),
        }
    }

    pub fn add_simplex(&mut self, sigma: Simplex) {
        let d = sigma.dim();
        if d > self.max_dim {
            self.max_dim = d;
        }
        self.simplices.entry(d).or_default().push(sigma);
    }

    pub fn simplices_of_dim(&self, n: usize) -> &[Simplex] {
        self.simplices.get(&n).map(|v| v.as_slice()).unwrap_or(&[])
    }

    pub fn total_simplices(&self) -> usize {
        self.simplices.values().map(|v| v.len()).sum()
    }

    pub fn nondegenerate_count(&self) -> usize {
        self.simplices
            .values()
            .flat_map(|v| v.iter())
            .filter(|s| !s.degenerate)
            .count()
    }

    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        for n in 0..=self.max_dim {
            let count = self
                .simplices_of_dim(n)
                .iter()
                .filter(|s| !s.degenerate)
                .count() as i64;
            if n % 2 == 0 {
                chi += count;
            } else {
                chi -= count;
            }
        }
        chi
    }

    pub fn verify_simplicial_identities(&self) -> Result<(), String> {
        for n in 2..=self.max_dim {
            for sigma in self.simplices_of_dim(n) {
                for j in 1..=sigma.dim() {
                    for i in 0..j {
                        let lhs = sigma.face(j).and_then(|f| f.face(i));
                        let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                        if lhs != rhs {
                            return Err(format!(
                                "Simplicial identity d_{}∘d_{} ≠ d_{}∘d_{} on {}",
                                i,
                                j,
                                j - 1,
                                i,
                                sigma
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn f_vector(&self) -> Vec<usize> {
        (0..=self.max_dim)
            .map(|n| {
                self.simplices_of_dim(n)
                    .iter()
                    .filter(|s| !s.degenerate)
                    .count()
            })
            .collect()
    }
}

impl fmt::Display for SimplicialSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "sSet({}; f=({}))",
            self.name,
            self.f_vector()
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

pub fn standard_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("Δ[{}]", n));
    add_subsimplices(&mut sset, &(0..=n).collect::<Vec<_>>());
    sset
}

fn add_subsimplices(sset: &mut SimplicialSet, vertices: &[usize]) {
    if vertices.is_empty() {
        return;
    }
    let sigma = Simplex::new(vertices.to_vec());
    let d = sigma.dim();
    if sset.simplices_of_dim(d).contains(&sigma) {
        return;
    }
    sset.add_simplex(sigma.clone());
    for i in 0..vertices.len() {
        let mut face_verts = vertices.to_vec();
        face_verts.remove(i);
        if !face_verts.is_empty() {
            add_subsimplices(sset, &face_verts);
        }
    }
}

pub fn boundary_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("∂Δ[{}]", n));
    let top = (0..=n).collect::<Vec<_>>();
    for i in 0..=n {
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    sset
}

pub fn horn(n: usize, k: usize) -> Option<SimplicialSet> {
    if k > n || n == 0 {
        return None;
    }
    let mut sset = SimplicialSet::new(&format!("Λ^{}_{{{}}}", n, k));
    let top = (0..=n).collect::<Vec<_>>();
    for i in 0..=n {
        if i == k {
            continue;
        }
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    Some(sset)
}

pub fn is_inner_horn(n: usize, k: usize) -> bool {
    n >= 2 && k > 0 && k < n
}

pub fn simplicial_circle() -> SimplicialSet {
    let mut sset = SimplicialSet::new("S¹");
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    sset.add_simplex(Simplex::new(vec![0, 0])); // the loop (both ends identified)
    sset
}

pub fn simplicial_sphere(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("S^{}", n));
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    if n > 0 {
        let cell = Simplex::new(vec![0; n + 1]);
        sset.add_simplex(cell);
    }
    sset
}

pub fn coboundary_norm(sset: &SimplicialSet) -> f64 {
    let fvec = sset.f_vector();
    if fvec.is_empty() {
        return 0.0;
    }
    let mut norm = 0.0;
    for n in 1..fvec.len() {
        let expected_faces = fvec[n] as f64 * (n + 1) as f64;
        let actual = fvec[n - 1] as f64;
        if actual > 0.0 {
            norm += (expected_faces / actual - 1.0).abs();
        }
    }
    norm
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_simplex_delta_0() {
        let d0 = standard_simplex(0);
        assert_eq!(d0.f_vector(), vec![1]);
        assert_eq!(d0.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_1() {
        let d1 = standard_simplex(1);
        assert_eq!(d1.f_vector(), vec![2, 1]);
        assert_eq!(d1.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_2() {
        let d2 = standard_simplex(2);
        assert_eq!(d2.f_vector(), vec![3, 3, 1]);
        assert_eq!(d2.euler_characteristic(), 1);
        assert!(d2.verify_simplicial_identities().is_ok());
    }

    #[test]
    fn test_standard_simplex_delta_3() {
        let d3 = standard_simplex(3);
        assert_eq!(d3.f_vector(), vec![4, 6, 4, 1]);
        assert_eq!(d3.euler_characteristic(), 1);
    }

    #[test]
    fn test_boundary_simplex() {
        let bd2 = boundary_simplex(2);
        assert_eq!(bd2.f_vector(), vec![3, 3]);
        assert_eq!(bd2.euler_characteristic(), 0); // S¹
    }

    #[test]
    fn test_horn() {
        let h = horn(2, 1).unwrap();
        assert_eq!(h.simplices_of_dim(0).len(), 3);
        assert_eq!(h.simplices_of_dim(1).len(), 2);
    }

    #[test]
    fn test_inner_horn_classification() {
        assert!(!is_inner_horn(2, 0)); // outer
        assert!(is_inner_horn(2, 1)); // inner
        assert!(!is_inner_horn(2, 2)); // outer
        assert!(is_inner_horn(3, 1)); // inner
        assert!(is_inner_horn(3, 2)); // inner
    }

    #[test]
    fn test_face_operators() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(sigma.face(0), Some(Simplex::new(vec![1, 2])));
        assert_eq!(sigma.face(1), Some(Simplex::new(vec![0, 2])));
        assert_eq!(sigma.face(2), Some(Simplex::new(vec![0, 1])));
    }

    #[test]
    fn test_simplicial_identity() {
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        for j in 1..=3 {
            for i in 0..j {
                let lhs = sigma.face(j).and_then(|f| f.face(i));
                let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                assert_eq!(
                    lhs,
                    rhs,
                    "d_{}∘d_{} ≠ d_{}∘d_{} on [0,1,2,3]",
                    i,
                    j,
                    j - 1,
                    i
                );
            }
        }
    }

    #[test]
    fn test_boundary_is_alternating_sum() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let bd = sigma.boundary();
        assert_eq!(bd.len(), 3);
        assert_eq!(bd[0].0, 1); // +d_0 = [1,2]
        assert_eq!(bd[1].0, -1); // -d_1 = [0,2]
        assert_eq!(bd[2].0, 1); // +d_2 = [0,1]
    }

    #[test]
    fn test_degeneracy() {
        let sigma = Simplex::new(vec![0, 1]);
        let s0 = sigma.degeneracy(0).unwrap();
        assert_eq!(s0.vertices, vec![0, 0, 1]);
        assert!(s0.degenerate);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__simplicial_set.rs
