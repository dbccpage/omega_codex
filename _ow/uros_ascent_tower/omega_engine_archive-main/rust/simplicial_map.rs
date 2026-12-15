// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l177__simplicial_map.rs bytes=6519 sha256=6c1a831efb0207b4d905d838e47af4f458fc0c9358d03d65fbd880f662d5bf60
//! --- yaml
//! title: simplicial_map
//! file_name: simplicial_map.rs
//! file_location: omega_core/src/ascent/algebra/lambdas/l177/simplicial_map.rs
//! status: Coal
//! invariance_level: Tier 16
//! logic_system: ∞-Category (Joyal)
//! substrate: Rust
//! description: >
//!   Morphisms of simplicial sets: natural transformations X → Y
//!   that commute with face and degeneracy operators.
//! version: 1
//! ---
//!
//! # L177 — Simplicial Maps
//!
//! A simplicial map f: X → Y is a natural transformation of functors
//! Δ^op → Set. Concretely: for each n, a function f_n: X_n → Y_n
//! that commutes with all face and degeneracy operators:
//!
//! ```text
//! f_{n-1} ∘ d_i = d_i ∘ f_n    (commutes with faces)
//! f_{n+1} ∘ s_j = s_j ∘ f_n    (commutes with degeneracies)
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L176 (simplicial sets: source and target)
//! up   → L181 (quasi-categorical functors are simplicial maps + Kan condition)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

/// A simplicial map f: X → Y specified by vertex assignments.
///
/// For a map determined by its action on vertices (which covers
/// all maps between standard simplices), we specify f(v) for each
/// vertex v and extend linearly to higher simplices.
#[derive(Debug, Clone)]
pub struct SimplicialMap {
    /// Name for display.
    pub name: String,
    /// Vertex map: source vertex → target vertex.
    pub vertex_map: HashMap<usize, usize>,
}

impl SimplicialMap {
    pub fn new(name: &str, vertex_map: HashMap<usize, usize>) -> Self {
        Self {
            name: name.to_string(),
            vertex_map,
        }
    }

    /// The identity map on vertices {0, ..., n}.
    pub fn identity(n: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n).map(|i| (i, i)).collect();
        Self::new("id", map)
    }

    /// Apply the map to a simplex.
    ///
    /// f([v_0, ..., v_k]) = [f(v_0), ..., f(v_k)]
    ///
    /// If the result has repeated adjacent vertices, the simplex is degenerate.
    pub fn apply(&self, sigma: &Simplex) -> Option<Simplex> {
        let mapped: Vec<usize> = sigma
            .vertices
            .iter()
            .map(|v| self.vertex_map.get(v).copied())
            .collect::<Option<Vec<_>>>()?;

        // Check for degeneracy: if f collapses vertices,
        // the image may be degenerate
        let is_degen = mapped.windows(2).any(|w| w[0] == w[1]);
        Some(if is_degen {
            Simplex::degenerate(mapped)
        } else {
            Simplex::new(mapped)
        })
    }

    /// Verify naturality: f commutes with face operators.
    ///
    /// f(d_i(σ)) = d_i(f(σ)) for all i.
    pub fn verify_naturality(&self, sigma: &Simplex) -> bool {
        for i in 0..=sigma.dim() {
            let lhs = sigma.face(i).and_then(|f| self.apply(&f));
            let rhs = self.apply(sigma).and_then(|f| f.face(i));
            if lhs != rhs {
                return false;
            }
        }
        true
    }

    /// Compose two simplicial maps: (g ∘ f)(v) = g(f(v)).
    pub fn compose(&self, other: &SimplicialMap) -> SimplicialMap {
        let composed: HashMap<usize, usize> = self
            .vertex_map
            .iter()
            .filter_map(|(&v, &fv)| other.vertex_map.get(&fv).map(|&gfv| (v, gfv)))
            .collect();
        SimplicialMap::new(&format!("{} ∘ {}", other.name, self.name), composed)
    }

    /// The i-th face map δ_i: Δ[n-1] → Δ[n] (coface: skip vertex i).
    ///
    /// δ_i(j) = j if j < i, j+1 if j ≥ i
    pub fn coface(n: usize, i: usize) -> Self {
        let map: HashMap<usize, usize> =
            (0..n).map(|j| (j, if j < i { j } else { j + 1 })).collect();
        Self::new(&format!("δ_{}", i), map)
    }

    /// The j-th degeneracy map σ_j: Δ[n+1] → Δ[n] (codegeneracy: repeat vertex j).
    ///
    /// σ_j(k) = k if k ≤ j, k-1 if k > j
    pub fn codegeneracy(n: usize, j: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n + 1)
            .map(|k| (k, if k <= j { k } else { k - 1 }))
            .collect();
        Self::new(&format!("σ_{}", j), map)
    }
}

/// Count the number of non-degenerate simplices in the image of f.
pub fn image_dimension(f: &SimplicialMap, source: &SimplicialSet) -> usize {
    let mut max_dim = 0;
    for n in 0..=source.max_dim {
        for sigma in source.simplices_of_dim(n) {
            if let Some(img) = f.apply(sigma) {
                if !img.degenerate && img.dim() > max_dim {
                    max_dim = img.dim();
                }
            }
        }
    }
    max_dim
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l176::simplicial_set::standard_simplex;

    #[test]
    fn test_identity_map() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(id.apply(&sigma).unwrap().vertices, vec![0, 1, 2]);
    }

    #[test]
    fn test_face_map_naturality() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert!(id.verify_naturality(&sigma));
    }

    #[test]
    fn test_coface_map() {
        // δ_1: Δ[1] → Δ[2], skips vertex 1
        let delta = SimplicialMap::coface(2, 1);
        assert_eq!(
            delta.apply(&Simplex::new(vec![0])).unwrap().vertices,
            vec![0]
        );
        assert_eq!(
            delta.apply(&Simplex::new(vec![1])).unwrap().vertices,
            vec![2]
        );
    }

    #[test]
    fn test_codegeneracy_collapses() {
        // σ_0: Δ[2] → Δ[1], sends 0→0, 1→0, 2→1
        let sigma = SimplicialMap::codegeneracy(1, 0);
        let edge = Simplex::new(vec![0, 1]);
        let img = sigma.apply(&edge).unwrap();
        assert_eq!(img.vertices, vec![0, 0]);
        assert!(img.degenerate);
    }

    #[test]
    fn test_composition() {
        let f = SimplicialMap::coface(2, 0); // 0→1, 1→2
        let g = SimplicialMap::coface(3, 0); // 0→1, 1→2, 2→3
        let gf = f.compose(&g);
        // gf: 0→g(1)=2, 1→g(2)=3
        assert_eq!(gf.vertex_map.get(&0), Some(&2));
        assert_eq!(gf.vertex_map.get(&1), Some(&3));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l177__simplicial_map.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__simplicial_map.rs bytes=4144 sha256=3a92715c3a4aa16cd9175691b879833955a57c97c33f37894a1dde3e02757f97

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct SimplicialMap {
    pub name: String,
    pub vertex_map: HashMap<usize, usize>,
}

impl SimplicialMap {
    pub fn new(name: &str, vertex_map: HashMap<usize, usize>) -> Self {
        Self {
            name: name.to_string(),
            vertex_map,
        }
    }

    pub fn identity(n: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n).map(|i| (i, i)).collect();
        Self::new("id", map)
    }

    pub fn apply(&self, sigma: &Simplex) -> Option<Simplex> {
        let mapped: Vec<usize> = sigma
            .vertices
            .iter()
            .map(|v| self.vertex_map.get(v).copied())
            .collect::<Option<Vec<_>>>()?;

        let is_degen = mapped.windows(2).any(|w| w[0] == w[1]);
        Some(if is_degen {
            Simplex::degenerate(mapped)
        } else {
            Simplex::new(mapped)
        })
    }

    pub fn verify_naturality(&self, sigma: &Simplex) -> bool {
        for i in 0..=sigma.dim() {
            let lhs = sigma.face(i).and_then(|f| self.apply(&f));
            let rhs = self.apply(sigma).and_then(|f| f.face(i));
            if lhs != rhs {
                return false;
            }
        }
        true
    }

    pub fn compose(&self, other: &SimplicialMap) -> SimplicialMap {
        let composed: HashMap<usize, usize> = self
            .vertex_map
            .iter()
            .filter_map(|(&v, &fv)| other.vertex_map.get(&fv).map(|&gfv| (v, gfv)))
            .collect();
        SimplicialMap::new(&format!("{} ∘ {}", other.name, self.name), composed)
    }

    pub fn coface(n: usize, i: usize) -> Self {
        let map: HashMap<usize, usize> =
            (0..n).map(|j| (j, if j < i { j } else { j + 1 })).collect();
        Self::new(&format!("δ_{}", i), map)
    }

    pub fn codegeneracy(n: usize, j: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n + 1)
            .map(|k| (k, if k <= j { k } else { k - 1 }))
            .collect();
        Self::new(&format!("σ_{}", j), map)
    }
}

pub fn image_dimension(f: &SimplicialMap, source: &SimplicialSet) -> usize {
    let mut max_dim = 0;
    for n in 0..=source.max_dim {
        for sigma in source.simplices_of_dim(n) {
            if let Some(img) = f.apply(sigma) {
                if !img.degenerate && img.dim() > max_dim {
                    max_dim = img.dim();
                }
            }
        }
    }
    max_dim
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l176::simplicial_set::standard_simplex;

    #[test]
    fn test_identity_map() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(id.apply(&sigma).unwrap().vertices, vec![0, 1, 2]);
    }

    #[test]
    fn test_face_map_naturality() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert!(id.verify_naturality(&sigma));
    }

    #[test]
    fn test_coface_map() {
        let delta = SimplicialMap::coface(2, 1);
        assert_eq!(
            delta.apply(&Simplex::new(vec![0])).unwrap().vertices,
            vec![0]
        );
        assert_eq!(
            delta.apply(&Simplex::new(vec![1])).unwrap().vertices,
            vec![2]
        );
    }

    #[test]
    fn test_codegeneracy_collapses() {
        let sigma = SimplicialMap::codegeneracy(1, 0);
        let edge = Simplex::new(vec![0, 1]);
        let img = sigma.apply(&edge).unwrap();
        assert_eq!(img.vertices, vec![0, 0]);
        assert!(img.degenerate);
    }

    #[test]
    fn test_composition() {
        let f = SimplicialMap::coface(2, 0); // 0→1, 1→2
        let g = SimplicialMap::coface(3, 0); // 0→1, 1→2, 2→3
        let gf = f.compose(&g);
        assert_eq!(gf.vertex_map.get(&0), Some(&2));
        assert_eq!(gf.vertex_map.get(&1), Some(&3));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__simplicial_map.rs
