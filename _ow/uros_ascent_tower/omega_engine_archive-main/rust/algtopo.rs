// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__algtopo.rs bytes=2657 sha256=21043458418e0ebf09ed0ed54cab47bbee52ed0b9d27595025dace1cf7e1a0a0
//! --- yaml
//! title: algtopo
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Algebraic Topology
//! substrate: Rust
//! ---
//! # L028 — Algebraic Topology
//!
//! Translates topology into algebra: homology groups, cohomology rings,
//! fundamental groups, covering spaces. The bridge between geometry and algebra.
//! H¹ is the obstruction group from Paper 000.
//!
//! Tower bridges:
//!   down → l027 (Morse = cell structure), l020 (sets = point-set topology)
//!   up   → l029 (cochain complexes), l165 (descent = sheaf cohomology)
//!
//! ## Type Deduplication (Ontology Lift)
//!
//! The canonical `SimplicialComplex` definition is in:
//! `crate::ascent::theory::ontology::simplicial_complex_types`

// Re-export canonical type from ontology
pub use crate::ascent::theory::ontology::simplicial_complex_types::SimplicialComplex;

/// Fundamental group (abelianization): π₁^{ab} = H₁(X; ℤ).
/// For graphs: H₁ = ℤ^{β₁} (free abelian group on cycles).
pub fn h1_rank(complex: &SimplicialComplex) -> i64 {
    complex.beta1_estimate().max(0)
}

/// Chain complex boundary maps: ∂_n: C_n → C_{n-1}.
/// For edges: ∂₁(u,v) = v - u (in the free abelian group on vertices).
pub fn boundary_edge(edge: (usize, usize)) -> (usize, usize, i32, i32) {
    (edge.1, edge.0, 1, -1) // (+1)·v + (-1)·u
}

/// Cohomology: H^n(X; ℤ) via Universal Coefficients (simplified: same as Hₙ for free).
/// For the Tower: H¹ > 0 means a tear exists (Paper 000 obstruction).
pub fn has_h1_obstruction(complex: &SimplicialComplex) -> bool {
    h1_rank(complex) > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_triangle_euler() {
        // Filled triangle: V=3, E=3, F=1 → χ=1
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
    }

    #[test]
    fn test_cycle_has_h1() {
        // Triangle without fill: V=3, E=3, F=0 → β₁=1 (one loop)
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![],
        };
        assert!(has_h1_obstruction(&c));
    }

    #[test]
    fn test_tree_no_h1() {
        // Tree: V=4, E=3, no cycles → β₁=0
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (1, 2), (1, 3)],
            faces: vec![],
        };
        assert!(!has_h1_obstruction(&c));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__algtopo.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__algtopo.rs bytes=1250 sha256=bb12e41e97d8b52b0f2f85d274ff2f96d46092296d8c98a25f9b4d9a581e7f01

pub use crate::ascent::theory::ontology::simplicial_complex_types::SimplicialComplex;

pub fn h1_rank(complex: &SimplicialComplex) -> i64 {
    complex.beta1_estimate().max(0)
}

pub fn boundary_edge(edge: (usize, usize)) -> (usize, usize, i32, i32) {
    (edge.1, edge.0, 1, -1) // (+1)·v + (-1)·u
}

pub fn has_h1_obstruction(complex: &SimplicialComplex) -> bool {
    h1_rank(complex) > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_triangle_euler() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
    }

    #[test]
    fn test_cycle_has_h1() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![],
        };
        assert!(has_h1_obstruction(&c));
    }

    #[test]
    fn test_tree_no_h1() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (1, 2), (1, 3)],
            faces: vec![],
        };
        assert!(!has_h1_obstruction(&c));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__algtopo.rs
