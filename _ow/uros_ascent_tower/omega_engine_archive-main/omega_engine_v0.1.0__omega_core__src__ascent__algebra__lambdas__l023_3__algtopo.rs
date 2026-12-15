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
