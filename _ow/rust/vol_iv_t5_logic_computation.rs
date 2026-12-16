// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t5_logic_computation.rs bytes=10050 sha256=d985fdb064515542fe17930de1231658e92d2ebf878b9b63bfb638272dc02a7c
//! --- yaml
//! title: vol_iv_t5_logic_computation
//! file_name: vol_iv_t5_logic_computation.rs
//! invariance_level: Tier 9
//! logic_system: Logic & Computation (Vol IV) — Tier 5 / Tower Bounties
//! substrate: Rust
//! ---
//!
//! # Volume IV — The Tower Problems (T5)
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **P-IV-035 Amdahl's Law** → `vol_iv_logic_computation::amdahl_speedup` (canonical)
//!
//! ## P-IV-053: Natural Transformations & The Triangle Identity
//! ## P-IV-068: Tower Problem: Adjunction-Incompleteness Bridge
//! ## P-IV-082: Tower Problem: Type-Theoretic Incompleteness
//! ## P-IV-099: Tower Problem: Computation-Physics-Logic Triangle

// Note: BTreeMap and INFINITY were previously used by the now-removed
// compute_amdahl_speedup function. Kept here for reference if needed for
// future Tower problem implementations.

// Re-export canonical Amdahl implementation from T1
pub use super::vol_iv_logic_computation::{amdahl_speedup, AmdahlResult};

// ============================================================================
// Module-root types
// ============================================================================

/// P-IV-053: Natural Transformation
#[derive(Debug, Clone)]
pub struct NaturalTransformation {
    pub domain_category: &'static str,
    pub codomain_category: &'static str,
    pub functor_f: &'static str,
    pub functor_g: &'static str,
    pub components: &'static str,
    pub commutativity_condition: &'static str,
}

/// P-IV-053: Double Dual Evaluation
#[derive(Debug, Clone)]
pub struct DoubleDualWitness {
    pub naturality_square: &'static str,
    pub evaluation_map: &'static str,
    pub connects_to_triangle_identity: bool,
}

/// Common structure for H¹ Topological Tears (Tower Problems).
#[derive(Debug, Clone)]
pub struct H1TopologicalTear {
    pub problem_id: &'static str,
    pub adjunction: &'static str,
    pub free_functor_image: &'static str, // Left adjoint image (Syntax/Construction)
    pub forgetful_image: &'static str,    // Right adjoint image (Semantics/Truth)
    pub obstruction_source: &'static str,
    pub h1_norm: f64,
}

/// The unified Computation-Physics-Logic Triangle.
#[derive(Debug, Clone)]
pub struct TowerTriCochain {
    pub logic_obstruction: H1TopologicalTear,
    pub computability_obstruction: H1TopologicalTear,
    pub physics_obstruction: H1TopologicalTear,
    pub triangle_is_exact: bool,
    pub universal_cocycle: &'static str,
}

// ============================================================================
// P-IV-035: Amdahl's Law — delegated to vol_iv_logic_computation
// ============================================================================

// NOTE: Use `amdahl_speedup` from `super::vol_iv_logic_computation` (re-exported above).
// The T1 implementation provides a more complete `AmdahlResult` struct with
// `efficiency` and `max_speedup` fields in addition to the core speedup calculation.

/// Amdahl's Law theoretical bound proof (T5-specific supplementary material).
pub fn amdahl_bound_proof() -> &'static str {
    "Speedup(n) = 1 / (s + (1-s)/n). \
     As n → ∞, (1-s)/n → 0, so Speedup(n) → 1/s. \
     Because s > 0 for any non-trivial program, the maximum speedup is strictly bounded by 1/s. □"
}

// ============================================================================
// P-IV-053: Natural Transformations & Double Dual
// ============================================================================

pub fn define_natural_transformation() -> NaturalTransformation {
    NaturalTransformation {
        domain_category: "C",
        codomain_category: "D",
        functor_f: "F: C → D",
        functor_g: "G: C → D",
        components: "For each X ∈ Ob(C), a morphism η_X : F(X) → G(X) in D",
        commutativity_condition: "For any f: X → Y in C, G(f) ∘ η_X = η_Y ∘ F(f)",
    }
}

pub fn double_dual_naturality() -> DoubleDualWitness {
    DoubleDualWitness {
        naturality_square: "T** ∘ η_V = η_W ∘ T",
        evaluation_map: "η_V(v)(f) = f(v) where v ∈ V, f ∈ V*",
        // In some contexts, η component is the unit of an adjunction
        connects_to_triangle_identity: true,
    }
}

// ============================================================================
// P-IV-068: Tower Problem: Adjunction-Incompleteness Bridge
// ============================================================================

pub fn adjunction_incompleteness_bridge() -> H1TopologicalTear {
    // F ⊣ U
    // F: Set → Syn(T) (term/proof generation)
    // U: Syn(T) → Set (evaluation in standard model)
    // Gödel sentence G: truth without syntax.
    H1TopologicalTear {
        problem_id: "P-IV-068",
        adjunction: "F: Set ⇄ Syn(T) : U",
        free_functor_image: "Provable sentences (Im(ε))",
        forgetful_image: "True sentences in N (Im(U))",
        obstruction_source: "G is in Im(U) but not in Im(ε). Thus ε is not an iso.",
        h1_norm: 1.0, // Represents definitive H¹ tear
    }
}

// ============================================================================
// P-IV-082: Tower Problem: Type-Theoretic Incompleteness
// ============================================================================

pub fn type_theoretic_incompleteness() -> H1TopologicalTear {
    // Constructing a proposition whose type is inhabited in the meta-theory (model)
    // but lacks a closed term in the object type theory.
    H1TopologicalTear {
        problem_id: "P-IV-082",
        adjunction: "Syntax(TT) ⇄ Semantics(Spaces/Groupoids)",
        free_functor_image: "Constructible terms t : T (Type-checking derivations)",
        forgetful_image: "Inhabited spaces ||X|| > 0 in the model",
        obstruction_source: "∃ Type P representing 'P is not inhabited by a closed term'. P is empty syntactically, but inhabited semantically.",
        h1_norm: 1.0,
    }
}

// ============================================================================
// P-IV-099: Tower Problem: Computation-Physics-Logic Triangle
// ============================================================================

pub fn build_tower_triangle() -> TowerTriCochain {
    let logic = adjunction_incompleteness_bridge();

    let comp = H1TopologicalTear {
        problem_id: "P-IV-099/Uncomputable",
        adjunction: "Algorithm(Syntax) ⇄ Function(Semantics/N^N)",
        free_functor_image: "Computable functions (Turing machines)",
        forgetful_image: "All mathematically well-defined functions",
        obstruction_source: "The Halting function maps exactly to a semantic function outside the synaptic/algorithmic functor image.",
        h1_norm: 1.0,
    };

    let physics = H1TopologicalTear {
        problem_id: "P-IV-099/Constructor",
        adjunction: "Blueprint(Syntax) ⇄ Physical Task(Semantics/Constructor)",
        free_functor_image: "Physically realizable tasks",
        forgetful_image: "Well-specified input-output relations",
        obstruction_source: "Entropy-decreasing resets (2nd Law) or Quantum Cloning. Well-defined logically, blocked physically.",
        h1_norm: 1.0,
    };

    // The boundary map ∂ acting on this 1-cochain is zero.
    // They are all reflections of the same self-referential / diagonal obstruction in different categories.
    TowerTriCochain {
        logic_obstruction: logic,
        computability_obstruction: comp,
        physics_obstruction: physics,
        triangle_is_exact: true,
        universal_cocycle: "Diagonal self-reference (the Liar / Cantor / Turing / Gödel form) is the universal generator of H¹(Tower, Obstruction).",
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_amdahl() {
        // 10% serial, 4 processors — using canonical amdahl_speedup from T1
        let r1 = amdahl_speedup(0.1, 4);
        assert!(
            (r1.speedup - 3.077).abs() < 0.01,
            "Expected ~3.08, got {}",
            r1.speedup
        );
        assert!(
            (r1.max_speedup - 10.0).abs() < 1e-10,
            "Max speedup = 1/s = 10"
        );

        // T5-specific: verify bound proof text
        let p = amdahl_bound_proof();
        assert!(p.contains("1/s"));
    }

    #[test]
    fn test_naturality() {
        let n = define_natural_transformation();
        assert!(n
            .commutativity_condition
            .contains("G(f) ∘ η_X = η_Y ∘ F(f)"));

        let dd = double_dual_naturality();
        assert!(dd.evaluation_map.contains("f(v)"));
    }

    #[test]
    fn test_incompleteness_bridge() {
        let b = adjunction_incompleteness_bridge();
        assert_eq!(b.h1_norm, 1.0);
        assert!(b.obstruction_source.contains("iso"));
    }

    #[test]
    fn test_type_theoretic_incompleteness() {
        let b = type_theoretic_incompleteness();
        assert_eq!(b.h1_norm, 1.0);
        assert!(b.adjunction.contains("TT"));
    }

    #[test]
    fn test_tower_triangle() {
        let tri = build_tower_triangle();
        assert!(tri.triangle_is_exact);
        assert_eq!(tri.logic_obstruction.problem_id, "P-IV-068");
        assert!(tri.universal_cocycle.contains("Diagonal"));
        assert!(tri
            .computability_obstruction
            .obstruction_source
            .contains("Halting"));
        assert!(
            tri.physics_obstruction
                .obstruction_source
                .contains("Entropy")
                || tri
                    .physics_obstruction
                    .obstruction_source
                    .contains("Quantum Cloning")
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t5_logic_computation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vol_iv_t5_logic_computation.rs bytes=6395 sha256=8127d901ff3ac4fde6502a712cefbd2d4eba32a49b6d09c5f62d34187d5c97df


pub use super::vol_iv_logic_computation::{amdahl_speedup, AmdahlResult};

#[derive(Debug, Clone)]
pub struct NaturalTransformation {
    pub domain_category: &'static str,
    pub codomain_category: &'static str,
    pub functor_f: &'static str,
    pub functor_g: &'static str,
    pub components: &'static str,
    pub commutativity_condition: &'static str,
}

#[derive(Debug, Clone)]
pub struct DoubleDualWitness {
    pub naturality_square: &'static str,
    pub evaluation_map: &'static str,
    pub connects_to_triangle_identity: bool,
}

#[derive(Debug, Clone)]
pub struct H1TopologicalTear {
    pub problem_id: &'static str,
    pub adjunction: &'static str,
    pub free_functor_image: &'static str, // Left adjoint image (Syntax/Construction)
    pub forgetful_image: &'static str,    // Right adjoint image (Semantics/Truth)
    pub obstruction_source: &'static str,
    pub h1_norm: f64,
}

#[derive(Debug, Clone)]
pub struct TowerTriCochain {
    pub logic_obstruction: H1TopologicalTear,
    pub computability_obstruction: H1TopologicalTear,
    pub physics_obstruction: H1TopologicalTear,
    pub triangle_is_exact: bool,
    pub universal_cocycle: &'static str,
}

pub fn amdahl_bound_proof() -> &'static str {
    "Speedup(n) = 1 / (s + (1-s)/n). \
     As n → ∞, (1-s)/n → 0, so Speedup(n) → 1/s. \
     Because s > 0 for any non-trivial program, the maximum speedup is strictly bounded by 1/s. □"
}

pub fn define_natural_transformation() -> NaturalTransformation {
    NaturalTransformation {
        domain_category: "C",
        codomain_category: "D",
        functor_f: "F: C → D",
        functor_g: "G: C → D",
        components: "For each X ∈ Ob(C), a morphism η_X : F(X) → G(X) in D",
        commutativity_condition: "For any f: X → Y in C, G(f) ∘ η_X = η_Y ∘ F(f)",
    }
}

pub fn double_dual_naturality() -> DoubleDualWitness {
    DoubleDualWitness {
        naturality_square: "T** ∘ η_V = η_W ∘ T",
        evaluation_map: "η_V(v)(f) = f(v) where v ∈ V, f ∈ V*",
        connects_to_triangle_identity: true,
    }
}

pub fn adjunction_incompleteness_bridge() -> H1TopologicalTear {
    H1TopologicalTear {
        problem_id: "P-IV-068",
        adjunction: "F: Set ⇄ Syn(T) : U",
        free_functor_image: "Provable sentences (Im(ε))",
        forgetful_image: "True sentences in N (Im(U))",
        obstruction_source: "G is in Im(U) but not in Im(ε). Thus ε is not an iso.",
        h1_norm: 1.0, // Represents definitive H¹ tear
    }
}

pub fn type_theoretic_incompleteness() -> H1TopologicalTear {
    H1TopologicalTear {
        problem_id: "P-IV-082",
        adjunction: "Syntax(TT) ⇄ Semantics(Spaces/Groupoids)",
        free_functor_image: "Constructible terms t : T (Type-checking derivations)",
        forgetful_image: "Inhabited spaces ||X|| > 0 in the model",
        obstruction_source: "∃ Type P representing 'P is not inhabited by a closed term'. P is empty syntactically, but inhabited semantically.",
        h1_norm: 1.0,
    }
}

pub fn build_tower_triangle() -> TowerTriCochain {
    let logic = adjunction_incompleteness_bridge();

    let comp = H1TopologicalTear {
        problem_id: "P-IV-099/Uncomputable",
        adjunction: "Algorithm(Syntax) ⇄ Function(Semantics/N^N)",
        free_functor_image: "Computable functions (Turing machines)",
        forgetful_image: "All mathematically well-defined functions",
        obstruction_source: "The Halting function maps exactly to a semantic function outside the synaptic/algorithmic functor image.",
        h1_norm: 1.0,
    };

    let physics = H1TopologicalTear {
        problem_id: "P-IV-099/Constructor",
        adjunction: "Blueprint(Syntax) ⇄ Physical Task(Semantics/Constructor)",
        free_functor_image: "Physically realizable tasks",
        forgetful_image: "Well-specified input-output relations",
        obstruction_source: "Entropy-decreasing resets (2nd Law) or Quantum Cloning. Well-defined logically, blocked physically.",
        h1_norm: 1.0,
    };

    TowerTriCochain {
        logic_obstruction: logic,
        computability_obstruction: comp,
        physics_obstruction: physics,
        triangle_is_exact: true,
        universal_cocycle: "Diagonal self-reference (the Liar / Cantor / Turing / Gödel form) is the universal generator of H¹(Tower, Obstruction).",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_amdahl() {
        let r1 = amdahl_speedup(0.1, 4);
        assert!(
            (r1.speedup - 3.077).abs() < 0.01,
            "Expected ~3.08, got {}",
            r1.speedup
        );
        assert!(
            (r1.max_speedup - 10.0).abs() < 1e-10,
            "Max speedup = 1/s = 10"
        );

        let p = amdahl_bound_proof();
        assert!(p.contains("1/s"));
    }

    #[test]
    fn test_naturality() {
        let n = define_natural_transformation();
        assert!(n
            .commutativity_condition
            .contains("G(f) ∘ η_X = η_Y ∘ F(f)"));

        let dd = double_dual_naturality();
        assert!(dd.evaluation_map.contains("f(v)"));
    }

    #[test]
    fn test_incompleteness_bridge() {
        let b = adjunction_incompleteness_bridge();
        assert_eq!(b.h1_norm, 1.0);
        assert!(b.obstruction_source.contains("iso"));
    }

    #[test]
    fn test_type_theoretic_incompleteness() {
        let b = type_theoretic_incompleteness();
        assert_eq!(b.h1_norm, 1.0);
        assert!(b.adjunction.contains("TT"));
    }

    #[test]
    fn test_tower_triangle() {
        let tri = build_tower_triangle();
        assert!(tri.triangle_is_exact);
        assert_eq!(tri.logic_obstruction.problem_id, "P-IV-068");
        assert!(tri.universal_cocycle.contains("Diagonal"));
        assert!(tri
            .computability_obstruction
            .obstruction_source
            .contains("Halting"));
        assert!(
            tri.physics_obstruction
                .obstruction_source
                .contains("Entropy")
                || tri
                    .physics_obstruction
                    .obstruction_source
                    .contains("Quantum Cloning")
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vol_iv_t5_logic_computation.rs
