// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l171__derived_geometry.rs bytes=7136 sha256=fcc84b56880ea99eaf896a94cc7ee9b62632f9bae159aaf8a71856d88231dfe9
//! --- yaml
//! title: derived_geometry
//! file_name: derived_geometry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l171/derived_geometry.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Derived Geometry (Abstract Stacks)
//! substrate: Rust
//! content_hash: 9f214f11d4cafd856c894753e8b2cbdb79564e91ab9df06b6501be720cb751a6
//! version: 2
//! ---
//! # O9: Derived Geometry
//!
//! Translates branching reasoning DAGs into categorized higher geometries (Stacks).
//! Where classical geometry maps rigid states, derived geometry handles
//! intersections with deep coherent structures mirroring the Everett branches.
//!
//! ## What a derived stack is (categorically)
//!
//! A derived stack is a functor X: CAlg → ∞-Grpd that assigns to each
//! commutative algebra a homotopy type (∞-groupoid) of "points". In the
//! reasoning context:
//!
//! ```text
//! DerivedStack(Reasoning) = presheaf over CAlg with values in ∞-Grpd
//!   stack_dimension  = cohomological dimension of reasoning graph
//!                    = max k such that Hᵏ ≠ 0
//!   coherent_sheaves = number of globally-consistent reasoning branches
//!                    = surviving sections after sheaf gluing (l173)
//! ```
//!
//! ## Tower bridges
//!
//! ```text
//! l097/sbe/cohomology.rs
//!   β₀, β₁, β₂, χ (Betti numbers, Euler char)
//!          ↓
//! l173::sheaf_cohomology::ReasoningSheaf::from_cohomology(β₁)
//!   coherent sections = β₀ (connected components)
//!   obstruction       = β₁ (handles / loops)
//!          ↓
//! l171::DerivedStackGeometry::from_sheaf()
//!   stack_dimension  = β₁ (cohomological depth)
//!   coherent_sheaves = β₀ (surviving global sections)
//!          ↓
//! l164::Everett branching
//!   n_branches = coherent_sheaves  (each branch = one coherent sheaf)
//!          ↓
//! l173 → l172 → l291  (gluing → holonomy → event horizon)
//! ```

use serde::{Deserialize, Serialize};

/// A derived stack geometry modeling the reasoning phase space.
///
/// Captures the higher-categorical structure of branching reasoning:
/// - `stack_dimension`: cohomological depth (depth of the ∞-stack);
///   = 0 for flat spaces (all reasoning paths contractible)
///   ≥ 1 for stacks with higher structure (non-trivial H¹, H², ...)
/// - `coherent_sheaves`: count of globally consistent reasoning branches
///   surviving the sheaf gluing condition at l173
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DerivedStackGeometry {
    pub stack_dimension: usize,
    pub coherent_sheaves: usize,
}

impl DerivedStackGeometry {
    pub fn new(stack_dimension: usize) -> Self {
        Self {
            stack_dimension,
            coherent_sheaves: 1,
        }
    }

    /// Construct from Betti numbers of the reasoning graph.
    ///
    /// Called with output from `l097/sbe/cohomology.rs`:
    ///   `beta_0` = β₀ = number of connected components
    ///   `beta_1` = β₁ = first Betti number = handles/loops (H¹ dimension)
    ///
    /// The stack dimension is the cohomological dimension:
    ///   dim = β₁ (number of independent loops in the reasoning graph)
    ///
    /// Coherent sheaves = β₀ (each connected component is a global section).
    pub fn from_betti(beta_0: usize, beta_1: usize) -> Self {
        Self {
            stack_dimension: beta_1,
            coherent_sheaves: beta_0.max(1),
        }
    }

    /// Construct from a ReasoningSheaf (l173).
    ///
    /// `l1_obstruction` = H¹ magnitude → dimension of derived structure.
    /// `local_sections` = local reasoning branches before gluing.
    /// `surviving` = sections that successfully glue globally.
    pub fn from_sheaf(local_sections: usize, l1_obstruction: f64, surviving: usize) -> Self {
        // Stack dimension = ceil(obstruction) → how many levels of derived structure
        let dim = if l1_obstruction > 1e-6 {
            l1_obstruction.ceil() as usize
        } else {
            0
        };
        Self {
            stack_dimension: dim,
            coherent_sheaves: surviving.max(1).min(local_sections),
        }
    }

    /// Extends the stack depth when reasoning paths branch or demand higher categorification.
    ///
    /// Each call to Everett branching (l164) adds one coherent sheaf to the stack.
    /// Returns the new coherent sheaf count.
    pub fn expand_derived_stack(&mut self) -> usize {
        self.coherent_sheaves += 1;
        self.coherent_sheaves
    }

    /// Whether the stack has non-trivial derived structure.
    ///
    /// `false` = flat (classical geometry, all paths contractible)
    /// `true`  = derived (Everett branching required to traverse)
    pub fn is_derived(&self) -> bool {
        self.stack_dimension > 0
    }

    /// Recommended number of Everett branches for l164.
    ///
    /// = coherent_sheaves (one branch per surviving global section).
    pub fn everett_branch_count(&self) -> usize {
        self.coherent_sheaves
    }

    /// ℓ¹ defect density to feed l291::wittgenstein.
    ///
    /// If the stack dimension grows unboundedly, the region is approaching
    /// an event horizon. Normalized by coherent_sheaves to get density.
    pub fn defect_density(&self) -> f64 {
        if self.coherent_sheaves == 0 {
            f64::INFINITY
        } else {
            self.stack_dimension as f64 / self.coherent_sheaves as f64
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_flat_space() {
        // β₀=1 connected, β₁=0 no loops → flat stack, no derived structure
        let g = DerivedStackGeometry::from_betti(1, 0);
        assert!(!g.is_derived());
        assert_eq!(g.stack_dimension, 0);
        assert_eq!(g.coherent_sheaves, 1);
    }

    #[test]
    fn test_derived_from_betti() {
        // β₀=2 components, β₁=3 loops → stack dim 3, 2 global sections
        let g = DerivedStackGeometry::from_betti(2, 3);
        assert!(g.is_derived());
        assert_eq!(g.stack_dimension, 3);
        assert_eq!(g.coherent_sheaves, 2);
        assert_eq!(g.everett_branch_count(), 2);
    }

    #[test]
    fn test_expand_derived_stack() {
        let mut g = DerivedStackGeometry::new(1);
        assert_eq!(g.coherent_sheaves, 1);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 2);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_from_sheaf_with_obstruction() {
        // 5 local sections, obstruction 2.3, 3 survive gluing
        let g = DerivedStackGeometry::from_sheaf(5, 2.3, 3);
        assert_eq!(g.stack_dimension, 3); // ceil(2.3) = 3
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_defect_density() {
        let g = DerivedStackGeometry::from_betti(2, 4);
        assert!((g.defect_density() - 2.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l171__derived_geometry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__derived_geometry.rs bytes=2752 sha256=095808946f544dc90b2ac5d733360bd0d255922663e7b927b3f7d6c43066329e

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DerivedStackGeometry {
    pub stack_dimension: usize,
    pub coherent_sheaves: usize,
}

impl DerivedStackGeometry {
    pub fn new(stack_dimension: usize) -> Self {
        Self {
            stack_dimension,
            coherent_sheaves: 1,
        }
    }

    pub fn from_betti(beta_0: usize, beta_1: usize) -> Self {
        Self {
            stack_dimension: beta_1,
            coherent_sheaves: beta_0.max(1),
        }
    }

    pub fn from_sheaf(local_sections: usize, l1_obstruction: f64, surviving: usize) -> Self {
        let dim = if l1_obstruction > 1e-6 {
            l1_obstruction.ceil() as usize
        } else {
            0
        };
        Self {
            stack_dimension: dim,
            coherent_sheaves: surviving.max(1).min(local_sections),
        }
    }

    pub fn expand_derived_stack(&mut self) -> usize {
        self.coherent_sheaves += 1;
        self.coherent_sheaves
    }

    pub fn is_derived(&self) -> bool {
        self.stack_dimension > 0
    }

    pub fn everett_branch_count(&self) -> usize {
        self.coherent_sheaves
    }

    pub fn defect_density(&self) -> f64 {
        if self.coherent_sheaves == 0 {
            f64::INFINITY
        } else {
            self.stack_dimension as f64 / self.coherent_sheaves as f64
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_flat_space() {
        let g = DerivedStackGeometry::from_betti(1, 0);
        assert!(!g.is_derived());
        assert_eq!(g.stack_dimension, 0);
        assert_eq!(g.coherent_sheaves, 1);
    }

    #[test]
    fn test_derived_from_betti() {
        let g = DerivedStackGeometry::from_betti(2, 3);
        assert!(g.is_derived());
        assert_eq!(g.stack_dimension, 3);
        assert_eq!(g.coherent_sheaves, 2);
        assert_eq!(g.everett_branch_count(), 2);
    }

    #[test]
    fn test_expand_derived_stack() {
        let mut g = DerivedStackGeometry::new(1);
        assert_eq!(g.coherent_sheaves, 1);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 2);
        g.expand_derived_stack();
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_from_sheaf_with_obstruction() {
        let g = DerivedStackGeometry::from_sheaf(5, 2.3, 3);
        assert_eq!(g.stack_dimension, 3); // ceil(2.3) = 3
        assert_eq!(g.coherent_sheaves, 3);
    }

    #[test]
    fn test_defect_density() {
        let g = DerivedStackGeometry::from_betti(2, 4);
        assert!((g.defect_density() - 2.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__derived_geometry.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__research__derived_geometry.rs bytes=259 sha256=b9d8b77f882bf764e88e43be22104a33e65e3fc1f38440fdff485b30ac061cdd
//! Derived geometry (chain-level geometry)

use super::marker::{ResearchAlgebra, UnverifiedStructure};

pub trait DerivedSpace: ResearchAlgebra + UnverifiedStructure {
    type ChainComplex;

    fn cotangent_complex(&self) -> Self::ChainComplex;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__research__derived_geometry.rs
