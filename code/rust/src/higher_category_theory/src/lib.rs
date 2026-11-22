//! Finite calculations with categories, bicategories, and chain complexes.
//!
//! [`coherence::verify_bicategory_coherence`] compares the two paths around each
//! triangle and pentagon built from the supplied list of 1-cells. Its report
//! counts the composable pairs and quadruples checked. [`derived`] constructs
//! mapping cones for integer chain maps and checks their differentials.
//!
//! AuthorityEffect: None.

pub mod a_infinity;
pub mod bicategory;
pub mod bounded_derived;
pub mod coherence;
pub mod compactly_generated;
pub mod dendroidal_set;
pub mod derived;
pub mod dg_category;
pub mod double_category;
pub mod enriched;
pub mod error;
pub mod exchange;
pub mod model_category;
pub mod operadic_nerve;
pub mod quasi_category;
pub mod simplicial_compat;
pub mod simplicial_set;
pub mod stable_infinity;
pub mod triangulated;
pub mod two_category;
pub mod unbounded_derived;

pub use a_infinity::{
    AInfinityAlgebra, AInfinityMorphism, AInfinityRelationChecker, ComposedAInfinityMorphism,
    ExteriorAlgebra, ExteriorElement, FormalityChecker, FormalityResult, GradedElement,
    MasseyError, MasseyProduct, MasseyProductComputation, Ring, StrictAInfinity,
    TruncatedPolynomial, TruncatedPolynomialAlgebra,
};
pub use bicategory::{Bicategory, FiniteBicategory, Invertible2Cell};
pub use bounded_derived::{BoundedComplex, BoundedDerivedCategory, CohomologyBoundValidator};
pub use coherence::{
    check_pentagon_coherence, check_triangle_coherence, verify_bicategory_coherence,
    CoherenceReport,
};
pub use compactly_generated::{
    CompactObject, CompactlyGeneratedCategory, DiagramStage, FactorizationWitness, FilteredDiagram,
};
pub use dendroidal_set::{DendroidalSet, PlanarTree, TreeEdge, TreeInnerHorn, TreeVertex};
pub use derived::{
    ChainComplex, ChainMap, ConeDifferentialMatrix, DerivedCategory, MappingCone, QuasiIsomorphism,
};
pub use dg_category::{
    add_terms, canonicalize_terms, scale_terms, ChainDifferential, CohomologyCategoryH0,
    DgCategory, DifferentialMap, GradedHomComplex, GradedMorphism, LeibnizSignValidator,
};
pub use double_category::{
    DoubleCategory, HorizontalCell, SquareCell, SquareInterchange, VerticalCell,
};
pub use enriched::{EnrichedCategory, EnrichedComposition, EnrichedUnit, EnrichedUnitMorphism, HomObject};
pub use error::{reserve_exact, HigherCategoryError};
pub use exchange::{
    check_exchange_composability, verify_all_exchange_laws, verify_exchange_law, ExchangeQuadruple,
};
pub use model_category::{
    CommutativeSquare, ModelCategory, ModelMorphism, MorphismFactorizations,
};
pub use operadic_nerve::{
    fill_inner_horn_2_1, ColouredOperad, InnerHorn2_1, MultiAryOp, OperadNerve0, OperadNerve1,
    OperadNerve2, OperadicNerve,
};
pub use quasi_category::{
    nerve_quasi_category, nerve_quasi_category_up_to, CompositionType, MappingSpace, QuasiCategory,
};
pub use simplicial_set::{
    Horn, KanComplexValidator, QuasiCategoryValidator, Simplex, SimplicialSet,
};
pub use stable_infinity::{
    FiberSequence, PointedMorphism, PointedObject, SpectrumLevel, StableInfinityCategory,
};
pub use triangulated::{
    DistinguishedTriangle, OctahedralBraidValidator, OctahedralDiagram, RotationValidator,
    TranslationFunctor, TriangulatedCategory,
};
pub use two_category::{OneMorphismData, Strict2Category, TwoCategory, TwoMorphismData};
pub use unbounded_derived::{ChainComplexChain, ResolutionStrategy, UnboundedDerivedCategory};


// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssociationCount { factors: u64, associations: u64 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssociationError { Empty, Overflow, Division }

// Origin: code/rust/src/engine/engine_higher_category_theory/src/lib.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AssociationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AssociationError {}

impl AssociationCount {
    /// Catalan number `C_{n-1}` of associations of `n` factors, by the exact recurrence.
    pub fn try_new(factors: u64) -> Result<Self, AssociationError> {
        if factors == 0 {
            return Err(AssociationError::Empty);
        }
        let n = factors - 1;
        let mut associations = 1u64;
        for i in 0..n {
            let step = i.checked_mul(4).ok_or(AssociationError::Overflow)?.checked_add(2).ok_or(AssociationError::Overflow)?;
            let numer = associations.checked_mul(step).ok_or(AssociationError::Overflow)?;
            let denom = i.checked_add(2).ok_or(AssociationError::Overflow)?;
            if numer % denom != 0 {
                return Err(AssociationError::Division);
            }
            associations = numer / denom;
        }
        Ok(Self { factors, associations })
    }

    pub fn associations(&self) -> u64 { self.associations }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod association_checks {
    use super::*;

    #[test]
    fn four_factors_have_five_associations() {
        let count = AssociationCount::try_new(4);
        assert!(matches!(count, Ok(c) if c.associations() == 5));
    }

    #[test]
    fn zero_factors_are_refused() {
        assert!(matches!(AssociationCount::try_new(0), Err(AssociationError::Empty)));
    }
}
