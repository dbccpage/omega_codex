//! Categorical lift diagnostics.
//!
//! Signal-only. MUST NOT be used for candidate acceptance,
//! ranking, reward, pruning, or descent.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CategoricalLiftDiagnostic {
    pub source_category: String,
    pub target_category: String,
    pub functor_type: FunctorType,
    pub is_faithful: bool,
    pub is_full: bool,
    pub natural_transformations: Vec<NaturalTransformationInfo>,
    pub adjunction: Option<AdjunctionInfo>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FunctorType {
    Covariant,
    Contravariant,
    Bifunctor,
    Profunctor,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NaturalTransformationInfo {
    pub name: String,
    pub source_functor: String,
    pub target_functor: String,
    pub is_isomorphism: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AdjunctionInfo {
    pub left_adjoint: String,
    pub right_adjoint: String,
    pub unit: String,
    pub counit: String,
}

#[deprecated(note = "Use CategoricalLiftDiagnostic; diagnostics only.")]
pub type CategoricalLiftResult = CategoricalLiftDiagnostic;
