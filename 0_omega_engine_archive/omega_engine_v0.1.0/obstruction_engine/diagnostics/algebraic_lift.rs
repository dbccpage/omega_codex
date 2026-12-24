//! Algebraic lift diagnostics.
//!
//! Signal-only.
//! MUST NOT be used for candidate acceptance, reward, ranking, or descent.
//! Lift acceptance is governed only by:
//! - CausalLightCone
//! - ΔV(P) > 0
//! - evaluate_candidate_step using Φ₁ and Ξ

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlgebraicLiftDiagnostic {
    pub structure_type: AlgebraicStructureKind,
    pub signature: Vec<OperationSignature>,
    pub identities: Vec<AlgebraicIdentity>,
    pub is_homomorphism: bool,
    pub kernel_signature: Option<String>,
    pub image_signature: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AlgebraicStructureKind {
    Magma,
    Semigroup,
    Monoid,
    Group,
    AbelianGroup,
    Ring,
    CommutativeRing,
    Field,
    Module,
    VectorSpace,
    Algebra,
    LieAlgebra,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OperationSignature {
    pub name: String,
    pub arity: u32,
    pub symbol: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlgebraicIdentity {
    pub name: String,
    pub lhs: String,
    pub rhs: String,
}

#[deprecated(note = "Use AlgebraicLiftDiagnostic; this is signal-only.")]
pub type AlgebraicLiftResult = AlgebraicLiftDiagnostic;
