use super::kinds::{
    AlgebraLawKind, LambdaKind, MetaKind, ReducerKind, TransformKind, ValidationKind,
};

// ─── Law axis traits ─────────────────────────────────────────

pub trait PhiLaw {}
pub trait StructureLaw {}
pub trait EffectLaw {}

// ─── Phi tokens ──────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NonIncreasing;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reducing;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unrestricted;

impl PhiLaw for NonIncreasing {}
impl PhiLaw for Reducing {}
impl PhiLaw for Unrestricted {}

// ─── Structure tokens ────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Preserving;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reductive;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Transforming;

impl StructureLaw for Preserving {}
impl StructureLaw for Reductive {}
impl StructureLaw for Transforming {}

// ─── Effect tokens ───────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pure;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReadOnly;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stateful;

impl EffectLaw for Pure {}
impl EffectLaw for ReadOnly {}
impl EffectLaw for Stateful {}

// ─── Strict operator law contracts ──────────────────────────
//
// These enforce exact law combinations at the type level.
// If a type implements StrictLambdaContract, the compiler
// guarantees its laws are NonIncreasing / Preserving / Pure.

/// Lambda: phi must not increase, structure must preserve, effect must be pure.
pub trait StrictLambdaContract: LambdaKind {
    type Phi: PhiLaw;
    type Structure: StructureLaw;
    type Effect: EffectLaw;
}

impl<T> StrictLambdaContract for T
where
    T: LambdaKind,
{
    type Phi = NonIncreasing;
    type Structure = Preserving;
    type Effect = Pure;
}

/// Reducer: phi must reduce, structure must be reductive, effect must be pure, idempotent.
pub trait StrictReducerContract: ReducerKind {
    type Phi: PhiLaw;
    type Structure: StructureLaw;
    type Effect: EffectLaw;
    const IDEMPOTENT: bool;
}

impl<T> StrictReducerContract for T
where
    T: ReducerKind,
{
    type Phi = Reducing;
    type Structure = Reductive;
    type Effect = Pure;
    const IDEMPOTENT: bool = true;
}

/// Transform: phi is unrestricted, structure must be transforming, effect must be pure.
pub trait StrictTransformContract: TransformKind {
    type Phi: PhiLaw;
    type Structure: StructureLaw;
    type Effect: EffectLaw;
}

impl<T> StrictTransformContract for T
where
    T: TransformKind,
{
    type Phi = Unrestricted;
    type Structure = Transforming;
    type Effect = Pure;
}

// ─── Strict non-operator contracts ──────────────────────────

/// Meta: stateless observer. No phi law, no structure law, effect=ReadOnly.
/// A Meta observes, classifies, or governs operators — it never executes them.
pub trait StrictMetaContract: MetaKind {
    type Effect: EffectLaw;
    const STATELESS: bool;
    const OPERATOR_EXECUTION_FORBIDDEN: bool;
    const RUNTIME_ORCHESTRATION_FORBIDDEN: bool;
}

impl<T> StrictMetaContract for T
where
    T: MetaKind,
{
    type Effect = ReadOnly;
    const STATELESS: bool = true;
    const OPERATOR_EXECUTION_FORBIDDEN: bool = true;
    const RUNTIME_ORCHESTRATION_FORBIDDEN: bool = true;
}

/// Validation: read-only inspector. No phi law, no structure law, effect=ReadOnly.
/// A Validation unit reads a subject and emits a witness or violation set.
/// It must NOT mutate the subject, execute operators, or hold hidden state.
pub trait StrictValidationContract: ValidationKind {
    type Effect: EffectLaw;
    const READ_ONLY: bool;
    const MUTATION_FORBIDDEN: bool;
    const TYPED_OUTPUT_REQUIRED: bool;
}

impl<T> StrictValidationContract for T
where
    T: ValidationKind,
{
    type Effect = ReadOnly;
    const READ_ONLY: bool = true;
    const MUTATION_FORBIDDEN: bool = true;
    const TYPED_OUTPUT_REQUIRED: bool = true;
}

/// Algebra: non-executable declarative law specification.
/// An AlgebraLaw defines composition rules, invariants, and admissibility.
/// It must NOT carry a LawBlock (it IS the law layer), execute anything,
/// hold state, or reference runtime concepts.
pub trait StrictAlgebraContract: AlgebraLawKind {
    const DECLARATIVE_ONLY: bool;
    const NO_EXECUTION: bool;
    const NO_HIDDEN_STATE: bool;
    const NO_RUNTIME_DEPENDENCY: bool;
}

impl<T> StrictAlgebraContract for T
where
    T: AlgebraLawKind,
{
    const DECLARATIVE_ONLY: bool = true;
    const NO_EXECUTION: bool = true;
    const NO_HIDDEN_STATE: bool = true;
    const NO_RUNTIME_DEPENDENCY: bool = true;
}
