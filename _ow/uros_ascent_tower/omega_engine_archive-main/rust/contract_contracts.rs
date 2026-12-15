//! # Contracts Contract — Rust-side enforcement

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubjectKind {
    BaseType,
    Lambda,
    Reducer,
    Transform,
    Adapter,
    AlgebraLaw,
    Engine,
    MetaRule,
    AnalysisUnit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    None,
    Domain { domain: &'static str },
    DomainCodomain { domain: &'static str, codomain: &'static str },
    SourceTarget { source: &'static str, target: &'static str },
    Carrier { carrier: &'static str },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guarantee {
    Deterministic,
    Pure,
    ReadOnly,
    SameDomain,

    PhiNonIncreasing,
    Idempotent,
    BoundedComputation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prohibition {
    NoSearch,
    NoMutation,
    NoHiddenState,
    NoRuntimeExecution,
    NoExternalEffects,
    NoHeuristics,
    NoTraversal,
    NoOptimization,
    NoOperatorSimulation,
    NoImplicitCoercion,
    NoPolicyInference,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Admissibility {
    pub explicit: bool,
    pub hidden_state_forbidden: bool,
    pub mixed_roles_forbidden: bool,
    pub domain_restricted: bool,
    pub parameter_restricted: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractInstance {
    pub id: &'static str,
    pub name: &'static str,
    pub subject_kind: SubjectKind,
    pub boundary: Boundary,
    pub schema_ref: Option<&'static str>,
    pub implementation_ref: &'static str,
    pub guarantees: &'static [Guarantee],
    pub prohibitions: &'static [Prohibition],
    pub witnesses: &[],
    admissibility: Admissibility,
    pub details: ContractDetails,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConversionSemantics {
    Preserving,
    Lossy,
    Partial,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhiBehavior {
    Preserving,
    DeclaredChange,
    Undefined,
}

#[derive(Debug, Clone, Copy)]
pub struct SemanticBasis {
    pub equivalence_relation: &'static str,
    pub invariant_set: &'static [&'static str],
}

#[derive(Debug, Clone, Copy)]
pub struct DomainConstraint {
    pub predicate: &'static str,
    pub witness: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub struct LossProfile {
    pub reversible: bool,
    pub information_loss_basis: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub struct AdapterDetails {
    pub semantics: ConversionSemantics,
    pub semantic_basis: Option<SemanticBasis>,
    pub invariants_preserved: &'static [&'static str],
    pub invariants_dropped: &'static [&'static str],
    pub phi_behavior: PhiBehavior,
    pub loss_profile: Option<LossProfile>,
    pub domain_constraint: Option<DomainConstraint>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EqualityNotion {
    Structural,
    Semantic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssociativityMode {
    Strict,
    OrderedOnly,
    NotApplicable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosureMode {
    Typed,
    Partial,
    ForbiddenAcrossBoundary,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NormalizationStatus {
    None,
    UniqueCanonicalForm,
    NonUniqueCanonicalForm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhiCompatibility {
    NonIncreasing,
    StrictlyReducing,
    Unconstrained,
    PreservedAcrossAdapter,
    NotApplicable,
}

#[derive(Debug, Clone, Copy)]
pub struct AlgebraDetails {
    pub carrier_domain: &'static str,
    pub equality: EqualityNotion,
    pub has_identity: bool,
    pub associativity: AssociativityMode,
    pub closure: ClosureMode,
    pub normalization: NormalizationStatus,
    pub phi_compatibility: PhiCompatibility,
    pub adapter_required_on_repr_change: bool,
    pub implicit_coercion_forbidden: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransformParameterConstraint {
    /// Disallows parameters that degenerate into a native identity mapping, ensuring 
    /// the transform functionally mutates the domain.
    CanonicalIdentityExclusion,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReducerParameterConstraint {
    ExcludesTerminalCollapse,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LambdaParameterConstraint {
    PreservesFiberDimension,
}

#[derive(Debug, Clone, Copy)]
pub struct TransformDetails {
    pub parameter_constraints: &'static [TransformParameterConstraint],
}

#[derive(Debug, Clone, Copy)]
pub struct ReducerDetails {
    pub parameter_constraints: &'static [ReducerParameterConstraint],
}

#[derive(Debug, Clone, Copy)]
pub struct LambdaDetails {
    pub parameter_constraints: &'static [LambdaParameterConstraint],
}

#[derive(Debug, Clone, Copy)]
pub enum ContractDetails {
    None,
    Adapter(AdapterDetails),
    Algebra(AlgebraDetails),
    Transform(TransformDetails),
    Reducer(ReducerDetails),
    Lambda(LambdaDetails),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RejectionMode {
    InvalidContract,
    MissingIdentity,
    MissingBoundary,
    MissingGuarantee,
    MissingProhibition,
    MixedClassification,
    HiddenEffect,
    NonExecutableSpecViolation,
    MissingImplementationRef,
}


#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractViolation {
    pub mode: RejectionMode,
    pub message: &'static str,
}


