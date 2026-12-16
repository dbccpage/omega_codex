pub trait OperatorIdentity: Send + Sync {
    fn name(&self) -> &'static str;
}

pub trait LambdaKind: OperatorIdentity {}
pub trait ReducerKind: OperatorIdentity {}
pub trait TransformKind: OperatorIdentity {}

pub trait StrictLambdaContract: LambdaKind {}
pub trait StrictReducerContract: ReducerKind {}
pub trait StrictTransformContract: TransformKind {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InvariantId(pub &'static str);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ReductionMeasureId(pub &'static str);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CanonicalFormId(pub &'static str);

pub struct ReducerLaw {
    pub reduction_measure: ReductionMeasureId,
    pub preserved_invariants: &'static [InvariantId],
    pub canonical_form: Option<CanonicalFormId>,
}
