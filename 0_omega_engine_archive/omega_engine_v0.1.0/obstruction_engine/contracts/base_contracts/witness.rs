use crate::obstruction_engine::contracts::base_contracts::kinds::{
    BaseType, LambdaKind, ReducerKind, TransformKind,
};
use crate::obstruction_engine::contracts::traits::operator::{LambdaOp, ReducerOp, TransformOp};
use serde::Serialize;

// ─── Test-side capability traits ─────────────────────────────

pub trait HasPhi {
    fn phi(&self) -> f64;
}

pub trait SampleState: Sized {
    fn samples() -> Vec<Self>;
}

pub trait HasDimension {
    fn dimension(&self) -> usize;
}

// ─── Lambda witness ──────────────────────────────────────────
//
// Tests Φ-monotonicity for endomorphic lambdas (S → S).
// For heterogeneous lambdas (S → T), use a domain-specific witness
// that knows how to compare Φ across different BaseTypes.

pub fn assert_lambda_phi_non_increasing<T, S>()
where
    T: Default + LambdaKind + LambdaOp<S, S>,
    S: BaseType + HasPhi + SampleState,
{
    let op = T::default();

    for sample in S::samples() {
        let before = sample.phi();
        let after = op.apply(&sample).expect("Lambda must yield a result").phi();

        assert!(
            after <= before,
            "lambda increased phi: before={}, after={}",
            before,
            after
        );
    }
}

// ─── Reducer witness ─────────────────────────────────────────
//
// Tests idempotence: apply(apply(x)) == apply(x).
// This is empirical over samples, not a proof.

pub fn assert_reducer_idempotent<T, S>()
where
    T: Default + ReducerKind + ReducerOp<S>,
    S: BaseType + SampleState + PartialEq + core::fmt::Debug,
{
    let op = T::default();

    for sample in S::samples() {
        let once = op.apply(&sample).expect("Reducer must yield a result");
        let twice = op.apply(&once).expect("Reducer must yield a result");

        assert_eq!(once, twice, "reducer is not idempotent");
    }
}

// ─── Transform witness ──────────────────────────────────────
//
// Tests determinism: applying the same transform to the same input
// must produce the same output every time.
//
// This replaces the previous `assert_transform_preserves_dimension`
// which was semantically wrong — transforms are Structure=Transforming,
// not Structure=Preserving.  Dimension preservation is a Lambda invariant.

pub fn assert_transform_deterministic<T, S>()
where
    T: Default + TransformKind + TransformOp<S>,
    S: BaseType + SampleState + PartialEq + core::fmt::Debug + Clone,
{
    let op = T::default();

    for sample in S::samples() {
        let first = op.apply(&sample).expect("Transform must yield a result");
        let second = op.apply(&sample).expect("Transform must yield a result");

        assert_eq!(first, second, "transform is not deterministic",);
    }
}

/// Deprecated alias for backward compatibility with macros.
#[deprecated(
    note = "renamed to assert_transform_deterministic (dimension preservation is a Lambda invariant, not a Transform one)"
)]
pub fn assert_transform_preserves_dimension<T, S>()
where
    T: Default + TransformKind + TransformOp<S>,
    S: BaseType + HasDimension + SampleState,
{
    // Preserved for compilation of existing macros.
    // The real witness is assert_transform_deterministic.
    let op = T::default();

    for sample in S::samples() {
        let before = sample.dimension();
        let after = op
            .apply(&sample)
            .expect("Transform must yield a result")
            .dimension();

        assert_eq!(
            before, after,
            "transform altered structural dimension: before={}, after={}",
            before, after
        );
    }
}

// ─── Witness production traits ───────────────────────────────

pub trait ValidationWitness: core::fmt::Debug + Send + Sync + Serialize + 'static {
    fn property(&self) -> &'static str;
}

pub trait WitnessProducer<S> {
    type Witness: ValidationWitness;
    fn produce(subject: &S) -> Self::Witness;
}
