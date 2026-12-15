use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::traits::operator_identity::{
    LambdaKind, ReducerKind, ReducerLaw, TransformKind,
};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::failure_transform::TransformFailure;

/// Lambda: pure morphism `S → T`.
///
/// ## Hard Engine Isolation Rule
/// A Lambda must NOT contain loops for search, candidate exploration, heuristics, or
/// convergence. If it does, it is Engine logic, not an Operator.
///
/// ## Law triple (enforced by `StrictLambdaContract`)
/// - **Phi:** NonIncreasing — `Φ(output) ≤ Φ(input)`
/// - **Structure:** Preserving — domain structure is maintained
/// - **Effect:** Pure — no hidden mutable runtime state, perfectly deterministic
pub trait LambdaOp<S: BaseType, T: BaseType>: LambdaKind {
    fn apply(&self, input: &S) -> Result<T, LambdaFailure>;
}

/// Reducer: idempotent structure-shrinking endomorphism `S → S`.
///
/// ## Hard Engine Isolation Rule
/// A Reducer must NOT sort, rank policies, or iteratively converge via arbitrary loops.
/// It strictly deflates domain structures.
///
/// ## Law triple (enforced by `StrictReducerContract`)
/// - **Phi:** Reducing — `Φ(output) < Φ(input)` (strictly decreases)
/// - **Structure:** Reductive — structural complexity is deflated
/// - **Effect:** Pure — no hidden mutable runtime state, perfectly deterministic
/// - **Idempotent:** `apply(apply(x)) == Ok(apply(x))` or essentially a single static execution.
pub trait ReducerOp<S: BaseType>: ReducerKind {
    fn apply(&self, input: &S) -> Result<S, ReducerFailure>;

    /// Returns the static law definition characterizing this reducer's invariants, reduction measure, and canonical form goals.
    fn law(&self) -> &'static ReducerLaw;
}

/// Transform: pure endomorphism `S → S` with unrestricted phi.
///
/// ## Hard Engine Isolation Rule
/// A Transform may change encoding representations but must NOT act as an `Adapter` changing
/// interface modes. It must NOT own optimization orchestration internally.
///
/// ## Law triple (enforced by `StrictTransformContract`)
/// - **Phi:** Unrestricted — may increase, decrease, or preserve Φ
/// - **Structure:** Transforming — may reorganize internal structure
/// - **Effect:** Pure — no hidden mutable runtime state, perfectly deterministic
pub trait TransformOp<S: BaseType>: TransformKind {
    fn apply(&self, input: &S) -> Result<S, TransformFailure>;
}
