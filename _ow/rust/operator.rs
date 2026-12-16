// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__traits__operator.rs bytes=2681 sha256=ce2b4054b7670681736a1456a04105aef395d0876c286d1046cc8ede226fa044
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__traits__operator.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__operator.rs bytes=644 sha256=efbc6bc950935b026e4e91e57a8871bc8f51e5dd7cb5eeab10279d33482cb4b4
// # Operator Interface
//
// Provides the runtime execution trait for operators processed by Meta-00.

use crate::obstruction_engine::types::obstruction::Obstruction;

/// Exact categorization of operator types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatorKind {
    Lambda,
    Reducer,
    Transform,
}

/// Typed failure for operator application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperatorFailure {
    ComputationFailed,
    DomainMismatch,
}

pub trait Operator {
    fn kind(&self) -> OperatorKind;
    fn apply(&self, obs: Obstruction) -> Result<Obstruction, OperatorFailure>;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__operator.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__operator.rs bytes=285 sha256=423b0d48d541221ff945a49c814f18ab3982a4b10fcada78975b69de2a2dbf8a
//! Operator structures

pub trait LinearOperator<State> {
    fn apply(&self, state: &State) -> State;
}

pub trait SelfAdjointOperator {
    fn is_self_adjoint(&self) -> bool;
}

pub trait ProjectionOperator: SelfAdjointOperator {
    fn is_idempotent(&self) -> bool;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__operator.rs
