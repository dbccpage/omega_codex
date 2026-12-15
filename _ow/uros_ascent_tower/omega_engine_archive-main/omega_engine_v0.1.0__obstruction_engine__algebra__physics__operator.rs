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
