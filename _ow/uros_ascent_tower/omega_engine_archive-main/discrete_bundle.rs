use std::marker::PhantomData;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TransitionId(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionRef {
    pub source: usize,
    pub target: usize,
    pub transition_id: TransitionId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscreteBundle<F> {
    pub base: Vec<usize>,
    pub fiber_dim: usize,
    pub transitions: Vec<TransitionRef>,
    pub _marker: PhantomData<F>,
}
