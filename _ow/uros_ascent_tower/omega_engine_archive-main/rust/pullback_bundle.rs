use std::marker::PhantomData;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PullbackTransitionRef {
    pub source: (usize, usize),
    pub target: (usize, usize),
    pub transition_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PullbackBundle<F> {
    base: Vec<(usize, usize)>,
    transitions: Vec<PullbackTransitionRef>,
    _marker: PhantomData<F>,
}

impl<F> PullbackBundle<F> {
    pub fn new(base: Vec<(usize, usize)>, transitions: Vec<PullbackTransitionRef>) -> Self {
        Self {
            base,
            transitions,
            _marker: PhantomData,
        }
    }

    pub fn base(&self) -> &[(usize, usize)] {
        &self.base
    }

    pub fn transitions(&self) -> &[PullbackTransitionRef] {
        &self.transitions
    }
}
