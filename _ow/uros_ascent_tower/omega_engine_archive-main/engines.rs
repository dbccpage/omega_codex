pub trait SearchEngine<S, C> {
    fn expand(&self, state: &S) -> Vec<C>;
}

pub trait SolverEngine<I, O> {
    fn solve(&self, input: &I) -> Result<O, String>;
}

pub trait OperatorCompositionEngine<S, Op> {
    fn compose_once(&self, state: &S, ops: &[Op]) -> Vec<S>;
}
