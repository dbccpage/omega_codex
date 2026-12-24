pub trait SearchPolicy<S, C> {
    fn propose(&mut self, state: &S, candidates: Vec<C>) -> Vec<C>;
}

pub enum ReasoningMode {
    LawfulDescent,
    PolicyGuidedProposal,
}
