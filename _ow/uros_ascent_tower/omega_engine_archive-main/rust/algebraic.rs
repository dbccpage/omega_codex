pub trait AlgebraicStructure {}

pub trait NonDecisionAlgebraic {}

pub trait LawWitness {
    fn holds(&self) -> bool;
}
