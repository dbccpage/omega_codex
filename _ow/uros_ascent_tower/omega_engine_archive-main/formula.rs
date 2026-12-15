#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    Sat,
    Unsat,
}

#[derive(Debug, Clone, Default)]
pub struct Clause(pub Vec<i32>);

#[derive(Debug, Clone, Default)]
pub struct ConstraintSystem {
    pub clauses: Vec<Clause>,
}
