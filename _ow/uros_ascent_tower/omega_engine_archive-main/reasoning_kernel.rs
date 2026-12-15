use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReasoningProblem {
    pub givens: Vec<String>,
    pub goal: String,
}

impl Sealed for ReasoningProblem {}
impl BaseType for ReasoningProblem {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReasoningFrame {
    pub givens: Vec<String>,
    pub goal: String,
    pub tokens: Vec<String>,
    pub entities: Vec<String>,
    pub quantities: Vec<i64>,
    pub domains: Vec<ReasoningDomain>,
    pub subgoals: Vec<String>,
    pub operator_plan: Vec<ReasoningOperatorCall>,
    pub lemmas: Vec<String>,
    pub cases: Vec<String>,
    pub contradictions: Vec<String>,
    pub analogies: Vec<String>,
    pub trace: Vec<String>,
}

impl ReasoningFrame {
    pub fn from_problem(problem: &ReasoningProblem) -> Self {
        Self {
            givens: problem.givens.clone(),
            goal: problem.goal.clone(),
            tokens: Vec::new(),
            entities: Vec::new(),
            quantities: Vec::new(),
            domains: Vec::new(),
            subgoals: Vec::new(),
            operator_plan: Vec::new(),
            lemmas: Vec::new(),
            cases: Vec::new(),
            contradictions: Vec::new(),
            analogies: Vec::new(),
            trace: vec!["frame_initialized".to_string()],
        }
    }
}

impl Sealed for ReasoningFrame {}
impl BaseType for ReasoningFrame {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReasoningDomain {
    Algebra,
    Geometry,
    Calculus,
    Probability,
    Logic,
    Algorithms,
    Physics,
    Language,
    Planning,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReasoningOperatorCall {
    pub lambda_id: u16,
    pub name: &'static str,
    pub role: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReasoningAnswer {
    pub conclusion: String,
    pub support: Vec<String>,
    pub unresolved: Vec<String>,
    pub trace: Vec<String>,
}

impl Sealed for ReasoningAnswer {}
impl BaseType for ReasoningAnswer {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
