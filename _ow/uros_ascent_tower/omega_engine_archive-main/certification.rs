#[derive(Debug, Clone, PartialEq)]
pub enum SolverCertainty {
    ExactCertified,
    ConvexConverged,
    HeuristicCandidate,
    Failed,
}

#[derive(Debug, Clone)]
pub struct DualCertificate {
    pub feasible: bool,      // ||Bᵀp||∞ <= tol
    pub box_feasible: bool,  // ||p||∞ <= 1
    pub complementary: bool, // p_e = sign(h_e) on support
    pub duality_gap: f64,
}

#[derive(Debug, Clone)]
pub struct Certificate {
    pub monotone: bool,
    pub reconstructed: bool,
    pub dual_feasible: bool,
    pub kkt_satisfied: bool,
    pub constraints_valid: bool,
    pub density_valid: Option<bool>,
    pub certificate_valid: bool,
}

#[derive(Debug, Clone)]
pub struct SolverDiagnostics {
    pub iteration_count: usize,
    pub dual_objective: f64,
    pub primal_objective: f64,
    pub convergence_flag: bool,
}

#[derive(Debug, Clone)]
pub struct PhiSolveReport {
    pub solver_id: &'static str,
    pub phi_before: f64,
    pub phi_after: f64,
    pub delta_exact: Vec<f64>,
    pub delta_irr: Vec<f64>,
    pub potential: Vec<f64>,
    pub certificate: Certificate,
    pub diagnostics: SolverDiagnostics,
}

use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::solver_error::SolverError;
use std::sync::Arc;

#[derive(Debug, Clone)]
pub struct PhiProblem {
    pub delta: Vec<f64>,
    pub topology: Arc<FinitePosetGraph>,
}

pub trait CertifiedPhiSolver {
    type Input;
    type Output;

    fn id(&self) -> &'static str;
    fn solve(&self, input: &Self::Input) -> Result<Self::Output, SolverError>;
    fn verify(&self, input: &Self::Input, output: &Self::Output) -> Certificate;
}

pub trait PhiCandidateGenerator {
    fn propose(&self, problem: &PhiProblem) -> Vec<f64>;
}

pub trait PhiRefiner {
    fn refine(&self, report: &PhiSolveReport) -> PhiSolveReport;
}

pub trait ConstraintGate {
    fn check(&self, report: &PhiSolveReport) -> bool;
}

pub struct EliteSolverStack {
    pub scout: Option<Box<dyn PhiCandidateGenerator>>,
    pub verifier: Box<dyn CertifiedPhiSolver<Input = PhiProblem, Output = PhiSolveReport>>,
    pub refiner: Option<Box<dyn PhiRefiner>>,
    pub gates: Vec<Box<dyn ConstraintGate>>,
}
