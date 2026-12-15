use std::fmt::Debug;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiagnosticSubject(pub &'static str);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceRef(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticSeverity {
    Info,
    Warning,
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticCode {
    StructuralViolation,
    InvariantMismatch,
    NumericalInstability,
    Other(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiagnosticFinding {
    pub code: DiagnosticCode,
    pub severity: DiagnosticSeverity,
    pub message: String,
    pub evidence: Vec<EvidenceRef>,
}

#[derive(Debug, Clone)]
pub struct DiagnosticMeasurement {
    pub label: &'static str,
    pub value: f64,
}

#[derive(Debug, Clone)]
pub struct DiagnosticResult {
    pub subject: DiagnosticSubject,
    pub findings: Vec<DiagnosticFinding>,
    pub measurements: Vec<DiagnosticMeasurement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticError {
    MeasurementFailed(&'static str),
    StateUnreadable,
}

/// A Diagnostic is a read-only AnalysisUnit that produces typed health reports 
/// about declared engine states or artifacts.
/// It must not mutate state, invoke heavy execution, schedule control flow, 
/// classify admissibility, or prescribe actions.
pub trait Diagnostic<Input> {
    type Output; // typically DiagnosticResult
    
    fn diagnose(&self, input: &Input) -> Result<Self::Output, DiagnosticError>;
}
