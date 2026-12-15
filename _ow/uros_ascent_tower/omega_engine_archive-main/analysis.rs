use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::trace::{
    ActionResultArtifact, AnalysisArtifact, DecisionArtifact,
};

/// ValidationUnit: read-only typed checker over a BaseType subject.
///
/// Evaluates whether a declared property or invariant holds.
/// Must NOT mutate the subject, execute operators, or hold hidden state.
///
/// ## Law enforcement
/// See `StrictValidationContract` in `law.rs`:
/// - Effect = ReadOnly
/// - READ_ONLY = true
/// - MUTATION_FORBIDDEN = true
/// - TYPED_OUTPUT_REQUIRED = true
pub trait ValidationUnit<T>
where
    T: BaseType,
{
    type Output;
    type Error;

    fn validate(&self, subject: &T) -> Result<Self::Output, Self::Error>;
}

/// AnalysisUnit: read-only computational unit producing typed metrics.
///
/// Measures, decomposes, validates, or summarizes artifacts.
/// Must NOT mutate state, execute operators, or govern runtime flow.
///
/// See `analysis_contract.md` for the full contract specification.
pub trait AnalysisUnit<T> {
    type Output: AnalysisArtifact;
    type Error;

    fn analyze(&self, subject: &T) -> Result<Self::Output, Self::Error>;
}

/// MetaRule: stateless observer over operators and structural artifacts.
///
/// Inspects, classifies, or governs operators — never executes them.
/// Must NOT mutate runtime state, apply operators, or orchestrate execution.
///
/// ## Law enforcement
/// See `StrictMetaContract` in `law.rs`:
/// - Effect = ReadOnly
/// - STATELESS = true
/// - OPERATOR_EXECUTION_FORBIDDEN = true
/// - RUNTIME_ORCHESTRATION_FORBIDDEN = true
pub trait MetaRule<I> {
    type Output;
    type Error;

    fn evaluate(&self, input: &I) -> Result<Self::Output, Self::Error>;
}

/// PolicyUnit: decision-maker consuming analysis/validation output.
///
/// Takes computed observations and emits typed governance decisions.
/// Must produce a `DecisionArtifact`, not raw prose.
pub trait PolicyUnit<T> {
    type Output: DecisionArtifact;
    type Error;

    fn decide(&self, input: &T) -> Result<Self::Output, Self::Error>;
}

/// ActionExecutor: mutable executor carrying out policy decisions.
///
/// The only trait in this file that takes `&mut self` — it is the
/// explicit mutation boundary. All state changes flow through here.
pub trait ActionExecutor<T> {
    type Output: ActionResultArtifact;
    type Error;

    fn execute(&mut self, decision: &T) -> Result<Self::Output, Self::Error>;
}
