use super::sealed::Sealed;

// ─── Data carriers ───────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaRef(pub &'static str);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationWitness {
    pub validation_id: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationViolation {
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MutabilityMode {
    Immutable,
    Controlled {
        allowed_fields: &'static [&'static str],
    },
}

pub trait BaseType: Sealed {
    fn schema() -> &'static SchemaRef;
    fn validate(&self) -> Result<ValidationWitness, ValidationViolation>;
}

// ─── Operator kinds ──────────────────────────────────────────
//
// Names match `schema::Kind` enum variants exactly.
// If you add a kind here, add a matching variant there.

pub trait LambdaKind: Sealed {}
pub trait ReducerKind: Sealed {}
pub trait TransformKind: Sealed {}
pub trait AdapterKind: Sealed {}

// ─── Observation / governance kinds ──────────────────────────

pub trait ValidationKind: Sealed {} // schema: ValidationUnit
pub trait AnalysisUnitKind: Sealed {} // schema: AnalysisUnit
pub trait MetaKind: Sealed {} // schema: MetaRule
pub trait AlgebraLawKind: Sealed {} // schema: AlgebraLaw

pub trait AlgebraLaw: AlgebraLawKind + Sealed {
    const DESCRIPTOR: crate::obstruction_engine::contracts::contracts_contract::AlgebraLawDescriptor;
    
    fn descriptor(&self) -> &'static crate::obstruction_engine::contracts::contracts_contract::AlgebraLawDescriptor {
        &Self::DESCRIPTOR
    }
    
    fn failure_modes(&self) -> &'static [crate::obstruction_engine::contracts::contracts_contract::AlgebraFailureMode];
}

// ─── Execution kinds ─────────────────────────────────────────

pub trait EngineKind: Sealed {}
pub trait PipelineKind: Sealed {}
pub trait RuntimeKind: Sealed {}
pub trait ActionExecutorKind: Sealed {}

// ─── Artifact kinds ──────────────────────────────────────────

pub trait TraceKind: Sealed {}
pub trait PolicyArtifactKind: Sealed {}

// ─── Law-bearing policy ──────────────────────────────────────
//
// Only these kinds may carry a LawBlock in the contract schema:
//   Lambda, Reducer, Transform, Engine, ActionExecutor
//
// The following kinds MUST NOT declare laws:
//   BaseType, Adapter, AlgebraLaw, ValidationUnit, AnalysisUnit,
//   MetaRule, Pipeline, Runtime, TraceArtifact, PolicyArtifact
