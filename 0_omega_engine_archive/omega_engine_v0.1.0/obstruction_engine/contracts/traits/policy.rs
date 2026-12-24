use crate::obstruction_engine::contracts::contracts_contract::SubjectKind;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyId(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyVersion(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContextId(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attribute {
    pub key: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyContext {
    pub identifiers: Vec<ContextId>,
    pub attributes: Vec<Attribute>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ActionKind {
    ExecuteOperator,
    ExpandGraph,
    LiftDomain,
    MutateState,
    Terminate,
    Other(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyRequest {
    pub layer: SubjectKind,
    pub scope: &'static str,
    pub action: ActionKind,
    pub context: PolicyContext,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundEnforcement {
    Hard,
    Soft,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BoundValue(pub f64);

#[derive(Debug, Clone, PartialEq)]
pub struct BoundConstraint {
    pub target: ActionKind,
    pub limit: BoundValue,
    pub enforcement: BoundEnforcement,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PolicyDecision {
    Allowed,
    Forbidden(String),
    Bounded { bounds: Vec<BoundConstraint> },
    Terminating,
    RequiresEscalation(&'static str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyError {
    LayerViolation,
    UndeclaredContext,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConflictResolution {
    StrictPriority,
    MostRestrictive,
    LeastRestrictive,
}

pub trait Policy {
    fn id(&self) -> &PolicyId;
    fn version(&self) -> &PolicyVersion;
    fn governed_layers(&self) -> &'static [SubjectKind];

    /// Interprets a request to produce a decision classification.
    /// MUST be deterministic and total over declared scope.
    fn interpret(&self, request: &PolicyRequest) -> Result<PolicyDecision, PolicyError>;
}

pub struct PolicySet {
    pub policies: Vec<Box<dyn Policy>>,
    pub resolution: ConflictResolution,
}
