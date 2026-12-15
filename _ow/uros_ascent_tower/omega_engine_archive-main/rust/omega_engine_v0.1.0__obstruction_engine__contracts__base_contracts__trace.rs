/// Marker for any runtime trace output that can be serialized and replayed.
pub trait TraceArtifact: Clone {}

/// Marker for trace artifacts that must not be mutated after emission.
/// All concrete trace wrappers implement this by default.
pub trait ImmutableTrace: TraceArtifact {}

/// Marker for analysis unit output artifacts.
pub trait AnalysisArtifact {}

/// Marker for policy unit decision artifacts.
pub trait DecisionArtifact {}

/// Marker for action executor result artifacts.
pub trait ActionResultArtifact {}

// ─── Concrete trace wrappers ─────────────────────────────────

/// Sequential trace: an ordered list of step records.
#[derive(Clone)]
pub struct StepTrace<T> {
    pub steps: Vec<T>,
}
impl<T: Clone> TraceArtifact for StepTrace<T> {}
impl<T: Clone> ImmutableTrace for StepTrace<T> {}

/// Layered trace: a flat collection of layer records.
/// Not hierarchical — use nested `StepTrace<StepTrace<T>>` for true nesting.
#[derive(Clone)]
pub struct LayeredTrace<T> {
    pub layers: Vec<T>,
}
impl<T: Clone> TraceArtifact for LayeredTrace<T> {}
impl<T: Clone> ImmutableTrace for LayeredTrace<T> {}

/// Sentinel trace for engine/pipeline stages that produce no trace output.
/// Does not bypass artifact guarantees — it is the explicit "nothing to trace" marker.
#[derive(Clone)]
pub struct VoidTrace;
impl TraceArtifact for VoidTrace {}
impl ImmutableTrace for VoidTrace {}
