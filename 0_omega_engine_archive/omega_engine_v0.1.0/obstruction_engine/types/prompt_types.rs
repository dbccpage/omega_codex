use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EpistemicPriority {
    Fluency = 1,
    Clarity = 2,
    InvariantConsistency = 3,
    Testability = 4,
    Truth = 5,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum RoundPhase {
    ManifoldIdentification,
    StructuredExpansion,
    AdversarialStressTest,
    ConvergenceOrTermination,
    FinalEpistemicSieve,
}
