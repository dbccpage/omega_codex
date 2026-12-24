/// Read-only diagnostics for logical and semantic constraint checks.
/// Must not influence candidate acceptance or rejection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstraintDiagnostics {
    pub sat_valid: bool,
    pub semantic_valid: bool,
}

pub struct ConstraintObserver;

impl ConstraintObserver {
    pub fn observe(sat_valid: bool, semantic_valid: bool) -> ConstraintDiagnostics {
        ConstraintDiagnostics {
            sat_valid,
            semantic_valid,
        }
    }
}
