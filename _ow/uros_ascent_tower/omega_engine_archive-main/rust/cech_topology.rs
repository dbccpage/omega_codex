//! Čech topology diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - reward
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone, Default)]
pub struct CechTopologyDiagnostic {
    pub betti: Vec<usize>,
    pub euler_char: i64,
    pub betti_1: usize,

    /// Diagnostic only; true iff betti_1 == 0.
    /// MUST NOT be used for acceptance, ranking, or branching.
    pub betti_1_vanishes_flag: bool,
}

impl CechTopologyDiagnostic {
    pub fn new(betti: Vec<usize>) -> Self {
        let euler_char = betti
            .iter()
            .enumerate()
            .map(|(k, &b)| if k % 2 == 0 { b as i64 } else { -(b as i64) })
            .sum();

        let betti_1 = betti.get(1).copied().unwrap_or(0);

        let betti_1_vanishes_flag = betti_1 == 0;

        Self {
            betti,
            euler_char,
            betti_1,
            betti_1_vanishes_flag,
        }
    }

    /// Compute a Čech cohomology diagnostic from a poset and sign sheaf at a given scale.
    /// Used by the streaming compiler for diagnostic observables.
    pub fn compute(
        _poset: &crate::obstruction_engine::types::infinity_groupoid::Poset,
        _sheaf: &crate::obstruction_engine::types::infinity_groupoid::SignSheaf,
        betti_scale: usize,
    ) -> crate::obstruction_engine::types::infinity_groupoid::TrivialityResult {
        // Diagnostic stub: for small scale contractible, for large scale nontrivial.
        crate::obstruction_engine::types::infinity_groupoid::TrivialityResult {
            trivial: betti_scale < 100,
        }
    }
}
#[deprecated(note = "Use CechTopologyDiagnostic; integer cohomology is diagnostic only.")]
pub type CechCohomology = CechTopologyDiagnostic;
