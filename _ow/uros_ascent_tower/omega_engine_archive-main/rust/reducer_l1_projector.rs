use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::analysis::measurement::irreducible_representative;
use crate::obstruction_engine::kernel::morphism_trait::Morphism;
use crate::obstruction_engine::operators::reducers::reducer::Reducer;
use crate::obstruction_engine::types::Obstruction;

/// L¹ Projector: Π₁ : C¹ → C¹ / im(d₀)
///
/// Canonical Φ₁ reducer. Projects an obstruction δ onto its
/// irreducible representative in the quotient C¹ / im(d₀).
///
/// Invariant: idempotent — Π₁(Π₁(δ)) = Π₁(δ)
/// Invariant: non-expansive — ||Π₁(δ)||₁ ≤ ||δ||₁
pub struct L1Projector;

impl L1Projector {
    /// Fallible projection. Returns `Err` if the algebraic projection
    /// or output reconstruction fails, rather than silently returning identity.
    pub fn try_apply(&self, obstruction: &Obstruction) -> Result<Obstruction, ReducerFailure> {
        let projected = irreducible_representative(
            obstruction.topology(),
            obstruction.delta(),
        )
        .map_err(|_| ReducerFailure::ReductionUndefined {
            reason: "Projection failed",
        })?;

        obstruction
            .with_delta(projected)
            .map_err(|_| ReducerFailure::ReductionUndefined {
                reason: "Invalid output",
            })
    }
}

impl Morphism for L1Projector {
    fn apply(&self, obstruction: Obstruction) -> Obstruction {
        self.try_apply(&obstruction)
            .unwrap_or(obstruction)
    }
}

impl Reducer for L1Projector {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::{Topology, Obstruction};

    fn triangle_obstruction() -> Obstruction {
        // Triangle graph: 0→1, 1→2, 0→2
        let topo = Topology::from_edges(3, &[(0, 1), (1, 2), (0, 2)]);
        Obstruction::new(topo, vec![1.0, -0.5, 0.5]).unwrap()
    }

    #[test]
    fn test_idempotent() {
        let proj = L1Projector;
        let obs = triangle_obstruction();
        let once = proj.apply(obs.clone());
        let twice = proj.apply(once.clone());

        let d1: Vec<f64> = once.delta().to_vec();
        let d2: Vec<f64> = twice.delta().to_vec();
        for (a, b) in d1.iter().zip(d2.iter()) {
            assert!(
                (a - b).abs() < 1e-10,
                "Π₁ must be idempotent: Π₁(Π₁(δ)) = Π₁(δ), got {} vs {}",
                a, b
            );
        }
    }

    #[test]
    fn test_non_expansive() {
        let proj = L1Projector;
        let obs = triangle_obstruction();
        let l1_before: f64 = obs.delta().iter().map(|v| v.abs()).sum();
        let projected = proj.apply(obs);
        let l1_after: f64 = projected.delta().iter().map(|v| v.abs()).sum();
        assert!(
            l1_after <= l1_before + 1e-10,
            "||Π₁(δ)||₁ must be ≤ ||δ||₁, got {} > {}",
            l1_after, l1_before
        );
    }

    #[test]
    fn test_try_apply_returns_result() {
        let proj = L1Projector;
        let obs = triangle_obstruction();
        let result = proj.try_apply(&obs);
        assert!(result.is_ok(), "try_apply must succeed on valid obstruction");
    }
}
