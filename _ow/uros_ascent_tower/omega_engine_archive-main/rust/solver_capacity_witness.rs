// ═══════════════════════════════════════════════════════════════════
// Capacity Witness Selector
// ═══════════════════════════════════════════════════════════════════
//
// Selects the canonical representative of the admissible witness set
// at tangency order k from a collection of CurveCountWitness records.
//
// Action is used ONLY as a deterministic symmetry-breaking selector:
//   Select(W_k) = argmin_{w in W_k} action(w)
// where W_k = { w : admissible at order k } is defined WITHOUT action.
//
// INVARIANT: Action is allowed as a selector, never as a functional.
// It must NEVER participate in accept/reject, descent, or compete
// with Φ₁/Ξ. Violating this invariant makes the system heuristic.
//
// This is algebraic extraction, NOT evaluation.
// MUST NOT accept, score, rank, or make descent decisions.

use crate::obstruction_engine::types::symplectic_witnesses::{
    CurveConstraint, CurveCountWitness, HigherCapacityWitness,
};

/// Canonical selector output wrapping a `HigherCapacityWitness`.
///
/// This wrapper enforces the invariant that the output carries no
/// ordering semantics. Intentionally does NOT implement Ord or PartialOrd.
#[derive(Debug, Clone)]
pub struct CapacitySelectorOutput {
    pub witness: HigherCapacityWitness,
}

/// Select the canonical representative of the admissible witness set at order k.
///
/// Filters for nonzero curve counts with a tangency constraint of
/// order ≥ k−1, then selects the one with smallest action as a
/// deterministic symmetry-breaking rule.
///
/// Action is used to choose a representative from an equivalence class
/// of admissible witnesses, NOT as a variational functional.
///
/// Does not evaluate, score, rank, accept, or make descent decisions.
pub fn select_capacity_witness(
    witnesses: &[CurveCountWitness],
    k: usize,
) -> Option<CapacitySelectorOutput> {
    witnesses
        .iter()
        .filter(|w| {
            w.count != 0
                && w.constraints.iter().any(
                    |c| matches!(c, CurveConstraint::Tangency { order, .. } if *order + 1 >= k),
                )
        })
        .min_by(|a, b| a.action.total_cmp(&b.action))
        .cloned()
        .map(|w| CapacitySelectorOutput {
            witness: HigherCapacityWitness {
                k,
                action: w.action,
                witness_curve: w,
            },
        })
}

/// Legacy alias — prefer `select_capacity_witness`.
pub fn compute_higher_capacity_witness(
    witnesses: &[CurveCountWitness],
    k: usize,
) -> Option<HigherCapacityWitness> {
    select_capacity_witness(witnesses, k).map(|o| o.witness)
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn make_witness(action: f64, tangency_order: usize, count: i64) -> CurveCountWitness {
        CurveCountWitness {
            input_orbits: vec!["gamma".into()],
            output_orbit: "gamma_out".into(),
            constraints: vec![CurveConstraint::Tangency {
                divisor_id: "D".into(),
                order: tangency_order,
            }],
            count,
            action,
        }
    }

    #[test]
    fn empty_input_returns_none() {
        assert!(select_capacity_witness(&[], 1).is_none());
    }

    #[test]
    fn zero_count_filtered_out() {
        let witnesses = vec![make_witness(1.0, 3, 0)];
        assert!(select_capacity_witness(&witnesses, 1).is_none());
    }

    #[test]
    fn selects_canonical_representative_by_action() {
        let witnesses = vec![
            make_witness(5.0, 2, 1),
            make_witness(2.0, 2, -1),
            make_witness(8.0, 2, 1),
        ];
        let out = select_capacity_witness(&witnesses, 1).unwrap();
        assert!((out.witness.action - 2.0).abs() < 1e-12);
        assert_eq!(out.witness.k, 1);
    }

    #[test]
    fn tangency_order_filter_works() {
        let witnesses = vec![
            make_witness(1.0, 0, 1), // order 0 → order+1 = 1 < k=3
            make_witness(2.0, 1, 1), // order 1 → order+1 = 2 < k=3
            make_witness(3.0, 2, 1), // order 2 → order+1 = 3 >= k=3 ✓
        ];
        let out = select_capacity_witness(&witnesses, 3).unwrap();
        assert!((out.witness.action - 3.0).abs() < 1e-12);
    }

    #[test]
    fn point_constraint_not_matched() {
        let witnesses = vec![CurveCountWitness {
            input_orbits: vec!["g".into()],
            output_orbit: "g2".into(),
            constraints: vec![CurveConstraint::Point {
                point_id: "p0".into(),
            }],
            count: 1,
            action: 1.0,
        }];
        assert!(select_capacity_witness(&witnesses, 1).is_none());
    }

    #[test]
    fn selector_respects_tangency_constraints() {
        // Same witness data, different k → higher capacity requires higher order
        let witnesses = vec![make_witness(1.0, 1, 1), make_witness(2.0, 3, 1)];
        let c1 = select_capacity_witness(&witnesses, 1).unwrap();
        let c4 = select_capacity_witness(&witnesses, 4).unwrap();
        assert!((c1.witness.action - 1.0).abs() < 1e-12); // k=1 picks the lower-action representative
        assert!((c4.witness.action - 2.0).abs() < 1e-12); // k=4 needs order≥3, so only one admissible
    }
}
