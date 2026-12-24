// ═══════════════════════════════════════════════════════════════════
// Symplectic Witness Types
// ═══════════════════════════════════════════════════════════════════
//
// Data types for curve-count witnesses and capacity extraction.
//
// These are STRUCTURAL WITNESSES — they carry algebraic data.
// They do NOT evaluate, score, rank, accept, or make descent decisions.
// Acceptance is exclusively in DescentEvaluator via Φ₁ and Ξ.

/// A constraint on a J-holomorphic curve (finite algebraic proxy).
#[derive(Debug, Clone, PartialEq)]
pub enum CurveConstraint {
    /// Pass through a marked point.
    Point { point_id: String },
    /// Order-k tangency to a divisor at the obstruction locus.
    ///
    /// Higher order = stronger local constraint at one critical locus,
    /// rather than scattering point constraints across the graph.
    Tangency { divisor_id: String, order: usize },
}

/// A finite witness recording a curve count with constraints.
///
/// This is algebraic bookkeeping, not analytic curve existence.
/// MUST NOT be used for acceptance, ranking, scoring, or descent.
#[derive(Debug, Clone)]
pub struct CurveCountWitness {
    /// Input Reeb orbits / generators.
    pub input_orbits: Vec<String>,
    /// Output Reeb orbit / generator.
    pub output_orbit: String,
    /// Constraints imposed on the curve.
    pub constraints: Vec<CurveConstraint>,
    /// Algebraic count (may be negative from signs).
    pub count: i64,
    /// Action / energy of the curve.
    pub action: f64,
}

/// Canonical representative of the admissible witness set at order k.
///
/// Extracted from a collection of `CurveCountWitness` records.
/// Action is used ONLY to break symmetry among admissible witnesses,
/// not as a functional. Formally:
///
///   Select(W_k) = argmin_{w in W_k} action(w)
///
/// where W_k = { w : admissible at order k } is defined WITHOUT action.
///
/// INVARIANT: Action is allowed as a selector, never as a functional.
/// If action ever influences accept/reject, descent, or competes with
/// Φ₁/Ξ, the system becomes heuristic.
///
/// Intentionally does NOT implement Ord or PartialOrd.
#[derive(Debug, Clone)]
pub struct HigherCapacityWitness {
    /// Capacity index k.
    pub k: usize,
    /// Action of the selected representative (symmetry-breaking only).
    pub action: f64,
    /// The witness curve realizing the capacity.
    pub witness_curve: CurveCountWitness,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn point_and_tangency_are_distinct() {
        let p = CurveConstraint::Point {
            point_id: "p0".into(),
        };
        let t = CurveConstraint::Tangency {
            divisor_id: "D0".into(),
            order: 2,
        };
        assert_ne!(p, t);
    }

    #[test]
    fn curve_count_witness_construction() {
        let w = CurveCountWitness {
            input_orbits: vec!["gamma1".into()],
            output_orbit: "gamma2".into(),
            constraints: vec![CurveConstraint::Tangency {
                divisor_id: "D".into(),
                order: 3,
            }],
            count: 1,
            action: 3.14159,
        };
        assert_eq!(w.count, 1);
        assert!(w.action > 3.0);
    }
}
