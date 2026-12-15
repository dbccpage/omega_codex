//! Obstruction Problem — the organizing principle of the algebra tower.
//!
//! Every extension problem in the system exposes:
//!   - partial structure
//!   - cochain complex controlling deformation
//!   - candidate cocycle
//!   - obstruction class
//!   - vanishing witness
//!   - extension data if vanishing holds
//!
//! This trait unifies massey products, formality checks,
//! higher product relations, and sheaf gluing under one
//! deformation-obstruction interface.

// ============================================================================
// ObstructionProblem
// ============================================================================

/// A generic obstruction problem.
///
/// Instantiate for:
///   - extending a DGA toward an A∞ structure
///   - extending a dg Lie algebra toward an L∞ structure
///   - lifting cocycles / defining Massey products
///   - descent and sheaf gluing
///   - coherence cells in higher categories
///   - anomalies in TQFT-type constructions
pub trait ObstructionProblem {
    type PartialStructure;
    type Cocycle;
    type ObstructionClass;
    type Extension;

    /// Compute the obstruction class at a given stage.
    fn obstruction(partial: &Self::PartialStructure, stage: usize) -> Self::ObstructionClass;

    /// Does the obstruction vanish? If so, extension is possible.
    fn vanishes(cls: &Self::ObstructionClass) -> bool;

    /// Attempt to extend the partial structure by one stage.
    /// Returns the extension if the obstruction vanishes,
    /// or the obstruction class if it does not.
    fn extend(
        partial: Self::PartialStructure,
        stage: usize,
    ) -> Result<Self::Extension, Self::ObstructionClass>;
}

// ============================================================================
// Typed obstruction verdicts
// ============================================================================

/// Outcome of an obstruction check.
#[derive(Debug, Clone, PartialEq)]
pub enum ObstructionVerdict<O, E> {
    /// Obstruction vanishes — extension exists.
    Extends(E),
    /// Obstruction is non-trivial — extension blocked.
    Obstructed(O),
    /// Input is not in the domain of the problem.
    OutOfDomain,
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial obstruction problem: always extends
    struct TrivialProblem;

    impl ObstructionProblem for TrivialProblem {
        type PartialStructure = i64;
        type Cocycle = ();
        type ObstructionClass = ();
        type Extension = i64;

        fn obstruction(_partial: &i64, _stage: usize) -> () {
            ()
        }
        fn vanishes(_cls: &()) -> bool {
            true
        }
        fn extend(partial: i64, _stage: usize) -> Result<i64, ()> {
            Ok(partial + 1)
        }
    }

    #[test]
    fn trivial_problem_always_extends() {
        assert!(TrivialProblem::vanishes(&TrivialProblem::obstruction(
            &0, 0
        )));
        assert_eq!(TrivialProblem::extend(0, 0), Ok(1));
    }

    #[test]
    fn trivial_problem_multi_stage() {
        let mut partial = 0i64;
        (0..5).for_each(|stage| {
            partial = TrivialProblem::extend(partial, stage).unwrap();
        });
        assert_eq!(partial, 5);
    }

    // Blocked obstruction problem: never extends
    struct BlockedProblem;

    impl ObstructionProblem for BlockedProblem {
        type PartialStructure = i64;
        type Cocycle = ();
        type ObstructionClass = &'static str;
        type Extension = i64;

        fn obstruction(_partial: &i64, _stage: usize) -> &'static str {
            "H² ≠ 0"
        }
        fn vanishes(cls: &&'static str) -> bool {
            cls.is_empty()
        }
        fn extend(partial: i64, stage: usize) -> Result<i64, &'static str> {
            let cls = Self::obstruction(&partial, stage);
            if Self::vanishes(&cls) {
                Ok(partial + 1)
            } else {
                Err(cls)
            }
        }
    }

    #[test]
    fn blocked_problem_rejects() {
        assert_eq!(BlockedProblem::extend(0, 0), Err("H² ≠ 0"));
    }

    #[test]
    fn obstruction_verdict_construction() {
        let v: ObstructionVerdict<String, i64> = ObstructionVerdict::Extends(42);
        assert_eq!(v, ObstructionVerdict::Extends(42));

        let v2: ObstructionVerdict<String, i64> = ObstructionVerdict::Obstructed("blocked".into());
        assert_eq!(v2, ObstructionVerdict::Obstructed("blocked".into()));
    }

    #[test]
    fn out_of_domain_verdict_roundtrips() {
        let v: ObstructionVerdict<String, i64> = ObstructionVerdict::OutOfDomain;
        let v2 = v.clone();
        assert_eq!(v, v2);
        assert_eq!(format!("{:?}", v), "OutOfDomain");
    }

    #[test]
    fn obstruction_class_is_reported_exactly_for_blocked_extension() {
        let cls = BlockedProblem::obstruction(&0, 0);
        assert_eq!(cls, "H² ≠ 0");
        assert!(!BlockedProblem::vanishes(&cls));
    }

    #[test]
    fn trivial_problem_extension_increments_stage_as_expected() {
        let mut partial = 10i64;
        partial = TrivialProblem::extend(partial, 0).unwrap();
        assert_eq!(partial, 11);
        partial = TrivialProblem::extend(partial, 1).unwrap();
        assert_eq!(partial, 12);
    }
}
