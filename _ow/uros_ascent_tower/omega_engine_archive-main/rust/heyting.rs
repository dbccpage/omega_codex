// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__heyting.rs bytes=10664 sha256=f221c0797fbba83302fa160dfbe346c40524cb23090f008e121e1d1e796f6152
//! --- yaml
//! title: heyting
//! file_name: heyting.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/heyting.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 45b33f8472f66203bb742a8da2293a2c40bb81df2f3d59ccb0435e0de75ea5f3
//! version: 1
//! ---
//! Heyting algebra: subobject classifier logic for topos (Topos Quantum Theory).
//! Replaces Boolean collapses with intuitionistic / context-dependent truth.

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

// ---------------------------------------------------------------------------
// 1. HeytingAlgebra trait
// ---------------------------------------------------------------------------

/// Heyting algebra: the algebra of truth values in a topos (intuitionistic logic).
/// We have top (⊤), bottom (⊥), meet (∧), join (∨), and implication (⇒).
/// Negation is derived: ¬a = a ⇒ ⊥.
pub trait HeytingAlgebra: Clone + PartialOrd + Send + Sync {
    fn top() -> Self;
    fn bot() -> Self;
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
    fn implies(&self, other: &Self) -> Self;
    fn not(&self) -> Self
    where
        Self: Sized,
    {
        self.implies(&Self::bot())
    }
}

// ---------------------------------------------------------------------------
// 2. Boolean algebra as Heyting algebra
// ---------------------------------------------------------------------------

impl HeytingAlgebra for bool {
    fn top() -> Self {
        true
    }
    fn bot() -> Self {
        false
    }
    fn meet(&self, other: &Self) -> Self {
        *self && *other
    }
    fn join(&self, other: &Self) -> Self {
        *self || *other
    }
    fn implies(&self, other: &Self) -> Self {
        !*self || *other
    }
}

// ---------------------------------------------------------------------------
// 3. HeytingValue — simple three-level truth for FSP verdicts
// ---------------------------------------------------------------------------

/// Simple Heyting-like value for verdicts: Top (true in all contexts),
/// Bot (false in all), or Many (context-dependent).
#[pyclass]
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HeytingValue {
    Top,
    Bot,
    Many,
}

#[pymethods]
impl HeytingValue {
    fn __repr__(&self) -> &'static str {
        match self {
            HeytingValue::Top => "HeytingValue.Top",
            HeytingValue::Bot => "HeytingValue.Bot",
            HeytingValue::Many => "HeytingValue.Many",
        }
    }
}

impl PartialOrd for HeytingValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for HeytingValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        fn rank(v: &HeytingValue) -> u8 {
            match v {
                HeytingValue::Bot => 0,
                HeytingValue::Many => 1,
                HeytingValue::Top => 2,
            }
        }
        rank(self).cmp(&rank(other))
    }
}

impl HeytingAlgebra for HeytingValue {
    fn top() -> Self {
        HeytingValue::Top
    }
    fn bot() -> Self {
        HeytingValue::Bot
    }
    fn meet(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Bot, _) | (_, Bot) => Bot,
            (Many, _) | (_, Many) => Many,
            (Top, Top) => Top,
        }
    }
    fn join(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Top, _) | (_, Top) => Top,
            (Many, _) | (_, Many) => Many,
            (Bot, Bot) => Bot,
        }
    }
    fn implies(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (_, Top) | (Bot, _) => Top,
            (Top, Bot) => Bot,
            (Top, Many) | (Many, Bot) => Many,
            (Many, Many) => Top,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. ContextTruth — "in which contexts is this true?" (multivalued)
// ---------------------------------------------------------------------------

/// Context-dependent truth: for each context id, whether the proposition holds.
/// Replaces the `is_stoquastic: bool` pattern with Heyting-valued truth.
/// Operations are pointwise over the context universe.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContextTruth {
    /// Set of all context ids (universe).
    pub universe: BTreeSet<usize>,
    /// Contexts in which the proposition is true.
    pub true_in: BTreeSet<usize>,
}

impl ContextTruth {
    pub fn new(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: BTreeSet::new(),
            universe,
        }
    }

    pub fn top(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: universe.clone(),
            universe,
        }
    }

    pub fn bot(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: BTreeSet::new(),
            universe,
        }
    }

    pub fn from_true_in(universe: BTreeSet<usize>, true_in: BTreeSet<usize>) -> Self {
        let true_in: BTreeSet<usize> = true_in.intersection(&universe).copied().collect();
        ContextTruth { universe, true_in }
    }

    /// Whether this is globally true (true in every context).
    pub fn is_top(&self) -> bool {
        self.true_in.len() == self.universe.len()
    }

    /// Whether this is globally false (true in no context).
    pub fn is_bot(&self) -> bool {
        self.true_in.is_empty()
    }

    /// Contexts where the sign problem is obstructed (false).
    pub fn obstructed_contexts(&self) -> Vec<usize> {
        self.universe.difference(&self.true_in).copied().collect()
    }

    /// Global Heyting value: Top (all), Bot (none), Many (some contexts).
    pub fn global_truth(&self) -> HeytingValue {
        if self.true_in.is_empty() {
            HeytingValue::Bot
        } else if self.true_in.len() == self.universe.len() {
            HeytingValue::Top
        } else {
            HeytingValue::Many
        }
    }
}

impl PartialOrd for ContextTruth {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        if self.universe != other.universe {
            return None;
        }
        if self.true_in == other.true_in {
            Some(std::cmp::Ordering::Equal)
        } else if self.true_in.is_subset(&other.true_in) {
            Some(std::cmp::Ordering::Less)
        } else if other.true_in.is_subset(&self.true_in) {
            Some(std::cmp::Ordering::Greater)
        } else {
            None
        }
    }
}

impl HeytingAlgebra for ContextTruth {
    fn top() -> Self {
        unreachable!("use ContextTruth::top(universe) for a given universe")
    }
    fn bot() -> Self {
        unreachable!("use ContextTruth::bot(universe) for a given universe")
    }

    fn meet(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::meet requires same universe"
        );
        ContextTruth {
            universe: self.universe.clone(),
            true_in: self.true_in.intersection(&other.true_in).copied().collect(),
        }
    }

    fn join(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::join requires same universe"
        );
        ContextTruth {
            universe: self.universe.clone(),
            true_in: self.true_in.union(&other.true_in).copied().collect(),
        }
    }

    fn implies(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::implies requires same universe"
        );
        // a ⇒ b = (universe \ a) ∪ b  (largest S with S ∩ a ⊆ b)
        let not_a: BTreeSet<usize> = self.universe.difference(&self.true_in).copied().collect();
        ContextTruth {
            universe: self.universe.clone(),
            true_in: not_a.union(&other.true_in).copied().collect(),
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bool_heyting_laws() {
        assert_eq!(bool::top(), true);
        assert_eq!(bool::bot(), false);
        assert_eq!(true.meet(&false), false);
        assert_eq!(true.join(&false), true);
        assert!(true.implies(&true));
        assert!(!true.implies(&false));
        assert!(false.implies(&true));
    }

    #[test]
    fn heyting_value_meet_join() {
        use HeytingValue::{Bot, Many, Top};
        assert_eq!(Top.meet(&Many), Many);
        assert_eq!(Bot.join(&Many), Many);
        assert_eq!(Top.implies(&Bot), Bot);
        assert_eq!(Bot.implies(&Top), Top);
    }

    #[test]
    fn context_truth_pointwise() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let a = ContextTruth::from_true_in(u.clone(), [0, 1].into_iter().collect());
        let b = ContextTruth::from_true_in(u.clone(), [1, 2].into_iter().collect());
        let meet = a.meet(&b);
        assert_eq!(meet.true_in.iter().copied().collect::<Vec<_>>(), vec![1]);
        let join = a.join(&b);
        assert_eq!(
            join.true_in.iter().copied().collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
    }

    #[test]
    fn context_truth_implies() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let a = ContextTruth::from_true_in(u.clone(), [0].into_iter().collect());
        let b = ContextTruth::from_true_in(u.clone(), [0, 1].into_iter().collect());
        let imp = a.implies(&b);
        // a ⇒ b: true where (not a) or b = {1,2} ∪ {0,1} = {0,1,2} = top
        assert!(imp.is_top());
    }

    #[test]
    fn context_truth_obstructed() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let ct = ContextTruth::from_true_in(u, [1].into_iter().collect());
        let obs = ct.obstructed_contexts();
        assert_eq!(obs, vec![0, 2]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__heyting.rs
// --- begin source: omega_engine_v0/heyting.rs bytes=10605 sha256=a89ef8c0e3e2ab829329bf2961e8b9612b1f6d56aa09a0b9356c3b08b66cf0e8
//! --- yaml
//! title: heyting
//! file_name: heyting.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/heyting.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Heyting algebra: subobject classifier logic for topos (Topos Quantum Theory).
//! Replaces Boolean collapses with intuitionistic / context-dependent truth.

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

// ---------------------------------------------------------------------------
// 1. HeytingAlgebra trait
// ---------------------------------------------------------------------------

/// Heyting algebra: the algebra of truth values in a topos (intuitionistic logic).
/// We have top (⊤), bottom (⊥), meet (∧), join (∨), and implication (⇒).
/// Negation is derived: ¬a = a ⇒ ⊥.
pub trait HeytingAlgebra: Clone + PartialOrd + Send + Sync {
    fn top() -> Self;
    fn bot() -> Self;
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
    fn implies(&self, other: &Self) -> Self;
    fn not(&self) -> Self
    where
        Self: Sized,
    {
        self.implies(&Self::bot())
    }
}

// ---------------------------------------------------------------------------
// 2. Boolean algebra as Heyting algebra
// ---------------------------------------------------------------------------

impl HeytingAlgebra for bool {
    fn top() -> Self {
        true
    }
    fn bot() -> Self {
        false
    }
    fn meet(&self, other: &Self) -> Self {
        *self && *other
    }
    fn join(&self, other: &Self) -> Self {
        *self || *other
    }
    fn implies(&self, other: &Self) -> Self {
        !*self || *other
    }
}

// ---------------------------------------------------------------------------
// 3. HeytingValue — simple three-level truth for FSP verdicts
// ---------------------------------------------------------------------------

/// Simple Heyting-like value for verdicts: Top (true in all contexts),
/// Bot (false in all), or Many (context-dependent).
#[pyclass]
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HeytingValue {
    Top,
    Bot,
    Many,
}

#[pymethods]
impl HeytingValue {
    fn __repr__(&self) -> &'static str {
        match self {
            HeytingValue::Top => "HeytingValue.Top",
            HeytingValue::Bot => "HeytingValue.Bot",
            HeytingValue::Many => "HeytingValue.Many",
        }
    }
}

impl PartialOrd for HeytingValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for HeytingValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        fn rank(v: &HeytingValue) -> u8 {
            match v {
                HeytingValue::Bot => 0,
                HeytingValue::Many => 1,
                HeytingValue::Top => 2,
            }
        }
        rank(self).cmp(&rank(other))
    }
}

impl HeytingAlgebra for HeytingValue {
    fn top() -> Self {
        HeytingValue::Top
    }
    fn bot() -> Self {
        HeytingValue::Bot
    }
    fn meet(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Bot, _) | (_, Bot) => Bot,
            (Many, _) | (_, Many) => Many,
            (Top, Top) => Top,
        }
    }
    fn join(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Top, _) | (_, Top) => Top,
            (Many, _) | (_, Many) => Many,
            (Bot, Bot) => Bot,
        }
    }
    fn implies(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (_, Top) | (Bot, _) => Top,
            (Top, Bot) => Bot,
            (Top, Many) | (Many, Bot) => Many,
            (Many, Many) => Top,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. ContextTruth — "in which contexts is this true?" (multivalued)
// ---------------------------------------------------------------------------

/// Context-dependent truth: for each context id, whether the proposition holds.
/// Replaces the `is_stoquastic: bool` pattern with Heyting-valued truth.
/// Operations are pointwise over the context universe.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContextTruth {
    /// Set of all context ids (universe).
    pub universe: BTreeSet<usize>,
    /// Contexts in which the proposition is true.
    pub true_in: BTreeSet<usize>,
}

impl ContextTruth {
    pub fn new(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: BTreeSet::new(),
            universe,
        }
    }

    pub fn top(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: universe.clone(),
            universe,
        }
    }

    pub fn bot(universe: BTreeSet<usize>) -> Self {
        ContextTruth {
            true_in: BTreeSet::new(),
            universe,
        }
    }

    pub fn from_true_in(universe: BTreeSet<usize>, true_in: BTreeSet<usize>) -> Self {
        let true_in: BTreeSet<usize> = true_in.intersection(&universe).copied().collect();
        ContextTruth { universe, true_in }
    }

    /// Whether this is globally true (true in every context).
    pub fn is_top(&self) -> bool {
        self.true_in.len() == self.universe.len()
    }

    /// Whether this is globally false (true in no context).
    pub fn is_bot(&self) -> bool {
        self.true_in.is_empty()
    }

    /// Contexts where the sign problem is obstructed (false).
    pub fn obstructed_contexts(&self) -> Vec<usize> {
        self.universe
            .difference(&self.true_in)
            .copied()
            .collect()
    }

    /// Global Heyting value: Top (all), Bot (none), Many (some contexts).
    pub fn global_truth(&self) -> HeytingValue {
        if self.true_in.is_empty() {
            HeytingValue::Bot
        } else if self.true_in.len() == self.universe.len() {
            HeytingValue::Top
        } else {
            HeytingValue::Many
        }
    }
}

impl PartialOrd for ContextTruth {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        if self.universe != other.universe {
            return None;
        }
        if self.true_in == other.true_in {
            Some(std::cmp::Ordering::Equal)
        } else if self.true_in.is_subset(&other.true_in) {
            Some(std::cmp::Ordering::Less)
        } else if other.true_in.is_subset(&self.true_in) {
            Some(std::cmp::Ordering::Greater)
        } else {
            None
        }
    }
}

impl HeytingAlgebra for ContextTruth {
    fn top() -> Self {
        unreachable!("use ContextTruth::top(universe) for a given universe")
    }
    fn bot() -> Self {
        unreachable!("use ContextTruth::bot(universe) for a given universe")
    }

    fn meet(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::meet requires same universe"
        );
        ContextTruth {
            universe: self.universe.clone(),
            true_in: self.true_in.intersection(&other.true_in).copied().collect(),
        }
    }

    fn join(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::join requires same universe"
        );
        ContextTruth {
            universe: self.universe.clone(),
            true_in: self.true_in.union(&other.true_in).copied().collect(),
        }
    }

    fn implies(&self, other: &Self) -> Self {
        assert_eq!(
            self.universe, other.universe,
            "ContextTruth::implies requires same universe"
        );
        // a ⇒ b = (universe \ a) ∪ b  (largest S with S ∩ a ⊆ b)
        let not_a: BTreeSet<usize> = self.universe.difference(&self.true_in).copied().collect();
        ContextTruth {
            universe: self.universe.clone(),
            true_in: not_a.union(&other.true_in).copied().collect(),
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bool_heyting_laws() {
        assert_eq!(bool::top(), true);
        assert_eq!(bool::bot(), false);
        assert_eq!(true.meet(&false), false);
        assert_eq!(true.join(&false), true);
        assert!(true.implies(&true));
        assert!(!true.implies(&false));
        assert!(false.implies(&true));
    }

    #[test]
    fn heyting_value_meet_join() {
        use HeytingValue::{Bot, Many, Top};
        assert_eq!(Top.meet(&Many), Many);
        assert_eq!(Bot.join(&Many), Many);
        assert_eq!(Top.implies(&Bot), Bot);
        assert_eq!(Bot.implies(&Top), Top);
    }

    #[test]
    fn context_truth_pointwise() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let a = ContextTruth::from_true_in(u.clone(), [0, 1].into_iter().collect());
        let b = ContextTruth::from_true_in(u.clone(), [1, 2].into_iter().collect());
        let meet = a.meet(&b);
        assert_eq!(meet.true_in.iter().copied().collect::<Vec<_>>(), vec![1]);
        let join = a.join(&b);
        assert_eq!(
            join.true_in.iter().copied().collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
    }

    #[test]
    fn context_truth_implies() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let a = ContextTruth::from_true_in(u.clone(), [0].into_iter().collect());
        let b = ContextTruth::from_true_in(u.clone(), [0, 1].into_iter().collect());
        let imp = a.implies(&b);
        // a ⇒ b: true where (not a) or b = {1,2} ∪ {0,1} = {0,1,2} = top
        assert!(imp.is_top());
    }

    #[test]
    fn context_truth_obstructed() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let ct = ContextTruth::from_true_in(u, [1].into_iter().collect());
        let obs = ct.obstructed_contexts();
        assert_eq!(obs, vec![0, 2]);
    }
}
// --- end source: omega_engine_v0/heyting.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__heyting.rs bytes=6197 sha256=453fd6e587803d5515df1e04c2d755c17352e7e025b1fb36802fa721a1ae35ed
pub trait Lattice: Sized {
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
}

pub trait HeytingAlgebra: Lattice {
    fn top() -> Self;
    fn bot() -> Self;
    fn implies(&self, other: &Self) -> Self;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Heyting {
    Bot,
    Goo,
    Coal,
    Solid,
    Diamond,
}

impl Lattice for Heyting {
    fn meet(&self, other: &Self) -> Self {
        (*self).min(*other)
    }

    fn join(&self, other: &Self) -> Self {
        (*self).max(*other)
    }
}

impl HeytingAlgebra for Heyting {
    fn top() -> Self {
        Self::Diamond
    }

    fn bot() -> Self {
        Self::Bot
    }

    fn implies(&self, other: &Self) -> Self {
        if self <= other {
            Self::Diamond
        } else {
            *other
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // All 5 Heyting values for exhaustive checking
    const ALL: [Heyting; 5] = [
        Heyting::Bot,
        Heyting::Goo,
        Heyting::Coal,
        Heyting::Solid,
        Heyting::Diamond,
    ];

    // ── Lattice Laws (meet/join) ─────────────────────────────

    #[test]
    fn meet_idempotent() {
        ALL.iter()
            .for_each(|a| assert_eq!(a.meet(a), *a, "meet idempotent failed for {:?}", a));
    }

    #[test]
    fn meet_commutative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(a.meet(b), b.meet(a), "meet comm failed for {:?},{:?}", a, b);
            });
        });
    }

    #[test]
    fn meet_associative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                ALL.iter().for_each(|c| {
                    assert_eq!(
                        a.meet(b).meet(c),
                        a.meet(&b.meet(c)),
                        "meet assoc failed for {:?},{:?},{:?}",
                        a,
                        b,
                        c
                    );
                });
            });
        });
    }

    #[test]
    fn join_idempotent() {
        ALL.iter()
            .for_each(|a| assert_eq!(a.join(a), *a, "join idempotent failed for {:?}", a));
    }

    #[test]
    fn join_commutative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(a.join(b), b.join(a), "join comm failed for {:?},{:?}", a, b);
            });
        });
    }

    #[test]
    fn join_associative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                ALL.iter().for_each(|c| {
                    assert_eq!(
                        a.join(b).join(c),
                        a.join(&b.join(c)),
                        "join assoc failed for {:?},{:?},{:?}",
                        a,
                        b,
                        c
                    );
                });
            });
        });
    }

    #[test]
    fn absorption_meet_join() {
        // a ∧ (a ∨ b) = a
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(
                    a.meet(&a.join(b)),
                    *a,
                    "absorption 1 failed for {:?},{:?}",
                    a,
                    b
                );
            });
        });
    }

    #[test]
    fn absorption_join_meet() {
        // a ∨ (a ∧ b) = a
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(
                    a.join(&a.meet(b)),
                    *a,
                    "absorption 2 failed for {:?},{:?}",
                    a,
                    b
                );
            });
        });
    }

    // ── Heyting Algebra Laws ─────────────────────────────────

    #[test]
    fn top_is_top() {
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.meet(&Heyting::top()),
                *a,
                "top right-unit failed for {:?}",
                a
            );
            assert_eq!(
                a.join(&Heyting::top()),
                Heyting::top(),
                "top absorbs join for {:?}",
                a
            );
        });
    }

    #[test]
    fn bot_is_bot() {
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.join(&Heyting::bot()),
                *a,
                "bot right-unit failed for {:?}",
                a
            );
            assert_eq!(
                a.meet(&Heyting::bot()),
                Heyting::bot(),
                "bot absorbs meet for {:?}",
                a
            );
        });
    }

    #[test]
    fn heyting_adjunction_order() {
        // a ∧ c ≤ b  iff  c ≤ (a ⇒ b)
        // We check the forward direction: a ∧ (a ⇒ b) ≤ b
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                let imp = a.implies(b);
                let lhs = a.meet(&imp);
                assert!(
                    lhs <= *b,
                    "adjunction failed: {:?} ∧ ({:?} ⇒ {:?}) = {:?} > {:?}",
                    a,
                    a,
                    b,
                    lhs,
                    b
                );
            });
        });
    }

    #[test]
    fn heyting_modus_ponens() {
        // a ∧ (a ⇒ b) ≤ b
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert!(a.meet(&a.implies(b)) <= *b);
            });
        });
    }

    #[test]
    fn heyting_self_implies_is_top() {
        // a ⇒ a = ⊤
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.implies(a),
                Heyting::Diamond,
                "a ⇒ a should be ⊤ for {:?}",
                a
            );
        });
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__heyting.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__heyting.rs bytes=4878 sha256=b53037d471bfbb82d5d08c798127d38236c4f378e52cd2c86ce6eb875716f3d1
// --- yaml
// title: l000_heyting
// file_name: heyting.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/heyting.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Heyting Algebra: The Subobject Classifier Ω
//!
//! The ground field of the Tower. These are the truth values everything
//! is classified into. They don't compute — they're what computations
//! produce and consume.
//!
//! Diamond > Coal > Goo > Void
//!
//! Coal is the only living truth value. The engine IS the perpetual repair of Coal.

use serde::{Deserialize, Serialize};

/// Status classification for dependency graph nodes.
/// The Heyting algebra of the Tower's subobject classifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepStatus {
    Diamond,
    Solid,
    Coal,
    Goo,
}

impl DepStatus {
    pub fn weight_i64(&self) -> i64 {
        match self {
            DepStatus::Diamond => 1000,
            DepStatus::Solid => 800,
            DepStatus::Coal => 500,
            DepStatus::Goo => 200,
        }
    }

    pub fn from_str(s: &str) -> Self {
        match s.to_lowercase().as_str() {
            "diamond" | "diamond (sovereign)" => DepStatus::Diamond,
            "solid" => DepStatus::Solid,
            "coal" => DepStatus::Coal,
            _ => DepStatus::Goo,
        }
    }
}

/// MC equation classification — Maurer-Cartan verdict.
///
/// dα + ½[α,α] = 0 determines the consistency of each lambda
/// as a deformation of the DGLA.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MaurerCartanVerdict {
    /// dα + ½[α,α] = 0 — globally consistent
    Diamond,
    /// Small MC defect — gauge-fixable
    GaugeFixable,
    /// Large MC defect — structural obstruction
    Obstructed,
    /// Ill-formed: insufficient data to evaluate
    Indeterminate,
}

// ─── Propositional Logic (ground type) ───────────────────────────────

/// A propositional truth value. The simplest logical object.
/// This is the 2-element Boolean algebra — the ground field of all reasoning.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Prop(pub bool);

impl Prop {
    pub fn and(self, other: Self) -> Self {
        Prop(self.0 && other.0)
    }
    pub fn or(self, other: Self) -> Self {
        Prop(self.0 || other.0)
    }
    pub fn not(self) -> Self {
        Prop(!self.0)
    }
    pub fn implies(self, other: Self) -> Self {
        self.not().or(other)
    }
    pub fn iff(self, other: Self) -> Self {
        self.implies(other).and(other.implies(self))
    }
    pub fn is_true(self) -> bool {
        self.0
    }
}

// ─── Heyting Verdict Algebra ─────────────────────────────────────────

/// Heyting algebra element: the Tower's 4-element verdict classifier Ω.
///
/// Diamond > Coal > Goo > Bot
///
/// In a Heyting algebra: a → b = max{c : a ∧ c ≤ b}.
/// This is genuinely intuitionistic: ¬¬Coal = Diamond ≠ Coal.
///
/// Coal is the only living truth value. The engine IS the perpetual repair of Coal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Heyting {
    Bot,
    Goo,
    Coal,
    Diamond,
}

impl Heyting {
    pub fn meet(self, other: Self) -> Self {
        self.min(other)
    } // ∧ = min
    pub fn join(self, other: Self) -> Self {
        self.max(other)
    } // ∨ = max
    pub fn implies(self, other: Self) -> Self {
        // a → b = max{c : a ∧ c ≤ b}
        if self <= other {
            Heyting::Diamond
        } else {
            other
        }
    }
    pub fn not(self) -> Self {
        self.implies(Heyting::Bot)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prop_de_morgan() {
        let p = |a: bool, b: bool| {
            let a = Prop(a);
            let b = Prop(b);
            a.and(b).not().iff(a.not().or(b.not()))
        };
        assert!(p(true, true).is_true());
        assert!(p(true, false).is_true());
        assert!(p(false, false).is_true());
    }

    #[test]
    fn test_heyting_diamond_is_top() {
        assert_eq!(Heyting::Diamond.implies(Heyting::Coal), Heyting::Coal);
        assert_eq!(Heyting::Coal.implies(Heyting::Diamond), Heyting::Diamond);
    }

    #[test]
    fn test_heyting_not_intuitionistic() {
        assert_eq!(Heyting::Coal.not(), Heyting::Bot);
        assert_eq!(Heyting::Coal.not().not(), Heyting::Diamond);
        assert_ne!(Heyting::Coal.not().not(), Heyting::Coal);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__heyting.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__heyting.rs bytes=2925 sha256=bb0851aedf0ac8190f68298cffc7866119b934a26df90a150909b9085d31e628


use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepStatus {
    Diamond,
    Solid,
    Coal,
    Goo,
}

impl DepStatus {
    pub fn weight_i64(&self) -> i64 {
        match self {
            DepStatus::Diamond => 1000,
            DepStatus::Solid => 800,
            DepStatus::Coal => 500,
            DepStatus::Goo => 200,
        }
    }

    pub fn from_str(s: &str) -> Self {
        match s.to_lowercase().as_str() {
            "diamond" | "diamond (sovereign)" => DepStatus::Diamond,
            "solid" => DepStatus::Solid,
            "coal" => DepStatus::Coal,
            _ => DepStatus::Goo,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MaurerCartanVerdict {
    Diamond,
    GaugeFixable,
    Obstructed,
    Indeterminate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Prop(pub bool);

impl Prop {
    pub fn and(self, other: Self) -> Self {
        Prop(self.0 && other.0)
    }
    pub fn or(self, other: Self) -> Self {
        Prop(self.0 || other.0)
    }
    pub fn not(self) -> Self {
        Prop(!self.0)
    }
    pub fn implies(self, other: Self) -> Self {
        self.not().or(other)
    }
    pub fn iff(self, other: Self) -> Self {
        self.implies(other).and(other.implies(self))
    }
    pub fn is_true(self) -> bool {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Heyting {
    Bot,
    Goo,
    Coal,
    Diamond,
}

impl Heyting {
    pub fn meet(self, other: Self) -> Self {
        self.min(other)
    } // ∧ = min
    pub fn join(self, other: Self) -> Self {
        self.max(other)
    } // ∨ = max
    pub fn implies(self, other: Self) -> Self {
        if self <= other {
            Heyting::Diamond
        } else {
            other
        }
    }
    pub fn not(self) -> Self {
        self.implies(Heyting::Bot)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prop_de_morgan() {
        let p = |a: bool, b: bool| {
            let a = Prop(a);
            let b = Prop(b);
            a.and(b).not().iff(a.not().or(b.not()))
        };
        assert!(p(true, true).is_true());
        assert!(p(true, false).is_true());
        assert!(p(false, false).is_true());
    }

    #[test]
    fn test_heyting_diamond_is_top() {
        assert_eq!(Heyting::Diamond.implies(Heyting::Coal), Heyting::Coal);
        assert_eq!(Heyting::Coal.implies(Heyting::Diamond), Heyting::Diamond);
    }

    #[test]
    fn test_heyting_not_intuitionistic() {
        assert_eq!(Heyting::Coal.not(), Heyting::Bot);
        assert_eq!(Heyting::Coal.not().not(), Heyting::Diamond);
        assert_ne!(Heyting::Coal.not().not(), Heyting::Coal);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__heyting.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__heyting.rs bytes=26 sha256=63f6e9d42b3681718d65d5afe74f714f5850dce7ed5fe9884e251122d7701787
// Stub file: heyting.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__heyting.rs
