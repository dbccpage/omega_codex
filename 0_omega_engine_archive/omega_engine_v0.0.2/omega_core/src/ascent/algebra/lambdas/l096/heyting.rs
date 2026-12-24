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
