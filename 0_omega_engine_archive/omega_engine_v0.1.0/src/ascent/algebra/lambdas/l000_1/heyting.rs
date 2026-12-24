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
