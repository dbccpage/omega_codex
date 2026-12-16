// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l327__weft.rs bytes=5697 sha256=fa2bd11d86d57485d5ec11b17e129ba04940c403924e1009fb7d5c61c356e321
//! # L327 — Weft Functor (Compositional Profunctor)
//!
//! The Weft threads across the Warp (L326). Mathematically, a profunctor
//! P: Λ^op × Λ → Set captures morphisms between lambdas across tiers —
//! the cross-cutting composition relationships that weave the fabric.
//!
//! A profunctor generalizes a functor: instead of mapping objects to objects,
//! it maps *pairs* of objects to sets of morphisms between them. This is
//! precisely what cross-tier composition does: given lambda f at tier i and
//! lambda g at tier j, the weft records the set of valid compositions f ∘ g.
//!
//! ## Profunctor composition (via coend)
//! ```text
//! (P ⊗ Q)(a,c) = ∫^b P(a,b) × Q(b,c)
//! ```
//! The coend computes the "best intermediary" for chaining profunctors.
//!
//! ## Tower bridges
//! ```text
//! down → L326 (Warp), L077 (Adjunction)
//! up   → L330 (Tension), L331 (Pattern)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

/// A morphism between two lambdas in a composition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WeftMorphism {
    /// Source lambda (contravariant — from Λ^op).
    pub source: LambdaId,
    /// Target lambda (covariant — from Λ).
    pub target: LambdaId,
    /// The composition type (how they compose).
    pub composition_type: CompositionType,
    /// ℓ¹ cost of this cross-composition.
    pub l1_cost: f64,
}

/// How two lambdas compose across the weft.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CompositionType {
    /// Direct composition: f ∘ g.
    Direct,
    /// Monoidal product: f ⊗ g (parallel).
    Monoidal,
    /// Natural transformation: η: F ⇒ G (functor switch).
    NaturalTransform,
    /// Adjoint pair: f ⊣ g.
    Adjoint,
    /// Profunctorial (via coend intermediary).
    Profunctorial { intermediary: LambdaId },
}

/// The Weft Functor: P: Λ^op × Λ → Set.
///
/// Records all cross-composition morphisms available in the current weave.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WeftFunctor {
    /// All recorded weft morphisms (the profunctor's "hom-set" values).
    pub morphisms: Vec<WeftMorphism>,
}

impl WeftFunctor {
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
        }
    }

    /// Record a weft crossing: a valid composition between two lambdas.
    pub fn thread(
        &mut self,
        source: LambdaId,
        target: LambdaId,
        comp_type: CompositionType,
        l1_cost: f64,
    ) {
        self.morphisms.push(WeftMorphism {
            source,
            target,
            composition_type: comp_type,
            l1_cost,
        });
    }

    /// Profunctorial composition via coend: find the best intermediary b
    /// such that P(a,b) × Q(b,c) is non-empty.
    ///
    /// Returns the full weft chain a → b → c with minimal ℓ¹ cost.
    pub fn compose_via_coend(
        &self,
        a: &LambdaId,
        c: &LambdaId,
    ) -> Option<(WeftMorphism, WeftMorphism)> {
        let mut best: Option<(WeftMorphism, WeftMorphism, f64)> = None;

        for m1 in &self.morphisms {
            if m1.source != *a {
                continue;
            }
            for m2 in &self.morphisms {
                if m2.target != *c {
                    continue;
                }
                if m1.target != m2.source {
                    continue;
                }
                let total_cost = m1.l1_cost + m2.l1_cost;
                if best.as_ref().map_or(true, |b| total_cost < b.2) {
                    best = Some((m1.clone(), m2.clone(), total_cost));
                }
            }
        }

        best.map(|(m1, m2, _)| (m1, m2))
    }

    /// Total ℓ¹ cost of all weft morphisms.
    pub fn total_l1_cost(&self) -> f64 {
        self.morphisms.iter().map(|m| m.l1_cost).sum()
    }

    /// Count of weft crossings.
    pub fn crossing_count(&self) -> usize {
        self.morphisms.len()
    }
}

impl Default for WeftFunctor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weft_thread() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.3);
        assert_eq!(weft.crossing_count(), 1);
    }

    #[test]
    fn test_coend_composition() {
        let mut weft = WeftFunctor::new();
        // a=1 → b=5 → c=10
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.2);
        weft.thread(LambdaId(5), LambdaId(10), CompositionType::Monoidal, 0.3);
        // alternative: a=1 → b=7 → c=10 (higher cost)
        weft.thread(LambdaId(1), LambdaId(7), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(7), LambdaId(10), CompositionType::Direct, 0.6);

        let result = weft.compose_via_coend(&LambdaId(1), &LambdaId(10));
        assert!(result.is_some());
        let (m1, m2) = result.unwrap();
        // Should pick the cheaper path: 1→5→10 (cost 0.5) vs 1→7→10 (cost 1.1)
        assert_eq!(m1.target, LambdaId(5));
        assert_eq!(m2.source, LambdaId(5));
    }

    #[test]
    fn test_total_l1_cost() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(2), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(2), LambdaId(3), CompositionType::Adjoint, 0.7);
        assert!((weft.total_l1_cost() - 1.2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l327__weft.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__weft.rs bytes=3481 sha256=e6dbaeee7e8ac2e398313356479a27a327f55526d7994f7b6f59ac5dfd609087

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WeftMorphism {
    pub source: LambdaId,
    pub target: LambdaId,
    pub composition_type: CompositionType,
    pub l1_cost: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CompositionType {
    Direct,
    Monoidal,
    NaturalTransform,
    Adjoint,
    Profunctorial { intermediary: LambdaId },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WeftFunctor {
    pub morphisms: Vec<WeftMorphism>,
}

impl WeftFunctor {
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
        }
    }

    pub fn thread(
        &mut self,
        source: LambdaId,
        target: LambdaId,
        comp_type: CompositionType,
        l1_cost: f64,
    ) {
        self.morphisms.push(WeftMorphism {
            source,
            target,
            composition_type: comp_type,
            l1_cost,
        });
    }

    pub fn compose_via_coend(
        &self,
        a: &LambdaId,
        c: &LambdaId,
    ) -> Option<(WeftMorphism, WeftMorphism)> {
        let mut best: Option<(WeftMorphism, WeftMorphism, f64)> = None;

        for m1 in &self.morphisms {
            if m1.source != *a {
                continue;
            }
            for m2 in &self.morphisms {
                if m2.target != *c {
                    continue;
                }
                if m1.target != m2.source {
                    continue;
                }
                let total_cost = m1.l1_cost + m2.l1_cost;
                if best.as_ref().map_or(true, |b| total_cost < b.2) {
                    best = Some((m1.clone(), m2.clone(), total_cost));
                }
            }
        }

        best.map(|(m1, m2, _)| (m1, m2))
    }

    pub fn total_l1_cost(&self) -> f64 {
        self.morphisms.iter().map(|m| m.l1_cost).sum()
    }

    pub fn crossing_count(&self) -> usize {
        self.morphisms.len()
    }
}

impl Default for WeftFunctor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weft_thread() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.3);
        assert_eq!(weft.crossing_count(), 1);
    }

    #[test]
    fn test_coend_composition() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(5), CompositionType::Direct, 0.2);
        weft.thread(LambdaId(5), LambdaId(10), CompositionType::Monoidal, 0.3);
        weft.thread(LambdaId(1), LambdaId(7), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(7), LambdaId(10), CompositionType::Direct, 0.6);

        let result = weft.compose_via_coend(&LambdaId(1), &LambdaId(10));
        assert!(result.is_some());
        let (m1, m2) = result.unwrap();
        assert_eq!(m1.target, LambdaId(5));
        assert_eq!(m2.source, LambdaId(5));
    }

    #[test]
    fn test_total_l1_cost() {
        let mut weft = WeftFunctor::new();
        weft.thread(LambdaId(1), LambdaId(2), CompositionType::Direct, 0.5);
        weft.thread(LambdaId(2), LambdaId(3), CompositionType::Adjoint, 0.7);
        assert!((weft.total_l1_cost() - 1.2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__weft.rs
