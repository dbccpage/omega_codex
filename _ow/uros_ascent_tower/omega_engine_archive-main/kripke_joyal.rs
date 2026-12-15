//! Kripke–Joyal semantics — presheaf/topos logic layer.
//!
//! Algebraic/diagnostic only.
//! MUST NOT be used for search, ranking, reward, or candidate acceptance.

use crate::obstruction_engine::algebra::presheaf::{CategoricalSieve, FiniteCategoryPresentation};

/// Marker: structural logic only, never descent logic.
pub trait AlgebraicStructure {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KJFormula {
    Top,
    Bot,
    Atom(String),
    And(Box<KJFormula>, Box<KJFormula>),
    Or(Box<KJFormula>, Box<KJFormula>),
    Implies(Box<KJFormula>, Box<KJFormula>),
    Not(Box<KJFormula>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KJJudgement {
    pub stage: u128,
    pub formula: KJFormula,
    pub forcing_sieve: CategoricalSieve,
}

/// External valuation for atomic propositions.
///
/// This keeps Kripke–Joyal logic structural:
/// atoms are supplied by diagnostics/proof context, not by descent.
pub trait AtomicValuation {
    fn forcing_sieve(
        &self,
        cat: &FiniteCategoryPresentation,
        stage: u128,
        atom: &str,
    ) -> CategoricalSieve;
}

pub struct KripkeJoyal<'a> {
    pub cat: &'a FiniteCategoryPresentation,
}

impl<'a> AlgebraicStructure for KripkeJoyal<'a> {}

impl<'a> KripkeJoyal<'a> {
    pub fn new(cat: &'a FiniteCategoryPresentation) -> Self {
        Self { cat }
    }

    pub fn forces<V: AtomicValuation>(
        &self,
        stage: u128,
        formula: &KJFormula,
        valuation: &V,
    ) -> KJJudgement {
        let forcing_sieve = self.forcing_sieve(stage, formula, valuation);
        KJJudgement {
            stage,
            formula: formula.clone(),
            forcing_sieve,
        }
    }

    pub fn forcing_sieve<V: AtomicValuation>(
        &self,
        stage: u128,
        formula: &KJFormula,
        valuation: &V,
    ) -> CategoricalSieve {
        match formula {
            KJFormula::Top => self.maximal(stage),
            KJFormula::Bot => {
                CategoricalSieve::empty(crate::obstruction_engine::types::category::ObjId(stage))
            }

            KJFormula::Atom(name) => valuation.forcing_sieve(self.cat, stage, name),

            KJFormula::And(left, right) => {
                let l = self.forcing_sieve(stage, left, valuation);
                let r = self.forcing_sieve(stage, right, valuation);
                l.meet(&r).unwrap_or_else(|| {
                    CategoricalSieve::empty(crate::obstruction_engine::types::category::ObjId(stage))
                })
            }

            KJFormula::Or(left, right) => {
                let l = self.forcing_sieve(stage, left, valuation);
                let r = self.forcing_sieve(stage, right, valuation);
                l.join_with_closure(&r, self.cat).unwrap_or_else(|| {
                    CategoricalSieve::empty(crate::obstruction_engine::types::category::ObjId(stage))
                })
            }

            KJFormula::Implies(left, right) => {
                let l = self.forcing_sieve(stage, left, valuation);
                let r = self.forcing_sieve(stage, right, valuation);
                self.implies_sieve(&l, &r)
            }

            KJFormula::Not(inner) => {
                let s = self.forcing_sieve(stage, inner, valuation);
                let bot =
                    CategoricalSieve::empty(crate::obstruction_engine::types::category::ObjId(stage));
                self.implies_sieve(&s, &bot)
            }
        }
    }

    fn maximal(&self, stage: u128) -> CategoricalSieve {
        let Some(object) = self.cat.objects.iter().find(|obj| obj.id.0 == stage) else {
            return CategoricalSieve::empty(crate::obstruction_engine::types::category::ObjId(stage));
        };
        CategoricalSieve::maximal(self.cat, object)
    }

    fn implies_sieve(
        &self,
        source: &CategoricalSieve,
        target: &CategoricalSieve,
    ) -> CategoricalSieve {
        use crate::obstruction_engine::algebra::presheaf::SieveAlgebra;

        if source.target != target.target {
            return CategoricalSieve::empty(source.target);
        }

        SieveAlgebra::implies_sieve(source, target, self.cat)
    }
}
