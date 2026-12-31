import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count

variable {C L : Type} [Field C] [Field L] [Algebra C L] (O : ValuationSubring C) (t x : L)

structure IsDiscPoint (a : O) (w : ValuationSubring L) : Prop where
  const : ∀ c : C, algebraMap C L c ∈ w
  coord : t - algebraMap C L a ∈ w.nonunits
  integral : ∃ b : O, x - algebraMap C L b ∈ w.nonunits

structure IsDiscChart : Prop where
  ne_zero : t ≠ 0
  centre : ∃ z, IsDiscPoint O t x 0 z
  equation : ∃ c ∈ O.nonunits, (∀ a : C, ∃ n : ℕ, c ^ n * a ∈ O) ∧
    ∃ r ∈ Algebra.adjoin O {t, x}, x = algebraMap C L c * t * r

structure IsDiscUnit (u : L) : Prop where
  valuation_eq_one : ∀ a w, IsDiscPoint O t x a w → w.valuation u = 1
  schwarz : ∀ a : O, ∃ β : C, ∀ v : ValuationSubring L, v.comap (algebraMap C L) = O → t ∈ v → x ∈ v →
    v.valuation (algebraMap C L β * u - 1) ≤ v.valuation (t - algebraMap C L a)

structure HasPreparation : Prop where
  exists_point : ∀ a, ∃ w, IsDiscPoint O t x a w
  factorization : ∀ f ∈ IntermediateField.adjoin C {t, x}, f ≠ 0 → ∃ (n : O →₀ ℤ) (u : L),
    IsDiscUnit O t x u ∧ f = (n.prod fun a m => (t - algebraMap C L a) ^ m) * u

end MainClauses.AnabelianReciprocity.PadicSection.Count
