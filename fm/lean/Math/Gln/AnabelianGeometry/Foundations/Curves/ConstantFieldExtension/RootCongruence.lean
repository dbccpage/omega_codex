import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

namespace PadicSections
namespace G
namespace CongruentFrobeniusFixedRoot

open Polynomial

theorem near {L : Type} [Field L] [IsAlgClosed L] (w : ValuationSubring L) (Q : ℕ) (hQ : 2 ≤ Q)
    (a : L) (ha : a ∈ w) (h : w.valuation (a ^ Q - a) < 1) :
    ∃ c : L, c ^ Q = c ∧ w.valuation (a - c) < 1 := by
  have hP : (X ^ Q - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L (by omega)
  have hm : (X ^ Q - X : L[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast (by omega : 1 < Q)
  have he := (IsAlgClosed.splits (X ^ Q - X : L[X])).eval_eq_prod_roots a
  rw [hm.leadingCoeff, one_mul] at he
  simp only [eval_sub, eval_pow, eval_X] at he
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have h1 : ∀ c ∈ (X ^ Q - X : L[X]).roots, w.valuation (a - c) = 1 := by
    intro c hc
    have hr := (Polynomial.mem_roots hP).1 hc
    simp only [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] at hr
    have hcw : c ∈ w := PlaceBelowFiniteField.mem_of_pow_eq_self w c Q hQ hr
    exact le_antisymm ((w.valuation_le_one_iff _).2 (w.sub_mem ha hcw))
      (hne c hr)
  rw [he, map_multiset_prod, Multiset.map_map] at h
  rw [Multiset.prod_eq_one] at h
  · exact lt_irrefl _ h
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    exact h1 c hc

end CongruentFrobeniusFixedRoot
end G
end PadicSections
