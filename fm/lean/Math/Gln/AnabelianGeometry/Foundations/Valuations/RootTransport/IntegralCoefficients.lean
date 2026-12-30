import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.LocalPowers

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem valuation_sub_lt_one_trans₂ {E : Type} [Field E] (W : ValuationSubring E) (a b c : E)
    (h1 : W.valuation (a - c) < 1) (h2 : W.valuation (c - b) < 1) : W.valuation (a - b) < 1 := by
  have : a - b = (a - c) + (c - b) := by ring
  rw [this]; exact Valuation.map_add_lt _ h1 h2

theorem valuation_sub_lt_one_symm₂ {E : Type} [Field E] (W : ValuationSubring E) (a b : E)
    (h : W.valuation (a - b) < 1) : W.valuation (b - a) < 1 := by
  rwa [← neg_sub, Valuation.map_neg]

theorem valuation_multiset_prod_eq_one₂ {E : Type} [Field E] (W : ValuationSubring E) (s : Multiset E)
    (hs : ∀ a ∈ s, W.valuation a = 1) : W.valuation s.prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Valuation.map_mul, hs a (Multiset.mem_cons_self a s), one_mul]
    exact ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))

theorem exists_valuation_lt_one_of_prod_lt_one {E : Type} [Field E] (W : ValuationSubring E) (s : Multiset E)
    (hs : ∀ a ∈ s, a ∈ W) (h : W.valuation s.prod < 1) : ∃ a ∈ s, W.valuation a < 1 := by
  by_contra hc
  have : W.valuation s.prod = 1 := valuation_multiset_prod_eq_one₂ W s fun a ha =>
    le_antisymm ((W.valuation_le_one_iff a).2 (hs a ha)) (not_lt.1 fun h' => hc ⟨a, ha, h'⟩)
  rw [this] at h; exact lt_irrefl _ h

theorem coeff_prod_X_sub_C_mem_valuationSubring {E : Type} [Field E] (W : ValuationSubring E) (Γ : Finset E)
    (hΓ : ∀ γ ∈ Γ, γ ∈ W) (i : ℕ) : (∏ γ ∈ Γ, (X - C γ)).coeff i ∈ W := by
  classical
  have e : (∏ γ ∈ Γ, (X - C γ) : E[X]) =
      (∏ γ ∈ Γ.attach, (X - C (⟨γ.1, hΓ γ.1 γ.2⟩ : W)) : W[X]).map W.subtype := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [← Finset.prod_attach Γ (fun γ => (X - C γ : E[X]))]
    rfl
  rw [e, coeff_map]
  exact Subtype.prop _

end G
end PadicSections

end
