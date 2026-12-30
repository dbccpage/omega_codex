import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialValuationAtValue

open Polynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem val_const (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) (c : k) (hc : c ≠ 0) :
    W.valuation (algebraMap k E c) = 1 := by
  have h1 := (W.valuation_le_one_iff _).2 (hk c)
  have h2 := (W.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : W.valuation (algebraMap k E c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap k E).injective]; exact hc
  rw [inv_le_one₀ (zero_lt_iff.2 h0)] at h2
  exact le_antisymm h1 h2

theorem val_lin (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) (Z : E) (c b : k)
    (hZ : W.valuation (Z - algebraMap k E c) < 1) (hb : b ≠ c) : W.valuation (Z - algebraMap k E b) = 1 := by
  have e : Z - algebraMap k E b = algebraMap k E (c - b) + (Z - algebraMap k E c) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_left, val_const W hk _ (sub_ne_zero.2 (Ne.symm hb))]
  rw [val_const W hk _ (sub_ne_zero.2 (Ne.symm hb))]; exact hZ

theorem val_fin [IsAlgClosed k] (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) (Z : E) (c : k)
    (hZ : W.valuation (Z - algebraMap k E c) < 1) (P : k[X]) (hP : P ≠ 0) :
    W.valuation (aeval Z P) = W.valuation (Z - algebraMap k E c) ^ P.rootMultiplicity c := by
  classical
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (IsAlgClosed.card_roots_eq_natDegree (k := k))]
  rw [map_mul, aeval_C, map_mul, val_const W hk _ (leadingCoeff_ne_zero.2 hP), one_mul, map_multiset_prod,
    Multiset.map_map, map_multiset_prod, Multiset.map_map, ← count_roots]
  rw [Multiset.prod_map_eq_pow_single c]
  · simp
  · intro b hbc _
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact val_lin W hk Z c b hZ hbc

theorem val_inf [IsAlgClosed k] (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) (Z : E)
    (hZ : 1 < W.valuation Z) (P : k[X]) (hP : P ≠ 0) :
    W.valuation (aeval Z P) = W.valuation Z ^ P.natDegree := by
  classical
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) (IsAlgClosed.card_roots_eq_natDegree (k := k))]
  rw [map_mul, aeval_C, map_mul, val_const W hk _ (leadingCoeff_ne_zero.2 hP), one_mul, map_multiset_prod,
    Multiset.map_map, map_multiset_prod, Multiset.map_map]
  have : ∀ b : k, W.valuation (Z - algebraMap k E b) = W.valuation Z := fun b =>
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ((W.valuation_le_one_iff _).2 (hk b)) hZ)
  simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, this, Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_roots_eq_natDegree]

theorem comap_le {F : Type} [Field F] (f : F →+* E) (W : ValuationSubring E) (x y : F) :
    (W.comap f).valuation x ≤ (W.comap f).valuation y ↔ W.valuation (f x) ≤ W.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨f a, a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      rw [map_zero, mul_zero] at ha
      have hx : x = 0 := f.injective (by rw [map_zero]; exact ha.symm)
      exact ⟨0, by simp [hx]⟩
    · refine ⟨⟨x / y, ?_⟩, div_mul_cancel₀ x hy⟩
      show f (x / y) ∈ W
      rw [map_div₀, ← ha, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hy)]
      exact a.2

end PolynomialValuationAtValue
end G
end PadicSections
