import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem valuation_lt_one_iff_inv_notMem₂ {E : Type} [Field E] (A : ValuationSubring E) (x : E) :
    A.valuation x < 1 ↔ (x ≠ 0 → x⁻¹ ∉ A) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h0 : 0 < A.valuation x := by rw [zero_lt_iff, ne_eq, map_eq_zero]; exact hx
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
    simp [hx]

theorem valuation_comap_lt_one_iff₅ {E Ω : Type} [Field E] [Field Ω] (f : E →+* Ω) (O : ValuationSubring Ω) (x : E) :
    (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_inv_notMem₂, valuation_lt_one_iff_inv_notMem₂, ValuationSubring.mem_comap, map_inv₀, ne_eq, ne_eq, map_eq_zero]

theorem map_mem_valuationSubring_of_finite {ka Ω : Type} [Field ka] [Finite ka] [Field Ω] (f : ka →+* Ω) (O : ValuationSubring Ω)
    (c : ka) : f c ∈ O := by
  have : Fintype ka := Fintype.ofFinite ka
  have hq : 1 < Fintype.card ka := Fintype.one_lt_card
  have hint : IsIntegral O (f c) := by
    refine ⟨Polynomial.X ^ Fintype.card ka - Polynomial.X, Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; exact_mod_cast hq), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← map_pow, FiniteField.pow_card, sub_self]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem ne_zero_of_isUnif₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K) (t : K)
    (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V.1 := by
    by_contra h; push Not at h; exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ V.1.zero_mem)
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [valuation_lt_one_iff_inv_notMem₂, inv_inv]; exact fun _ => hx
  have := ht.2 _ h1
  rw [map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at this
  exact hx0 this

theorem pos_of_valuation_eq_unif_zpow_lt_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K) (t f : K)
    (ht : B.IsUnif V t) (n : ℤ) (hf : V.1.valuation f = V.1.valuation t ^ n) (hlt : V.1.valuation f < 1) :
    0 < n := by
  by_contra hn; push Not at hn
  have ht0 : 0 < V.1.valuation t := by
    rw [zero_lt_iff, ne_eq, map_eq_zero]; exact ne_zero_of_isUnif₂ V t ht
  have : 1 ≤ V.1.valuation t ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast]
    exact one_le_inv₀ (pow_pos ht0 _) |>.2 (pow_le_one₀ (zero_le) ht.1.le)
  exact absurd (hf ▸ hlt) (not_lt.2 this)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
