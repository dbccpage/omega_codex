import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open B

section Val
variable {K : Type} [Field K] (A : ValuationSubring K)

theorem valuation_eq_one_iff_mem_and_inv_mem₁₉ {x : K} (hx : x ≠ 0) : A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff x).1 h.le, (A.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨h1, h2⟩
    have a1 := (A.valuation_le_one_iff x).2 h1
    have a2 := (A.valuation_le_one_iff _).2 h2
    rw [map_inv₀, inv_le_one₀ h0] at a2
    exact le_antisymm a1 a2

theorem valuation_eq_iff_valuation_mul_inv_eq_one {a b : K} (hb : b ≠ 0) :
    A.valuation a = A.valuation b ↔ A.valuation (a * b⁻¹) = 1 := by
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [map_mul, map_inv₀, mul_inv_eq_one₀ hb']

theorem comap_valuation_eq_one_iff₄ {L : Type} [Field L] (B' : ValuationSubring L) (σ : K →+* L)
    {x : K} (hx : x ≠ 0) :
    (B'.comap σ).valuation x = 1 ↔ B'.valuation (σ x) = 1 := by
  have hx' : σ x ≠ 0 := (map_ne_zero σ).2 hx
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₉ _ hx, valuation_eq_one_iff_mem_and_inv_mem₁₉ _ hx', ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

theorem valuation_lt_one_iff_inv_notMem₁₀ {x : K} (hx : x ≠ 0) : A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rw [one_lt_inv₀ h0]

end Val

section Pl
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem place_valuation_const_eq_one₁₀ (W : HPlace k E) {c : k} (hc : c ≠ 0) :
    W.1.valuation (algebraMap k E c) = 1 := by
  have hc' : algebraMap k E c ≠ 0 := (map_ne_zero _).2 hc
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₉ _ hc', ← map_inv₀]
  exact ⟨W.2.1 c, W.2.1 c⁻¹⟩

theorem exists_valuation_sub_const_lt_one_of_deg_one₂ (W : HPlace k E) (hW : W.deg = 1) {x : E} (hx : x ∈ W.1) :
    ∃ c : k, W.1.valuation (x - algebraMap k E c) < 1 := by
  unfold HPlace.deg at hW
  have h1m : (1 : E) ∈ W.ring := W.1.one_mem
  have hxm : x ∈ W.ring := hx
  have h1 : (⟨1, h1m⟩ : W.ring) ∉ (W.max).comap W.ring.subtype := by
    intro h
    have h' : W.1.valuation 1 < 1 := h
    simp at h'
  have hne : (Submodule.Quotient.mk (⟨1, h1m⟩ : W.ring) :
      W.ring ⧸ (W.max).comap W.ring.subtype) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hW (Submodule.Quotient.mk ⟨x, hxm⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : W.1.valuation (c • (1 : E) - x) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

theorem valuation_uniformizer_zpow_injective₃ (W : HPlace k E) {s : E} (hs : IsUnif W s) {a b : ℤ}
    (h : W.1.valuation s ^ a = W.1.valuation s ^ b) : a = b := by
  have h0 : W.1.valuation s ≠ 0 := Voc_unif_ne_zero W hs
  have h0' : 0 < W.1.valuation s := zero_lt_iff.2 h0
  exact (zpow_right_strictAnti₀ h0' hs.1).injective h

theorem isDivOf_unique₉ (hU : ∀ V : HPlace k E, ∃ t, IsUnif V t) {x : E} {D D' : HDiv k E}
    (h : IsDivOf k E x D) (h' : IsDivOf k E x D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact valuation_uniformizer_zpow_injective₃ V ht ((h V t ht).symm.trans (h' V t ht))

theorem isDivOf_mul₁₂ {x y : E} {D D' : HDiv k E} (h : IsDivOf k E x D)
    (h' : IsDivOf k E y D') : IsDivOf k E (x * y) (D + D') := by
  intro V t ht
  rw [map_mul, h V t ht, h' V t ht, Finsupp.add_apply,
    zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow_zsmul {x : E} {D : HDiv k E} (h : IsDivOf k E x D) (n : ℕ) :
    IsDivOf k E (x ^ n) ((n : ℤ) • D) := by
  intro V t ht
  rw [map_pow, h V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem isDivOf_inv₁₂ {x : E} {D : HDiv k E} (h : IsDivOf k E x D) :
    IsDivOf k E x⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem ne_zero_of_isDivOf₄ (hU : ∀ V : HPlace k E, ∃ t, IsUnif V t) [Nonempty (HPlace k E)]
    {x : E} {D : HDiv k E} (h : IsDivOf k E x D) : x ≠ 0 := by
  rintro rfl
  obtain ⟨V⟩ := ‹Nonempty (HPlace k E)›
  obtain ⟨t, ht⟩ := hU V
  have := h V t ht
  rw [map_zero] at this
  exact (zpow_ne_zero _ (Voc_unif_ne_zero V ht)) this.symm

end Pl

end G
end PadicSections
