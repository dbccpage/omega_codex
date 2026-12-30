import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem prod_bicharacter_eq_bicharacter_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (y : T.Λ)
    {n : ℕ} (Z : Fin n → T.M) : ∏ i, T.χv y (Z i) = T.χv y (∑ i, Z i) := by
  unfold ThetaVarietyData.χv
  rw [map_sum, toMul_sum, Units.coe_prod]

theorem specialization_zero_eq_zero {Ω : Type} [Field Ω] {s : Sp Ω} {b : Ω} (h : s.SpecializesTo₂ 0 b) : b = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have : (⟨0, h0⟩ : s.w) = 0 := rfl
  rw [this, map_zero]

theorem section_quasi_periodic {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    (hf : f ∈ T.Sec L n A) (X : T.M) (y : T.M) (hy : y ∈ T.Λ) :
    f (X + y) = T.cx y ^ n * T.χx y (n • X + A) * f X := by
  obtain ⟨B, hB, hsB, hFB⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A {X} hA
  have hX : T.ThetaTranslateProduct B X ≠ 0 := hFB X (by simp)
  have hR := (hf B hB hsB).1 X hX
  have hper : f (X + y) / T.ThetaTranslateProduct B (X + y) = f X / T.ThetaTranslateProduct B X := hR.2.1 y hy
  have e : T.ThetaTranslateProduct B (X + y) = T.cx y ^ n * T.χx y (n • X + A) * T.ThetaTranslateProduct B X := by
    unfold ThetaVarietyData.ThetaTranslateProduct
    have : ∀ i, T.ϑ (X + y + B i) = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) * T.χv ⟨y, hy⟩ (X + B i) * T.ϑ (X + B i) := by
      intro i
      rw [show X + y + B i = X + B i + ((⟨y, hy⟩ : T.Λ) : T.M) by simp only []; abel]
      exact hT.o1 _ _
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_bicharacter_eq_bicharacter_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hsB]
    simp only [ThetaVarietyData.cx, ThetaVarietyData.χx, dif_pos hy]
  have hY : T.ThetaTranslateProduct B (X + y) ≠ 0 := by
    rw [e]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hX
    · simp only [ThetaVarietyData.cx, dif_pos hy]; exact pow_ne_zero _ (Units.ne_zero _)
    · simp only [ThetaVarietyData.χx, dif_pos hy, ThetaVarietyData.χv]; exact Units.ne_zero _
  rw [e] at hper hY
  field_simp at hper
  have hk : T.cx y ^ n * T.χx y (n • X + A) ≠ 0 := left_ne_zero_of_mul hY
  rw [div_eq_iff hk] at hper
  rw [hper]; ring

theorem section_reduction_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M} {f : T.M → Ω} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    (hf : f ∈ T.Sec L n A) (s : Sp Ω) (X : T.M) (hs : s.IsSpecializationOver L) (h0 : f X = 0) :
    f (T.red s X) = 0 := by
  obtain ⟨B, hB, hsB, hFB⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A {T.red s X} hA
  have hX : T.ThetaTranslateProduct B (T.red s X) ≠ 0 := hFB _ (by simp)
  have hto := (hf B hB hsB).2 s X hs hX
  simp only [h0, zero_div] at hto
  have := specialization_zero_eq_zero hto
  rcases div_eq_zero_iff.1 this with h1 | h1
  · exact h1
  · exact absurd h1 hX

end PadicSections.G.ThetaVarieties
