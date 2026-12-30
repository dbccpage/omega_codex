import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LeadingCoefficientTransfer

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C C₁ : Cv K Ω}

theorem vt (j : C.F →ₐ[Ω] C₁.F) {W : C₁.CurvePlace₂} {t : C.F} {u : C₁.F} {m n : ℤ}
    (hP : W.1.valuation (j t) ^ m = W.1.valuation u ^ n) :
    W.1.valuation (j t ^ (-m)) = W.1.valuation u ^ (-n) := by
  rw [map_zpow₀, zpow_neg, hP, zpow_neg]

theorem trans (hc : C.HasLaurentCoefficients) (hc₁ : C₁.HasLaurentCoefficients) (j : C.F →ₐ[Ω] C₁.F) {V : C.CurvePlace₂} {W : C₁.CurvePlace₂}
    (hWV : W.1.comap j.toRingHom = V.1) {t : C.F} {u : C₁.F} (ht : B.IsUnif V t)
    (hu : B.IsUnif W u) (m n : ℤ) (hP : W.1.valuation (j t) ^ m = W.1.valuation u ^ n) (f : C.F)
    (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m)) :
    W.1.valuation (j f) ≤ W.1.valuation u ^ (-n) ∧
      C₁.cf W u n (j f) = C.cf V t m f * C₁.cf W u n (j t ^ (-m)) := by
  have t0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  have tm0 : t ^ (-m) ≠ 0 := zpow_ne_zero _ t0
  have cmp := ValuationComparison₂.le_iff j.toRingHom V.1 W.1 hWV
  have hvt := vt j hP
  have hjt : W.1.valuation (j t) ≤ W.1.valuation u :=
    hu.2 _ (ValuationComparison₂.lt_one j.toRingHom V.1 W.1 hWV t ht.1)
  refine ⟨?_, ?_⟩
  · have h1 := (cmp f (t ^ (-m)) tm0).1 (by rwa [map_zpow₀])
    change W.1.valuation (j f) ≤ W.1.valuation (j (t ^ (-m))) at h1
    rwa [map_zpow₀ j, hvt] at h1
  · set α := C.cf V t m f
    have hl := LeadingCoefficientMul.lead hc ht m f hf
    set f₁ := f - algebraMap Ω C.F α * t ^ (-m) with hf₁
    have hv1 := (cmp f₁ (t ^ (-(m - 1))) (zpow_ne_zero _ t0)).1 (by rwa [map_zpow₀])
    change W.1.valuation (j f₁) ≤ W.1.valuation (j (t ^ (-(m - 1)))) at hv1
    have hv2 : W.1.valuation (j f₁) ≤ W.1.valuation u ^ (-(n - 1)) := by
      refine hv1.trans ?_
      have u0 : W.1.valuation u ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ W hu
      have jt0 : W.1.valuation (j t) ≠ 0 := by simpa using (map_ne_zero j).2 t0
      rw [map_zpow₀ j, map_zpow₀, show -(m - 1) = -m + 1 by ring, zpow_add₀ jt0, zpow_one,
        show -(n - 1) = -n + 1 by ring, zpow_add₀ u0, zpow_one, ← map_zpow₀, hvt]
      exact mul_le_mul' le_rfl hjt
    have hz := ((hc₁ W u hu).2.2.1 _ (n - 1)).1 hv2 n (by omega)
    have e : j f = α • (j t ^ (-m)) + j f₁ := by
      rw [hf₁, map_sub, map_mul, AlgHom.commutes, map_zpow₀, Algebra.smul_def]; ring
    rw [e, (hc₁ W u hu).2.1, hz, add_zero]

theorem nz (hc₁ : C₁.HasLaurentCoefficients) {W : C₁.CurvePlace₂} {u : C₁.F} (hu : B.IsUnif W u) (n : ℤ) (x : C₁.F)
    (hx : W.1.valuation x = W.1.valuation u ^ (-n)) : C₁.cf W u n x ≠ 0 := by
  intro h0
  have u0 : W.1.valuation u ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ W hu
  have hle : ∀ i, n - 1 < i → C₁.cf W u i x = 0 := by
    intro i hi
    rcases eq_or_lt_of_le (show n ≤ i by omega) with hi' | hi'
    · rw [← hi']; exact h0
    · exact ((hc₁ W u hu).2.2.1 x n).1 hx.le i hi'
  have hv := ((hc₁ W u hu).2.2.1 x (n - 1)).2 hle
  rw [hx, show -(n - 1) = -n + 1 by ring, zpow_add₀ u0, zpow_one] at hv
  have hpos : W.1.valuation u ^ (-n) ≠ 0 := zpow_ne_zero _ u0
  have := Cv.le_of_mul_le_mul_left_of_ne_zero (b := 1) (c := W.1.valuation u) hpos (by rw [mul_one]; exact hv)
  exact absurd hu.1 (not_lt.2 this)

end LeadingCoefficientTransfer

end PadicSections.G.Mv
