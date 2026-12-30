import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.UniformizerPowerCoefficients

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LeadingCoefficientMul

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem lead (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (m : ℤ) (f : C.F)
    (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m)) :
    V.1.valuation (f - algebraMap Ω C.F (C.cf V t m f) * t ^ (-m)) ≤
      V.1.valuation t ^ (-(m - 1)) := by
  refine ((hc V t ht).2.2.1 _ (m - 1)).2 ?_
  intro j hj
  rw [LaurentCoefficientShift.laurentCoeff_sub₃ hc ht, LaurentCoefficientShift.laurentCoeff_smul₂ hc ht, LaurentCoefficientShift.laurentCoeff_uniformizer_zpow_neg hc ht]
  by_cases hjm : j = m
  · subst hjm; simp
  · rw [if_neg hjm, mul_zero, sub_zero]
    exact ((hc V t ht).2.2.1 f m).1 hf j (by omega)

theorem vle_mul {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {x y : C.F} {m n : ℤ}
    (hx : V.1.valuation x ≤ V.1.valuation t ^ (-m)) (hy : V.1.valuation y ≤ V.1.valuation t ^ (-n)) :
    V.1.valuation (x * y) ≤ V.1.valuation t ^ (-(m + n)) := by
  rw [map_mul, neg_add, zpow_add₀ (by simpa using Cv.ne_zero_of_isUnif₁₀ V ht)]
  exact mul_le_mul' hx hy

theorem vle_mono {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {x : C.F} {m n : ℤ} (hmn : m ≤ n)
    (hx : V.1.valuation x ≤ V.1.valuation t ^ (-m)) : V.1.valuation x ≤ V.1.valuation t ^ (-n) := by
  refine hx.trans ?_
  have h0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  have h1 : V.1.valuation t ≤ 1 := ht.1.le
  obtain ⟨d, hd⟩ : ∃ d : ℕ, -m = -n + d := ⟨(n - m).toNat, by omega⟩
  rw [hd, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' h1 d)

theorem valuation_const_mul_zpow_neg_le {V : C.CurvePlace₂} {t : C.F} (b : Ω) (m : ℤ) :
    V.1.valuation (algebraMap Ω C.F b * t ^ (-m)) ≤ V.1.valuation t ^ (-m) := by
  rw [map_mul, map_zpow₀]
  exact mul_le_of_le_one_left' (Cv.curve_valuation_const_le_one V b)

theorem laurentCoeff_mul (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (m n : ℤ) (f g : C.F)
    (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m)) (hg : V.1.valuation g ≤ V.1.valuation t ^ (-n)) :
    C.cf V t (m + n) (f * g) = C.cf V t m f * C.cf V t n g := by
  have t0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  set α := C.cf V t m f
  set β := C.cf V t n g
  set f₁ := f - algebraMap Ω C.F α * t ^ (-m) with hf₁
  set g₁ := g - algebraMap Ω C.F β * t ^ (-n) with hg₁
  have h1 := lead hc ht m f hf
  have h2 := lead hc ht n g hg
  have e : f * g = algebraMap Ω C.F (α * β) * t ^ (-(m + n)) +
      ((algebraMap Ω C.F α * t ^ (-m)) * g₁ + (algebraMap Ω C.F β * t ^ (-n)) * f₁ + f₁ * g₁) := by
    rw [hf₁, hg₁, map_mul, neg_add, zpow_add₀ t0]; ring
  have hR : V.1.valuation ((algebraMap Ω C.F α * t ^ (-m)) * g₁ + (algebraMap Ω C.F β * t ^ (-n)) * f₁ + f₁ * g₁)
      ≤ V.1.valuation t ^ (-(m + n - 1)) := by
    have a1 : V.1.valuation ((algebraMap Ω C.F α * t ^ (-m)) * g₁) ≤ V.1.valuation t ^ (-(m + n - 1)) := by
      have := vle_mul ht (valuation_const_mul_zpow_neg_le (t := t) (V := V) α m) h2
      rwa [show m + (n - 1) = m + n - 1 by ring] at this
    have a2 : V.1.valuation ((algebraMap Ω C.F β * t ^ (-n)) * f₁) ≤ V.1.valuation t ^ (-(m + n - 1)) := by
      have := vle_mul ht (valuation_const_mul_zpow_neg_le (t := t) (V := V) β n) h1
      rwa [show n + (m - 1) = m + n - 1 by ring] at this
    have a3 : V.1.valuation (f₁ * g₁) ≤ V.1.valuation t ^ (-(m + n - 1)) :=
      vle_mono ht (by omega) (vle_mul ht h1 h2)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le a1 a2)) a3)
  have hz := ((hc V t ht).2.2.1 _ (m + n - 1)).1 hR (m + n) (by omega)
  have hl := (hc V t ht).2.1 (m + n) (α * β) (t ^ (-(m + n)))
    ((algebraMap Ω C.F α * t ^ (-m)) * g₁ + (algebraMap Ω C.F β * t ^ (-n)) * f₁ + f₁ * g₁)
  rw [← Algebra.smul_def] at e
  rw [e, hl, hz, LaurentCoefficientShift.laurentCoeff_uniformizer_zpow_neg hc ht, if_pos rfl]
  ring

end LeadingCoefficientMul

end PadicSections.G.Mv
