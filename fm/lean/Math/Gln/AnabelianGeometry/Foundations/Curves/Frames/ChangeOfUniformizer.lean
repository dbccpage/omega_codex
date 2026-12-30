import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Frames.UnitCoefficients

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace UniformizerChange

open PadicSections.B UnitConstantCoefficient

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem unif_ratio {V : C.CurvePlace₂} {t t' : C.F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation (t' / t) = 1 := by
  have e := place_valuation_eq_of_isUnif ht ht'
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  rw [map_div₀, e.symm, div_self h0]

theorem change (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t t' : C.F} (ht : IsUnif V t) (ht' : IsUnif V t')
    {h : C.F} {n : ℤ} (hv : V.1.valuation h ≤ V.1.valuation t ^ (-n)) :
    C.cf V t' n h = C.cf V t 0 (t' / t) ^ n * C.cf V t n h := by
  have ht0 : t ≠ 0 := Cv.ne_zero_of_isUnif₁₀ V ht
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hu := unif_ratio ht ht'
  have e : t' ^ n * h = (t' / t) ^ n * (t ^ n * h) := by
    rw [div_zpow, ← mul_assoc, div_mul_cancel₀ _ (zpow_ne_zero n ht0)]
  have hx : V.1.valuation (t ^ n * h) ≤ 1 := by
    rw [map_mul, map_zpow₀]
    calc V.1.valuation t ^ n * V.1.valuation h ≤ V.1.valuation t ^ n * V.1.valuation t ^ (-n) :=
          by gcongr
      _ = 1 := by rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
  have hy : V.1.valuation ((t' / t) ^ n) = 1 := by rw [map_zpow₀, hu, one_zpow]
  have hmem : t' ^ n * h ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, e, map_mul, hy, one_mul]; exact hx
  rw [shift hc ht' n h, ← (hc V t' ht').2.2.2 _ hmem, (hc V t ht).2.2.2 _ hmem, e,
    constantCoeff_mul_of_valuation_le_one hc ht hy.le hx, constantCoeff_zpow_of_valuation_eq_one hc ht hu, ← shift hc ht n h]

end UniformizerChange
end PadicSections.G.ThetaVarieties
