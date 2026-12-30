import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.Frames.UnitCoefficients

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace DivisorOfProductInverse

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem divOf_inv {f : C.F} {y : C.Dv} (hD : B.IsDivOf Ω C.F f y) : B.IsDivOf Ω C.F f⁻¹ (-y) := by
  intro V t ht
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem divOf_mul {f f' : C.F} {y y' : C.Dv} (hD : B.IsDivOf Ω C.F f y) (hD' : B.IsDivOf Ω C.F f' y') :
    B.IsDivOf Ω C.F (f * f') (y + y') := by
  intro V t ht
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ hv0]

theorem leadingCoeff_add_mul_of_isDivOf (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) {f f' : C.F} {y y' : C.Dv}
    (hD : B.IsDivOf Ω C.F f y) (hD' : B.IsDivOf Ω C.F f' y') :
    C.lead Φ V (y + y') (f * f') = C.lead Φ V y f * C.lead Φ V y' f' := by
  have ht := Φ.ht V
  have h1 : V.1.valuation f ≤ V.1.valuation (Φ.t V) ^ (-(-(y V))) := by rw [neg_neg, hD V _ ht]
  have h2 : V.1.valuation f' ≤ V.1.valuation (Φ.t V) ^ (-(-(y' V))) := by rw [neg_neg, hD' V _ ht]
  have := LeadingCoefficientMul₂.mul_lead C ht (hc V _ ht).1 (hc V _ ht).2.1 (hc V _ ht).2.2.1 h1 h2
  unfold Cv.lead
  rw [Finsupp.add_apply, neg_add]
  exact this

theorem lead_inv (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) {f : C.F} (hf : f ≠ 0) {y : C.Dv}
    (hD : B.IsDivOf Ω C.F f y) : C.lead Φ V (-y) f⁻¹ * C.lead Φ V y f = 1 := by
  rw [← leadingCoeff_add_mul_of_isDivOf hc Φ V (divOf_inv hD) hD, neg_add_cancel, inv_mul_cancel₀ hf]
  unfold Cv.lead
  rw [Finsupp.zero_apply, neg_zero]
  exact UnitConstantCoefficient.laurent_constantCoeff_one hc (Φ.ht V)

theorem lead_smul (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (V : C.CurvePlace₂) (a : Ω) (f : C.F) (y : C.Dv) :
    C.lead Φ V y (a • f) = a * C.lead Φ V y f := by
  unfold Cv.lead
  have h0 := (hc V _ (Φ.ht V)).2.1 (-(y V)) (-1) 0 0
  have h1 := (hc V _ (Φ.ht V)).2.1 (-(y V)) a f 0
  simp only [smul_zero, add_zero, neg_mul, one_mul, neg_add_cancel] at h0
  rw [add_zero, h0, add_zero] at h1
  exact h1

theorem const_ratio [IsAlgClosed Ω] (hC : C.IsCurveModel) {f f' : C.F} (hf : f ≠ 0) (hf' : f' ≠ 0) {y : C.Dv}
    (hD : B.IsDivOf Ω C.F f y) (hD' : B.IsDivOf Ω C.F f' y) : ∃ a : Ω, a ≠ 0 ∧ f' = a • f := by
  have hq : B.IsDivOf Ω C.F (f' * f⁻¹) 0 := by
    have := divOf_mul hD' (divOf_inv hD)
    rwa [add_neg_cancel] at this
  have hm : f' * f⁻¹ ∈ B.LSp (0 : C.Dv) := by
    rw [mem_riemannRochSpace_iff_neg_le_div hC.1 hq]
    intro V; simp
  obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_mem_riemannRochSpace_zero hC.1 hm
  refine ⟨a, fun h0 => ?_, ?_⟩
  · rw [h0, map_zero] at ha
    exact mul_ne_zero hf' (inv_ne_zero hf) ha
  · rw [Algebra.smul_def, ← ha, mul_assoc, inv_mul_cancel₀ hf, mul_one]

end DivisorOfProductInverse
end PadicSections.G.ThetaVarieties
