import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.TwoHalves
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isUnif_un {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) : B.IsUnif V (un C V) := by
  have hex : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex

theorem rs_eq_zero_of_div_dr_un_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (hc : C.HasLaurentCoefficients) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (g : C.F)
    (hg : g / Δ.dr (un C V) ∈ V.1) : Δ.rs V g = 0 := by
  have hun := isUnif_un C hF V
  have h := ((hc V (un C V) hun).2.2.1 (g / Δ.dr (un C V)) 0).1
  have hle : V.1.valuation (g / Δ.dr (un C V)) ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hg
  exact h hle 1 one_pos

theorem mul_div_dr_un_mem_of_mem_om_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (h q : C.F)
    (hh : h ∈ Δ.FormsWithBoundedPoles 0) (hq : q ∈ V.1) : q * h / Δ.dr (un C V) ∈ V.1 := by
  have hun := isUnif_un C hF V
  by_cases h0 : Δ.dr (un C V) = 0
  · rw [h0, div_zero]; exact V.1.zero_mem
  have hin := Cv.curveDivisor_inL_of_mem_riemannRochSpace (C := C) hh V (un C V) hun
  simp only [add_zero] at hin
  have hK := Δ.hK V (un C V) hun
  rw [← V.1.valuation_le_one_iff, map_div₀, map_mul]
  have hv0 : V.1.valuation (Δ.dr (un C V)) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  rw [div_le_one₀ (zero_lt_iff.2 hv0), hK]
  exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hq)).trans hin

end PadicSections.G.Mv
