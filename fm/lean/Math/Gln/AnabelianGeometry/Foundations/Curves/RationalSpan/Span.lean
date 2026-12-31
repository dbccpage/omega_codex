import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.EffectiveDivisor

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem riemannRochSpaceSpannedOver_of_coefficients (hCf : CurveWithFormSecondClause) : RiemannRochSpaceSpannedOver := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 L D hD
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC0
  set E : C.Dv := D ⊔ 0 with hEdef
  have hEsupp : ∀ V ∈ E.support, C.IsRationalPointOver L V := by
    intro V hV
    refine hD V (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hV ?_)
    rw [hEdef, Finsupp.sup_apply, h0]; simp
  have hEDsupp : ∀ V ∈ (E - D).support, C.IsRationalPointOver L V := by
    intro V hV
    refine hD V (Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hV ?_)
    rw [Finsupp.sub_apply, hEdef, Finsupp.sup_apply, h0]; simp
  have hOvE := isSpannedByFunctionsOver_riemannRochSpace_of_nonneg hCf p K k Ω hp hU C hC0 L E le_sup_right hEsupp
  exact isSpannedByFunctionsOver_riemannRochSpace_of_le p K k Ω hp hU C hC0 hc L D E le_sup_left hEDsupp hOvE

end PadicSections.G.ThetaVarieties
