import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.EffectivePushforward
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

theorem effective_eq_add_div_of_sub_principal {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    (hF : B.IsFunField Ω F) {D0 Df E' : B.HDiv Ω F} {f : F} (hf0 : f ≠ 0)
    (hspan : B.LSp D0 = Submodule.span Ω {f}) (hDf : B.IsDivOf Ω F f Df) (hE' : 0 ≤ E')
    (hP : E' - (D0 + Df) ∈ B.Prin Ω F) : E' = D0 + Df := by
  obtain ⟨g, hg0, hg⟩ := hP
  have hfg := isDivOf_mul_add₁₅ hDf hg
  have hmem : f * g ∈ B.LSp D0 := by
    refine mem_of_eff hfg ?_
    have e : Df + (E' - (D0 + Df)) + D0 = E' := by abel
    rw [e]; exact hE'
  rw [hspan, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Algebra.smul_def, mul_comm] at hc
  have hgc : g = algebraMap Ω F c := (mul_left_cancel₀ hf0 hc).symm
  have hc0 : c ≠ 0 := by rintro rfl; apply hg0; rw [hgc, map_zero]
  rw [hgc] at hg
  exact sub_eq_zero.1 (divisor_eq_zero_of_isDivOf_algebraMap hF hc0 hg)

end PadicSections.G.ThetaVarieties
