import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.FiniteGeneration
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.SpanSaturated

namespace PadicSections.G.ThetaVarieties

theorem posDefQuadraticPadicRankStatement_holds : PosDefQuadraticPadicRankStatement := by
  intro l _ H _ q N r hq hr
  have hfin := PadicSections.G.SaturationFiniteness.finite hq r hr
  have htf : Module.IsTorsionFree ℤ H := Module.IsTorsionFree.of_smul_eq_zero (fun n x h => by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (PadicSections.G.PureSubgroupDivisibility.tf hq hn h))
  exact ⟨hfin, fun v hv => PadicSections.G.SpanSaturation₂.span_sat r hr v hv⟩

end PadicSections.G.ThetaVarieties
