import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.DerivationFirstCoefficients

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt

theorem curveTaylorMapProperty_holds (p : ℕ) [Fact p.Prime] : CurveTaylorMapProperty p := by
  intro _ Fr S D _ hP
  exact ⟨fun i => ⟨integralSeries_groupLaw D i, constantCoeff_groupLaw D i⟩, subst_groupLaw_curveLog D, ⟨groupLawTaylorHom D, taylorMapLaws_groupLawTaylorHom D, fun f I => rfl⟩,
    curve_taylorCoeff_zero D, fun c f I => taylorCoeff_C_mul D c f I, fun f I => taylorCoeff_curveDerivation_comm D hP f I,
    fun a I => taylorCoeff_unitSeries D a I, exists_derivation_eq_sum_taylorCoeff_single D⟩

end AbsoluteGrothendieck.TiltCurvesLeaf
