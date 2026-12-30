import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.GaloisActionOnSeries.Integrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

theorem actionOnCurveDatum_holds₃ (p : ℕ) [Fact p.Prime] : ActionOnCurveDatum p := by
  intro Fr S D hua hds
  exact ⟨⟨integralSeriesAction D hua, fun σ f => coe_integralSeriesAction D hua σ f, at_actLaws D hua⟩, at_act_coeffs D,
    formalLogarithm_act_ds D hds, formalLogarithm_act_subst_pSeries D, formalLogarithm_act_ua D, fun n σ x => at_act_k D n σ x⟩

end AbsoluteGrothendieck.TiltCurvesLeaf
