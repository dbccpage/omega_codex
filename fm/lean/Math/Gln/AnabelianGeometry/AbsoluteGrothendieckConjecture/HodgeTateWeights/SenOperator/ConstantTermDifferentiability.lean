import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.RadiusChange.Limit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top
  MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rep_constantCoeff_eq_constantCoeff_action {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (v : Fin R → padicComplexPowerSeries p h) :
    semilinearMatrixAction p (repMatrixComplexPadic p fun σ => (U σ).map constantCoeff) σ (fun i => constantCoeff (v i)) =
      fun i => constantCoeff (semilinearVectorAction₂ p act U σ v i) := by
  funext i
  rw [semilinearMatrixAction, tsum_fintype]
  simp only [semilinearVectorAction₂, cocycleOverPadicComplex, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, constantCoeff_map,
    cc_actA, repMatrixComplexPadic, padicIntToComplexPadic]

theorem hasSenDerivAt_constantCoeff {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (c0 : ℂ_[p]) (hc0 : 0 < ‖c0‖) (hc1 : ‖c0‖ < 1) (H1 : Subgroup (padicInertiaSubgroup p)) (v w : Fin R → padicComplexPowerSeries p h)
    (hD : hasSenDerivativeAtRadius p act ‖c0‖ H1 U v w) :
    hasSenDerivAt p H1 (repMatrixComplexPadic p fun σ => (U σ).map constantCoeff) (fun i => constantCoeff (v i))
      (fun i => constantCoeff (w i)) := by
  obtain ⟨hv, hw, Hv, hHv, hHvH, hfix, hT⟩ := hD
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hv, hHv, hHvH, fun σ hσ h1 => ?_, ?_⟩
  · rw [rep_constantCoeff_eq_constantCoeff_action, hfix σ hσ (by rw [show inertiaCyclotomicCharVal p σ = ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) from rfl, h1,
      Units.val_one])]
  have hS : {σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1} = {σ : padicInertiaSubgroup p | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1} :=
    Set.ext fun σ => and_congr_right fun _ => not_congr Units.val_eq_one.symm
  rw [hS]
  refine squeeze_zero' (Eventually.of_forall fun σ => Real.iSup_nonneg fun i => norm_nonneg _)
    (Eventually.of_forall fun σ => ?_) hT
  set g : Fin R → padicComplexPowerSeries p h := fun i =>
    C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (semilinearVectorAction₂ p act U σ v i - v i) - w i with hgdef
  have hg : ∀ i, g i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c0‖ := fun i => by
    have ha : semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c0‖ :=
      AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.cocycleTwistedAction_mem_tateAlgebraEqualRadius (Y := semilinearSeriesAction₂ p act) (a := fun σ => Matrix.of (openActionMatrixEntry p act σ))
        (fun _ _ => rfl) hc0 hc1 U σ v hv i
    refine (tateAlgebraEqualRadius ℂ_[p] h ‖c0‖).sub_mem ?_ (hw i)
    rw [← smul_eq_C_mul]
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.tateSubmodule (C' := ℂ_[p]) (g := h) ‖c0‖).smul_mem _
      ((tateAlgebraEqualRadius ℂ_[p] h ‖c0‖).sub_mem ha (hv i))
  have hg0 : 0 ≤ vectorGaussNorm ‖c0‖ g := Real.iSup_nonneg fun i =>
    (mul_nonneg (norm_nonneg _) (pow_nonneg hc0.le _)).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.norm_coeff_mul_pow_le_polyradiusGaussNorm (hg i) 0)
  show vectorSupNorm p _ ≤ vectorGaussNorm ‖c0‖ g
  refine Real.iSup_le (fun i => ?_) hg0
  have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.Split.norm_coeff_mul_weight_le_vectorGaussNorm hg i 0
  simp only [Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply] at h2
  refine le_of_eq_of_le ?_ h2
  rw [rep_constantCoeff_eq_constantCoeff_action act]
  simp only [g, map_sub, map_mul, constantCoeff_C, map_one]
  rfl

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
