import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.GaussFieldBase
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

theorem leafBaseOverGaussField_of_restriction_atEveryPrime (p : ℕ) [Fact p.Prime] (hRes : GaussFieldAbelConverse.RestrictionStatement) : AbsoluteGrothendieck.L0.LeafBaseOverGaussFieldAtEveryPrime p := by
  intro _ d e act c up hHT g G ι
  have hg : d + 1 ≤ g := by simpa using Fintype.card_le_of_embedding ι
  have hB : coordinateNormBounds c up := exists_norm_bounds_of_jointly_injective c up hHT.2.2.1 hHT.2.2.2.1 hHT.2.2.2.2.1
  obtain ⟨W, hW⟩ := exists_finite_values_iSup_norm_mod_zpow c hHT.2.2.1 hHT.2.2.2.2.1
  have hm : 0 < W.card + 1 := Nat.succ_pos _
  obtain ⟨Q⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.fld_exists act (W.card + 1)
  obtain ⟨t, -, ht⟩ := exists_pow_mul_ne_expConvergenceRadius (p := p) W (rootOfPPadicComplex_norm_pos (p := p) hm)
    (rootOfPPadicComplex_norm_lt (p := p) hm) (Nat.lt_succ_self _) (rootOfPPadicComplex_norm_pow (p := p) hm)
  have hav : ∀ a : padicRationalSpace p (d + 1 + e),
      ‖rootOfPPadicComplex p (W.card + 1)‖ ^ t * (⨆ j, ‖c j a‖) ≠ expConvergenceRadius p := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h0 : (⨆ j, ‖c j (0 : padicRationalSpace p (d + 1 + e))‖) = 0 := by simp
      rw [h0, mul_zero]
      exact (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne
    · obtain ⟨w, hw, k, hk⟩ := hW a ha
      rw [hk]
      exact ht w hw k
  obtain ⟨⟨res, hR⟩, -, hHc, hD, -⟩ :=
    hRes p G.CC (gaussFieldSettingZero G) (gaussArithmeticForm G (AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.inertiaFixingSubgroup Q.K) Q.fix_open)
  obtain ⟨N, hN⟩ := exists_gaussFieldLeafBase_dominated G ι hg hHT Q res hR t hm hHc hD hB
  refine ⟨isometricAutFixing (gaussFixedSubfield G Q.K Q.fix_open), inferInstance, isometricAutKrullTopology _, isTopologicalGroup_isometricAutFixing _, isometricAutFixingMulSemiringAction _,
    gaussFieldLeafBase G ι hg hHT Q res hR t N hm hHc hD, gaussBaseOver G ι hg hHT Q res hR t N hm hHc hD, rfl,
    gaussFieldLeafBase_norm_hypotheses G ι hg hHT Q res hR t N hm hHc hD hB hN hav, hN, fun i => y_cast G ι hg i, rfl,
    fun j => rfl, fun γ k => γ.2.2 _ (gaussVariable_mem_gaussArithmeticForm G _ Q.fix_open k), fun σ u hu hσ => ?_⟩
  obtain ⟨γ0, rfl⟩ := hu
  exact exists_isometricAut_lift G _ Q.fix_open res hR σ _ (res γ0).2 hσ

end

end AbsoluteGrothendieck.W71.GaussFieldBase
