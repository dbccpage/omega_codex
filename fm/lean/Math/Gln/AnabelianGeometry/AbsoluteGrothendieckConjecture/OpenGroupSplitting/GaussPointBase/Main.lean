import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.NormHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.LiesOver
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.RamifiedBase.RadiusChoice

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

theorem existsBaseOverOpenImage_holds : existsBaseOverOpenImage := by
  intro p _ _ d e act c up hHT
  obtain ⟨P⟩ := pkg_exists (p := p) d
  have hB : coordinateNormBounds c up := exists_norm_bounds_of_jointly_injective c up hHT.2.2.1 hHT.2.2.2.1 hHT.2.2.2.2.1
  obtain ⟨W, hW⟩ := exists_finite_values_iSup_norm_mod_zpow c hHT.2.2.1 hHT.2.2.2.2.1
  have hm : 0 < W.card + 1 := Nat.succ_pos _
  obtain ⟨Q⟩ := fld_exists act (W.card + 1)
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
  obtain ⟨N, hN⟩ := exists_imageFieldGaussBase_dominated P hHT Q t hm hB
  exact ⟨imageFieldFrame P Q.K, imageFieldGaussBase P hHT Q t N hm, imageFieldGaussBaseOver P hHT Q t N hm,
    gaussPointBase_norm_ta_eq_one P hHT Q t N hm, imageFieldGaussBase_norm_hypotheses P hHT Q t N hm hB hN hav, hN,
    imageFieldGaussBase_monomialVariables P hHT Q t N hm⟩

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
