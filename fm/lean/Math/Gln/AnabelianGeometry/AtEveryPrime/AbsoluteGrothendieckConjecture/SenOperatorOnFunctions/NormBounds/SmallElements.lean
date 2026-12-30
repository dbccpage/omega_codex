import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.SmallElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nrm_small_of_atEveryPrime (hMAG : MagnusExpansion p) : HomSmallOnLevelAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hC V hVo φ hφ
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨hP, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  have hK : 0 ≤ ∑ r, ‖φ (b r : V)‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  refine ⟨∑ r, ‖φ (b r : V)‖, hK, fun k v hv => ?_⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hv' : ∀ r, ‖μ v [r]‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := fun r => by
    have h := hv _ (nrm_ext_hom p V hμ r)
    rw [nrm_ext_val] at h
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 h)
    rw [zpow_neg, zpow_natCast] at h2
    rw [Real.rpow_neg hp0, Real.rpow_natCast]
    exact h2
  exact norm_additive_le_mul_of_generators p hMAG hP hb hμ φ hφ.1 hφ.2 hK (Real.rpow_nonneg hp0 _)
    (fun r => Finset.single_le_sum (f := fun r => ‖φ (b r : V)‖) (fun r _ => norm_nonneg _)
      (Finset.mem_univ r)) v hv'

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
