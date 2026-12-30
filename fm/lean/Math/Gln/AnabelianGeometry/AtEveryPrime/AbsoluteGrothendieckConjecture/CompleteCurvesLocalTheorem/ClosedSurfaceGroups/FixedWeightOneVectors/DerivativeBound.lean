import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.DerivativeBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem proP_and_exists_freeBasis_magnus₂_atEveryPrime {R0 : ℕ} {b0 : Fin R0 → (⊤ : Subgroup F)} (hB : IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b0) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) : ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hP : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hB.2.2.1 hV
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hB.2.2.1 ⟨R0, b0, hB.2.2.2.1⟩ V hV
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p H0 V 1 h _
    ⟨hB.1, hB.2.1, hP, AbsoluteGrothendieck.DeterminantFactorization.Hi.hi_top ha, continuous_snd⟩
  exact ⟨hP, h, _, μ, AbsoluteGrothendieck.DeterminantFactorization.Hi.hi_top ha, hμ⟩

theorem hc_bound_atEveryPrime {R0 : ℕ} {b0 : Fin R0 → (⊤ : Subgroup F)} (hB : IsFreeProPContinuousActionAtEveryPrime p H0 F ρ b0)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hVn : V.Normal)
    (hVo : IsOpen (V : Set F)) : ∃ c : ℝ, ∀ k : ℕ, IsOpen (nrm_N p V k : Set F) ∧
      ∀ h ∈ Pol p (nrm_N p V k) 2, h ∈ Fn p (ac p ρ) ∧
        ∀ C : ℝ, (∀ y, ‖h y‖ ≤ C) → ∀ y, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C := by
  classical
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := proP_and_exists_freeBasis_magnus₂_atEveryPrime hB V hVo
  have hNo : ∀ k, IsOpen (nrm_N p V k : Set F) := nrm_N_open p (magnusExpansion_holds₂ p) V hVo hPV hbV hμV
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.SenOperatorTraceBound.senOperator_traceBound_holds_atEveryPrime p H0 F ρ R0 b0 V 1 hB hVn hVo
  refine ⟨c, fun k => ⟨hNo k, fun h hh => ?_⟩⟩
  have : (nrm_N p V k).Normal := nrm_N_normal p V hVn k
  have : Finite (F ⧸ nrm_N p V k) := Subgroup.quotient_finite_of_isOpen _ (hNo k)
  haveI : Fintype (F ⧸ nrm_N p V k) := Fintype.ofFinite _
  obtain ⟨hPN, R, b, μ, hb, hμ⟩ := proP_and_exists_freeBasis_magnus₂_atEveryPrime hB (nrm_N p V k) (hNo k)
  obtain ⟨H, B, hH, hDat⟩ := hc_nu hB.2.1 hB.2.2.2.2 (nrm_N p V k) (hNo k) hPN μ hb hμ 1
  obtain ⟨d, rfl, hd⟩ := cosetMagnusCoordinate_exp p (nrm_N p V k) μ 1 (magnusExpansion_holds₂ p) (hNo k) hPN hb hμ h hh
  refine ⟨⟨_, inferInstance, inferInstance, H, _, B, d, hDat, rfl⟩, fun C hCb y => ?_⟩
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p _ H B hB.1 hDat.1 hDat.2.1
  have hΘb := hc k (nrm_N p V k) (fun v => Iff.rfl) R b μ _ hb hμ (cosetMagnusCoordinate_coset p _ μ 1) H B Θ hDat.1 hH
    (fun σ hσ y i => by
      have e := hDat.2.2 σ hσ y i
      rwa [ac, dif_pos σ.2] at e) hDat.2.1 hΘ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
  rw [hT _ H _ B Θ hDat hΘ d]
  apply nrm_co_bound p _ _ (mul_nonneg (hpos _) hC0)
  intro i'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hpos _) hC0)
  intro i _
  rw [norm_mul, mul_comm ‖d i‖]
  exact mul_le_mul (hΘb i i') (hd C hCb i) (norm_nonneg _) (hpos _)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
