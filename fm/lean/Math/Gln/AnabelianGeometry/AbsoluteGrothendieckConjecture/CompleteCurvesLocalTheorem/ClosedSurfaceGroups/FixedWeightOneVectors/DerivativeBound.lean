import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.WeightOneBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem proP_and_exists_freeBasis_magnus₂ {R0 : ℕ} {b0 : Fin R0 → (⊤ : Subgroup F)} (hB : IsFreeProPContinuousAction p H0 F ρ b0) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) : ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hP : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hB.2.2.1 hV
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hB.2.2.1 ⟨R0, b0, hB.2.2.2.1⟩ V hV
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H0 V 1 h _
    ⟨hB.1, hB.2.1, hP, AbsoluteGrothendieck.DeterminantFactorization.Hi.hi_top ha, continuous_snd⟩
  exact ⟨hP, h, _, μ, AbsoluteGrothendieck.DeterminantFactorization.Hi.hi_top ha, hμ⟩

theorem hc_nu (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hAct : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) [V.Normal]
    [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)] (hV : IsOpen (V : Set F)) (hPV : ProP p V) {R : ℕ}
    {b : Fin R → (⊤ : Subgroup V)} (μ : V → List (Fin R) → ℤ_[p]) (hF : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ)
    (j : ℕ) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix _ _ ℤ_[p]),
      H ≤ H0 ∧ Dat p (ac p ρ) H (cosetMagnusCoordinate p V μ j) B := by
  have hM := magnusExpansion_holds₂ p
  obtain ⟨H, hHo, hHH0, hK⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hAct V hV
  have hmul : ∀ σ ∈ H, ∀ τ ∈ H, ∀ y, ac p ρ (σ * τ) y = ac p ρ σ (ac p ρ τ y) := by
    intro σ hσ τ hτ y
    have hσ0 : σ ∈ H0 := hHH0 hσ
    have hτ0 : τ ∈ H0 := hHH0 hτ
    have h1 : σ * τ ∈ H0 := H0.mul_mem hσ0 hτ0
    simp only [ac, dif_pos h1, dif_pos hσ0, dif_pos hτ0]
    rw [show (⟨σ * τ, h1⟩ : H0) = ⟨σ, hσ0⟩ * ⟨τ, hτ0⟩ from rfl, map_mul, MulAut.mul_apply]
  have hcont : ∀ y i, Tendsto (fun σ => cosetMagnusCoordinate p V μ j (ac p ρ σ y) i)
      (𝓝[(H : Set (padicInertiaSubgroup p))] 1) (𝓝 (cosetMagnusCoordinate p V μ j y i)) := by
    intro y i
    have h1 : ContinuousOn (fun σ => ac p ρ σ y) (H0 : Set (padicInertiaSubgroup p)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (H0 : Set (padicInertiaSubgroup p)).domRestrict (fun σ => ac p ρ σ y) = fun σ : H0 => ρ σ y := by
        funext σ
        show ac p ρ (σ : padicInertiaSubgroup p) y = ρ σ y
        simp only [ac]
        rw [dif_pos (show (σ : padicInertiaSubgroup p) ∈ H0 from σ.2)]
        rfl
      rw [this]
      exact hAct.comp (continuous_id.prodMk continuous_const)
    have h2 := (h1 1 H0.one_mem).mono (show (H : Set (padicInertiaSubgroup p)) ⊆ H0 from hHH0)
    have h3 : ac p ρ 1 y = y := by
      simp only [ac, dif_pos H0.one_mem]
      rw [show (⟨1, H0.one_mem⟩ : H0) = 1 from rfl, map_one, MulAut.one_apply]
    rw [ContinuousWithinAt, h3] at h2
    exact ((cosetMagnusCoordinate_cont p V μ j hV hμ.1 i).tendsto y).comp h2
  have hfin : ∀ σ ∈ H, ∀ i, ∃ d : (F ⧸ V) × W0 R j → ℂ_[p], ∀ y,
      padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ac p ρ σ y) i) = co p d (cosetMagnusCoordinate p V μ j) y := by
    intro σ hσ i
    have hσ0 : σ ∈ H0 := hHH0 hσ
    have hac : ∀ y, ac p ρ σ y = ρ ⟨σ, hσ0⟩ y := fun y => by simp only [ac, dif_pos hσ0]
    have htc : Continuous fun y => ρ ⟨σ, hσ0⟩ y := hAct.comp (continuous_const.prodMk continuous_id)
    have polarization_condition : (fun y => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ρ ⟨σ, hσ0⟩ y) i)) ∈ Pol p V (j + 1) := by
      refine ⟨(cosetMagnusCoordinate_pol p V μ j hV hμ i).1.comp htc, ?_⟩
      intro l hl hlen y
      show dif l (fun z => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (ρ ⟨σ, hσ0⟩ (z * y)) i)) = 0
      simp only [map_mul]
      rw [AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle.co_dif_hom (ρ ⟨σ, hσ0⟩) l (fun w => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (w * ρ ⟨σ, hσ0⟩ y) i))]
      refine (cosetMagnusCoordinate_pol p V μ j hV hμ i).2 _ ?_ (by simp [hlen]) _
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact (hK ⟨σ, hσ0⟩ hσ u).2 (hl u hu)
    obtain ⟨d, hd, -⟩ := cosetMagnusCoordinate_exp p V μ j hM hV hPV hF hμ _ polarization_condition
    exact ⟨d, fun y => by rw [hac]; exact congrFun hd y⟩
  obtain ⟨B, hB⟩ := SenOperatorExistence.representingMatricesExist_holds p F ((F ⧸ V) × W0 R j) (ac p ρ) H (cosetMagnusCoordinate p V μ j) hHo hmul
    (cosetMagnusCoordinate_span p V μ j hM hV hPV hF hμ) hcont hfin
  exact ⟨H, B, hHH0, hB⟩

theorem hc_bound {R0 : ℕ} {b0 : Fin R0 → (⊤ : Subgroup F)} (hB : IsFreeProPContinuousAction p H0 F ρ b0)
    (T : Module.End ℂ_[p] (F → ℂ_[p])) (hT : IsSen p (ac p ρ) T) (V : Subgroup F) (hVn : V.Normal)
    (hVo : IsOpen (V : Set F)) : ∃ c : ℝ, ∀ k : ℕ, IsOpen (nrm_N p V k : Set F) ∧
      ∀ h ∈ Pol p (nrm_N p V k) 2, h ∈ Fn p (ac p ρ) ∧
        ∀ C : ℝ, (∀ y, ‖h y‖ ≤ C) → ∀ y, ‖T h y‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C := by
  classical
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := proP_and_exists_freeBasis_magnus₂ hB V hVo
  have hNo : ∀ k, IsOpen (nrm_N p V k : Set F) := nrm_N_open p (magnusExpansion_holds₂ p) V hVo hPV hbV hμV
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.SenOperatorTraceBound.senOperator_traceBound_holds p H0 F ρ R0 b0 V 1 hB hVn hVo
  refine ⟨c, fun k => ⟨hNo k, fun h hh => ?_⟩⟩
  have : (nrm_N p V k).Normal := nrm_N_normal p V hVn k
  have : Finite (F ⧸ nrm_N p V k) := Subgroup.quotient_finite_of_isOpen _ (hNo k)
  haveI : Fintype (F ⧸ nrm_N p V k) := Fintype.ofFinite _
  obtain ⟨hPN, R, b, μ, hb, hμ⟩ := proP_and_exists_freeBasis_magnus₂ hB (nrm_N p V k) (hNo k)
  obtain ⟨H, B, hH, hDat⟩ := hc_nu hB.2.1 hB.2.2.2.2 (nrm_N p V k) (hNo k) hPN μ hb hμ 1
  obtain ⟨d, rfl, hd⟩ := cosetMagnusCoordinate_exp p (nrm_N p V k) μ 1 (magnusExpansion_holds₂ p) (hNo k) hPN hb hμ h hh
  refine ⟨⟨_, inferInstance, inferInstance, H, _, B, d, hDat, rfl⟩, fun C hCb y => ?_⟩
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ H B hB.1 hDat.1 hDat.2.1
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
