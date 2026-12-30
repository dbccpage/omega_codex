import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.MagnusBasis.CompletedGroupRingCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Bound
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.MagnusBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nr_fs_top {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {a : Fin h → V}
    (ha : FreeSys p V h a) : FreeSys p (⊤ : Subgroup V) h fun i => ⟨a i, Subgroup.mem_top _⟩ := by
  intro P _ _ hP v
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP v
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨t1.comp_continuous continuous_subtype_val, t2⟩, fun s hs => ?_⟩
  have hc : Continuous (Subgroup.topEquiv (G := V)).symm := continuous_id.subtype_mk _
  rw [← t3 (s.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom) ⟨hs.1.comp_continuous hc, hs.2⟩]
  rfl

theorem nr_basis {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {R0 : ℕ}
    {b0 : Fin R0 → (⊤ : Subgroup F)} (hB : IsFreeProPContinuousAction p H0 F ρ b0) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ProP p V ∧ ∃ (R : ℕ) (b : Fin R → (⊤ : Subgroup V)) (μ : V → List (Fin R) → ℤ_[p]),
      IsFreeProPBasis p ⊤ R b ∧ IsMagnusSeries₂ p b μ := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hB.2.2.1 hV
  obtain ⟨R, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hB.2.2.1 ⟨R0, b0, hB.2.2.2.1⟩ V hV
  have hb := nr_fs_top p ha
  have hA : isJointlyContinuousAction p H0 V (1 : H0 →* MulAut V) := continuous_snd
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H0 V 1 R _ ⟨hB.1, hB.2.1, hPV, hb, hA⟩
  exact ⟨hPV, R, _, μ, hb, hμ⟩

theorem nr_main : AbsoluteGrothendieck.CharacterOnH2FromWeights.Nrm_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ R0 b0 hBH
  have hp : p ≠ 2 := hBH.1
  have hNU := nr_nu p H0 F ρ hBH.2.1 hBH.2.2.1 hBH.2.2.2.2
  refine ⟨fun V hVn hVo j f hf => ?_, fun T hT j => ?_⟩
  · have : V.Normal := hVn
    have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
    have : Fintype (F ⧸ V) := Fintype.ofFinite _
    obtain ⟨-, R, b, μ, hb, hμ⟩ := nr_basis p hBH V hVo
    rcases j with _ | j
    · obtain ⟨ν, H, B, -, -, hDat, -, -⟩ := hNU V hVo R b μ hb hμ 0
      rw [nrm_pol_zero p V f hf]
      exact ⟨_, inferInstance, inferInstance, H, ν, B, 0, hDat, by funext y; simp [co]⟩
    · obtain ⟨ν, H, B, -, -, hDat, -, hrep⟩ := hNU V hVo R b μ hb hμ j
      obtain ⟨d, rfl, -⟩ := hrep f hf
      exact ⟨_, inferInstance, inferInstance, H, ν, B, d, hDat, rfl⟩
  have hVo : IsOpen ((⊤ : Subgroup F) : Set F) := by simp
  have hVn : (⊤ : Subgroup F).Normal := inferInstance
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := nr_basis p hBH ⊤ hVo
  have hNo : ∀ k : ℕ, IsOpen (nrm_N p (⊤ : Subgroup F) k : Set F) :=
    nrm_N_open p (MagnusCoordinates.magnusExpansion_holds₂ p) ⊤ hVo hPV hbV hμV
  have hiff : ∀ (k : ℕ) (v : F), v ∈ nrm_N p (⊤ : Subgroup F) k ↔
      ∀ l : F → ℤ_[p], IsHom p ⊤ l → (p : ℤ_[p]) ^ k ∣ l v :=
    fun k v => ⟨fun h => h.2, fun h => ⟨Subgroup.mem_top v, h⟩⟩
  have hpos : ∀ x : ℝ, 0 ≤ (p : ℝ) ^ x := fun x => Real.rpow_nonneg (Nat.cast_nonneg p) x
  rcases j with _ | j
  · refine ⟨0, fun k => ⟨nrm_N p ⊤ k, nrm_N_normal p ⊤ hVn k, hNo k, hiff k, fun h hh C hC y => ?_⟩⟩
    rw [nrm_pol_zero p _ h hh, map_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (hpos _) ((norm_nonneg _).trans (hC 1))
  · obtain ⟨c, hc⟩ := AbsoluteGrothendieck.SenOperatorTraceBound.senOperator_traceBound_holds p H0 F ρ R0 b0 ⊤ j hBH hVn hVo
    refine ⟨c, fun k => ⟨nrm_N p ⊤ k, nrm_N_normal p ⊤ hVn k, hNo k, hiff k, fun h hh C hCb y => ?_⟩⟩
    have : (nrm_N p (⊤ : Subgroup F) k).Normal := nrm_N_normal p ⊤ hVn k
    have : Finite (F ⧸ nrm_N p (⊤ : Subgroup F) k) := Subgroup.quotient_finite_of_isOpen _ (hNo k)
    have : Fintype (F ⧸ nrm_N p (⊤ : Subgroup F) k) := Fintype.ofFinite _
    obtain ⟨-, R, b, μ, hb, hμ⟩ := nr_basis p hBH (nrm_N p ⊤ k) (hNo k)
    obtain ⟨ν, H, B, hν, hH, hDat, -, hrep⟩ := hNU (nrm_N p ⊤ k) (hNo k) R b μ hb hμ j
    obtain ⟨d, rfl, hd⟩ := hrep h hh
    obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative p _ H B hp hDat.1 hDat.2.1
    have hνρ : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B σ i i' * ν y i' := by
      intro σ hσ y i
      have e := hDat.2.2 σ hσ y i
      rwa [ac, dif_pos σ.2] at e
    have hΘb := hc k (nrm_N p ⊤ k) (fun v => Iff.rfl) R b μ ν hb hμ hν H B Θ hDat.1 hH hνρ
      hDat.2.1 hΘ
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCb 1)
    rw [hT _ H ν B Θ hDat hΘ d]
    apply nrm_co_bound p _ ν (mul_nonneg (hpos _) hC0)
    intro i'
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (hpos _) hC0)
    intro i _
    rw [norm_mul, mul_comm ‖d i‖]
    exact mul_le_mul (hΘb i i') (hd C hCb i) (norm_nonneg _) (hpos _)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.MagnusBasis
