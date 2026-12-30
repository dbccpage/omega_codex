import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Multiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Dimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.CuspClassCount
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem coe_mem_cyc_of_mem_cyc {W : Subgroup F} (w d : W) (h : d ∈ Cyc w) : (d : F) ∈ Cyc (w : F) := by
  have hle : Cyc w ≤ (Cyc (w : F)).comap W.subtype :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ (w : F)))
      ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val)
  exact hle h

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cusps_malnormal_openSubgroup (hp : p ≠ 2) (hP : ProP p F) (W : Subgroup F) (hW : IsOpen (W : Set F))
    {g' n' : ℕ} (α' β' : Fin g' → W) (y : Fin n' → W) (hM : MarkSys p α' β' y) :
    (∀ e, (y e : F) ≠ 1) ∧ ∀ e e' (s z : F), s ∈ W → z ≠ 1 → z ∈ Cyc (y e : F) →
      s * z * s⁻¹ ∈ Cyc (y e' : F) → e = e' ∧ s ∈ Cyc (y e : F) := by
  have hWc : IsClosed (W : Set F) := W.isClosed_of_isOpen hW
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWc.isCompact
  obtain ⟨h1, -, h3⟩ := cuspDifferenceLowersWeight_holds₂ p hp W g' n' α' β' y (OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW) hM
  refine ⟨fun e h => (h1 e).1 (Subtype.ext h), fun e e' s z hs hz hze hsz => ?_⟩
  have hzW : z ∈ W :=
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (y e).2) hWc) hze
  let s' : W := ⟨s, hs⟩
  let z' : W := ⟨z, hzW⟩
  obtain ⟨h4, h5⟩ := h3 e e' s' z' (fun h => hz (congrArg Subtype.val h))
    (OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc (y e) z' hze) (OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc (y e') (s' * z' * s'⁻¹) hsz)
  exact ⟨h4, coe_mem_cyc_of_mem_cyc (y e) s' h5⟩
end

theorem uniformWeightsCappedGroups_of_openSubgroupType (hSch : OpenSubgroupTypeWithCusps p) : UniformWeightsCappedGroups p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ V N hVo hNo hNV hcusp ThV ThN hThV hThN k
  have hp : p ≠ 2 := hyp.1.1
  have hP : ProP p F := hyp.1.2.2.1
  have hMS := hyp.2.1
  have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hVo
  have hNc : IsClosed (N : Set F) := N.isClosed_of_isOpen hNo
  obtain ⟨gV, mV, αV, βV, yV, hMV, hCV, -⟩ := hSch F g n α β x hP hMS V hVo ⟨0, hMS.1⟩
  obtain ⟨gN, mN, αN, βN, yN, hMN, hCN, -⟩ := hSch F g n α β x hP hMS N hNo ⟨0, hMS.1⟩
  have hU := RankFormulas.uniformWeightsOpenGroups_of_riemannHurwitzFree p (riemannHurwitzFree_holds p) hyp.1 x hZ V N hVo hNo hNV hcusp ThV ThN hThV hThN k
  have hfV : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 V hVo
  have hfN : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 N hNo
  have dV := finrank_homs_eq_finrank_cappedHoms_add p V hVc αV βV yV hMV hCV
  have dN := finrank_homs_eq_finrank_cappedHoms_add p N hNc αN βN yN hMN hCN
  obtain ⟨aV, bV⟩ := cappedWeightMultiplicity_eq_mult p hyp V hVo ThV hThV
  obtain ⟨aN, bN⟩ := cappedWeightMultiplicity_eq_mult p hyp N hNo ThN hThN
  obtain ⟨oV, malV⟩ := cusps_malnormal_openSubgroup p hp hP V hVo αV βV yV hMV
  obtain ⟨oN, malN⟩ := cusps_malnormal_openSubgroup p hp hP N hNo αN βN yN hMN
  have hinf : ∀ c t, Cyc (t * x c * t⁻¹) ⊓ N = Cyc (t * x c * t⁻¹) ⊓ V := fun c t =>
    le_antisymm (inf_le_inf_left _ hNV) (fun d hd => ⟨hd.1, hcusp d ⟨c, t, hd.1⟩ hd.2⟩)
  have hcnt : mN + 1 = N.relIndex V * (mV + 1) := by
    refine card_cusp_classes_eq_relIndex_mul (fun e => (yV e : F)) (fun e => (yN e : F)) ?_ ?_ oN oV ?_ hNV malV
      (fun e e' s z hs hz h1 h2 => (malN e e' s z hs hz h1 h2).1)
    · intro e
      obtain ⟨c, t, ht⟩ := hCN.1 e
      obtain ⟨e', v, hv, he⟩ := hCV.2 c t
      exact ⟨e', v, hv, by rw [ht, ← he, hinf c t]⟩
    · intro e' v hv
      obtain ⟨c, t, ht⟩ := hCV.1 e'
      obtain ⟨e, u, hu, he⟩ := hCN.2 c (v * t)
      refine ⟨e, u, hu, ?_⟩
      rw [← he, hinf]
      ext d
      rw [mem_cyc_conj_iff_conj_mem, ht, Subgroup.mem_inf, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem, mem_cyc_conj_iff_conj_mem]
      have e1 : (v * t)⁻¹ * d * (v * t) = t⁻¹ * (v⁻¹ * d * v) * t := by group
      rw [e1]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => V.mul_mem (V.mul_mem (V.inv_mem hv) h) hv⟩
      have := V.mul_mem (V.mul_mem hv h) (V.inv_mem hv)
      convert this using 1
      group
    · intro e
      exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (yN e).2) hNc
  by_cases hk1 : k = 1
  · subst hk1
    simp only [one_ne_zero, if_false, if_true, add_zero, zero_add, mul_one] at hU ⊢
    have e1 : mult p V ThV 1 = cappedWeightMultiplicity p x V ThV 1 + mV := by omega
    have e2 : mult p N ThN 1 = cappedWeightMultiplicity p x N ThN 1 + mN := by omega
    rw [e1, e2, mul_add] at hU
    rw [mul_add, mul_one] at hcnt
    omega
  · rw [aV k hk1, aN k hk1]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [if_true, zero_ne_one, if_false, add_zero, mul_one] at hU ⊢
      exact hU
    · simp only [hk0, hk1, if_false, add_zero, mul_zero] at hU ⊢
      exact hU

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
