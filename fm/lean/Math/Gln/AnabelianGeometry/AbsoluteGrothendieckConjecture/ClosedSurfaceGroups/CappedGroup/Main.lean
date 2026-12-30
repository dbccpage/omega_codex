import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.WeightsZeroOne

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem one_le_cappedWeightMultiplicity (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hg : 1 ≤ g)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))) (hTh : ThSpec p ρ ⊤ Th) (k : ℤ)
    (hk : k = 0 ∨ k = 1) : 1 ≤ cappedWeightMultiplicity p x ⊤ Th k := by
  obtain ⟨N, hN, hi, hc⟩ := exists_proper_open_subgroup_containing_cusps p hyp.2.1 hg
  obtain ⟨ThN, hThN⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hyp.1 N hN
  have h := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.uniform_weights_capped_groups p H0 F ρ g n α β x hyp hZ ⊤ N isOpen_univ hN le_top
    (fun d hd _ => hc d hd) Th ThN hTh hThN k
  rw [Subgroup.relIndex_top_right] at h
  have h1 : ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) : ℕ) = 1 := by
    rcases hk with rfl | rfl <;> simp
  rw [h1, mul_one] at h
  by_contra hlt
  have h0 : cappedWeightMultiplicity p x ⊤ Th k = 0 := by omega
  rw [h0, mul_zero] at h
  omega

theorem weight_multiplicity_eq_zero_of_genus_one (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hg : g = 1)
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))) (hTh : ThSpec p ρ ⊤ Th) (k : ℤ)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) : mult p (⊤ : Subgroup F) Th k = 0 := by
  by_contra hne
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 ⊤ isOpen_univ
  have key : ∀ j : ℤ, cappedWeightMultiplicity p x ⊤ Th j ≠ 0 → ∃ v : ContinuousPadicComplexHoms p (⊤ : Subgroup F),
      Th.HasEigenvector (j : ℂ_[p]) v ∧ v ∈ HCb p x (⊤ : Subgroup F) := by
    intro j hj
    have hb : (Module.End.eigenspace Th (j : ℂ_[p]) ⊓ HCb p x ⊤ :
        Submodule ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F))) ≠ ⊥ := by
      intro h
      rw [cappedWeightMultiplicity, h, finrank_bot] at hj
      exact hj rfl
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨v, ⟨hv.1, hv0⟩, hv.2⟩
  have hm := (CappedGroupWeights.cappedWeightMultiplicity_eq_mult p hyp ⊤ isOpen_univ Th hTh).1 k hk1
  obtain ⟨v0, he0, hv0⟩ := key 0 (by have := one_le_cappedWeightMultiplicity p hyp hZ hg.ge Th hTh 0 (Or.inl rfl); omega)
  obtain ⟨v1, he1, hv1⟩ := key 1 (by have := one_le_cappedWeightMultiplicity p hyp hZ hg.ge Th hTh 1 (Or.inr rfl); omega)
  obtain ⟨v2, he2, hv2⟩ := key k (by rw [hm]; exact hne)
  let μ : Fin 3 → ℤ := ![0, 1, k]
  let v : Fin 3 → ContinuousPadicComplexHoms p (⊤ : Subgroup F) := ![v0, v1, v2]
  have hμ : Function.Injective fun i => ((μ i : ℤ) : ℂ_[p]) := by
    have hμ' : Function.Injective μ := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [μ] at hab ⊢ <;> omega
    exact Int.cast_injective.comp hμ'
  have hev : ∀ i, Th.HasEigenvector ((μ i : ℤ) : ℂ_[p]) (v i) := by
    intro i
    fin_cases i
    · exact he0
    · exact he1
    · exact he2
  have hvb : ∀ i, v i ∈ HCb p x (⊤ : Subgroup F) := by
    intro i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hli := Module.End.eigenvectors_linearIndependent' Th _ hμ v hev
  have hli' : LinearIndependent ℂ_[p] (fun i => (⟨v i, hvb i⟩ : HCb p x (⊤ : Subgroup F))) :=
    LinearIndependent.of_comp (HCb p x (⊤ : Subgroup F)).subtype hli
  have h3 := hli'.fintype_card_le_finrank
  have h2 := finrank_capped_homs_le_two_mul_genus p hyp.1.2.2.1 hyp.2.1
  rw [Fintype.card_fin] at h3
  omega
end

theorem capped_group_weights : CappedGroupWeightsZeroOne p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ hg Th hTh
  refine ⟨one_le_cappedWeightMultiplicity p hyp hZ hg Th hTh 0 (Or.inl rfl), one_le_cappedWeightMultiplicity p hyp hZ hg Th hTh 1 (Or.inr rfl),
    fun k hk0 hk1 => ⟨fun h1 => weight_multiplicity_eq_zero_of_genus_one p hyp hZ h1 Th hTh k hk0 hk1,
      fun hk V hV ThV hThV => weight_multiplicity_ne_zero_of_isOpen p hyp.1 Th hTh k hk V hV ThV hThV⟩⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
