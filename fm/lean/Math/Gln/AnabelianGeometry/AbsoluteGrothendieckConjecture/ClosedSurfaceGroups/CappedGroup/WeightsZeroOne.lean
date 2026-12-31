import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.Generators

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem exists_eigenHom_ne_zero_of_weight (hyp : GalHyp p H0 F ρ) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) (k : ℤ) (hk : mult p N Th k ≠ 0) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (ψ : ContinuousPadicComplexHoms p N), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ψ ≠ 0 ∧
      isCyclotomicEigenHom p ρ N H k (ψ : N → ℂ_[p]) := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp N hN
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.2.2.2.2.2 N hN
  have hT : ∀ i, Th (bs i) = (w i : ℂ_[p]) • bs i := fun i => hTh H (w i) (bs i) hH hHH0 hK (hw i)
  have hne : Module.End.eigenspace Th (k : ℂ_[p]) ≠ ⊥ := by
    intro h
    rw [mult, h, finrank_bot] at hk
    exact hk rfl
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Module.End.mem_eigenspace_iff] at hφ
  have hc : ∀ i, w i ≠ k → bs.repr φ i = 0 := by
    intro i hi
    have e1 : Th φ = ∑ j, (bs.repr φ j * (w j : ℂ_[p])) • bs j := by
      conv_lhs => rw [← bs.sum_repr φ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, smul_smul]
    have e2 := congrArg (fun ψ => bs.repr ψ i) (e1.symm.trans hφ)
    simp only [bs.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at e2
    have e3 : bs.repr φ i * ((w i : ℂ_[p]) - (k : ℂ_[p])) = 0 := by rw [mul_sub, e2]; ring
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hi
  have hex : ∃ i, w i = k := by
    by_contra hno
    push Not at hno
    apply hφ0
    rw [← bs.sum_repr φ]
    exact Finset.sum_eq_zero fun i _ => by rw [hc i (hno i), zero_smul]
  obtain ⟨i, hi⟩ := hex
  exact ⟨H, bs i, hH, hHH0, bs.ne_zero i, hi ▸ hw i⟩

theorem weight_multiplicity_ne_zero_of_isOpen (hyp : GalHyp p H0 F ρ) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)))
    (hTh : ThSpec p ρ ⊤ Th) (k : ℤ) (hk : mult p (⊤ : Subgroup F) Th k ≠ 0) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (ThV : Module.End ℂ_[p] (ContinuousPadicComplexHoms p V)) (hThV : ThSpec p ρ V ThV) :
    mult p V ThV k ≠ 0 := by
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp V hV
  obtain ⟨H, ψ, hH, hHH0, hψ0, hψ⟩ := exists_eigenHom_ne_zero_of_weight p hyp ⊤ isOpen_univ Th hTh k hk
  obtain ⟨H', hH', hH'0, hK, -⟩ := hyp.2.2.2.2.2 V hV
  let ψ' : V → ℂ_[p] := fun v => (ψ : (⊤ : Subgroup F) → ℂ_[p]) ⟨v, trivial⟩
  have hhom : isContinuousHomToCp p V ψ' :=
    ⟨hψ.1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hψ.1.2 ⟨u, trivial⟩ ⟨v, trivial⟩⟩
  have hE : isCyclotomicEigenHom p ρ V (H ⊓ H') k ψ' :=
    ⟨hhom, fun σ hσ u h => hψ.2 σ hσ.1 ⟨u, trivial⟩ trivial⟩
  have hK' : actionPreservesSubgroup p ρ (H ⊓ H') V := fun σ hσ u => hK σ hσ.2 u
  have hT := hThV (H ⊓ H') k ⟨ψ', hhom⟩ (hH.inter hH') (inf_le_left.trans hHH0) hK' hE
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hne : (⟨ψ', hhom⟩ : ContinuousPadicComplexHoms p V) ≠ 0 := by
    intro h0
    apply hψ0
    apply Subtype.ext
    funext z
    obtain ⟨m, hm, -, hz⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V)) (z : F)
    have h1 : ψ' ⟨(z : F) ^ m, hz⟩ = 0 := congrFun (congrArg Subtype.val h0) _
    have h2 : (ψ : (⊤ : Subgroup F) → ℂ_[p]) (z ^ m) = 0 := h1
    rw [CuspWeights.cpHom_map_pow p hψ.1] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (by exact_mod_cast h) hm.ne'
    · exact h
  rw [mult, Ne, Submodule.finrank_eq_zero]
  intro hbot
  have hmem : (⟨ψ', hhom⟩ : ContinuousPadicComplexHoms p V) ∈ Module.End.eigenspace ThV (k : ℂ_[p]) :=
    Module.End.mem_eigenspace_iff.2 hT
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.CappedGroupWeights₂
