import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem eigen_hom_kills_cusp_of_weight_ne_one (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0) (k : ℤ)
    (hk : k ≠ 1) (φ : N → ℂ_[p]) (hφ : isCyclotomicEigenHom p ρ N H k φ) (d : N) (hd : (d : F) ∈ Cusp x) :
    φ d = 0 := by
  have hNc : IsClosed (N : Set F) := N.isClosed_of_isOpen hN
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hMo : IsOpen (N.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed hNc)
  have hMn : N.normalCore.Normal := Subgroup.normalCore_normal N
  have hMN : N.normalCore ≤ N := N.normalCore_le
  set M := N.normalCore with hM
  let φ' : M → ℂ_[p] := fun m => φ ⟨m, hMN m.2⟩
  have hφ' : isCyclotomicEigenHom p ρ M H k φ' := by
    refine ⟨⟨hφ.1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hφ.1.2 ⟨u, hMN u.2⟩ ⟨v, hMN v.2⟩⟩, ?_⟩
    intro σ hσ u h
    exact hφ.2 σ hσ ⟨u, hMN u.2⟩ (hMN h)
  have hkill := CuspWeights.eigenhomKillsCusps_holds p (vanishingOfLocalVanishing_holds₂ p) H0 F ρ g n α β x hyp M H k φ' hMn hMo hH hHH0 hφ' hk
  have hj : M.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hdM : (d : F) ^ M.index ∈ M := Subgroup.pow_index_mem M _
  have hdC : (d : F) ^ M.index ∈ Cusp x := by
    obtain ⟨c, t, h⟩ := hd
    exact ⟨c, t, Subgroup.pow_mem _ h _⟩
  have h0 := hkill ⟨_, hdM⟩ hdC
  have h1 : φ (d ^ M.index) = 0 := by
    rw [← h0]
    rfl
  rw [CuspWeights.cpHom_map_pow p hφ.1] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (by exact_mod_cast h) hj
  · exact h

theorem eigenspace_le_cappedHom_and_sup_eq_top (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) :
    (∀ k : ℤ, k ≠ 1 → Module.End.eigenspace Th (k : ℂ_[p]) ≤ HCb p x N) ∧
      Module.End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊔ HCb p x N = ⊤ := by
  classical
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 N hN
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hyp.1.2.2.2.2.2 N hN
  have hT : ∀ i, Th (bs i) = (w i : ℂ_[p]) • bs i := fun i => hTh H (w i) (bs i) hH hHH0 hK (hw i)
  have hb : ∀ i, w i ≠ 1 → bs i ∈ HCb p x N := fun i hi d hd =>
    eigen_hom_kills_cusp_of_weight_ne_one p hyp N hN H hH hHH0 (w i) hi _ (hw i) d hd
  refine ⟨fun k hk φ hφ => ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff] at hφ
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
    rw [← bs.sum_repr φ]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : w i = k
    · exact Submodule.smul_mem _ _ (hb i (hi ▸ hk))
    · rw [hc i hi, zero_smul]; exact Submodule.zero_mem _
  · rw [eq_top_iff, ← bs.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : w i = 1
    · refine Submodule.mem_sup_left ?_
      rw [Module.End.mem_eigenspace_iff, hT, hi]
    · exact Submodule.mem_sup_right (hb i hi)

theorem cappedWeightMultiplicity_eq_mult (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) :
    (∀ k : ℤ, k ≠ 1 → cappedWeightMultiplicity p x N Th k = mult p N Th k) ∧
      Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) + cappedWeightMultiplicity p x N Th 1 =
        mult p N Th 1 + Module.finrank ℂ_[p] (HCb p x N) := by
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd ρ hyp.1 N hN
  obtain ⟨h1, h2⟩ := eigenspace_le_cappedHom_and_sup_eq_top p hyp N hN Th hTh
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [cappedWeightMultiplicity, mult, inf_eq_left.2 (h1 k hk)]
  · have := Submodule.finrank_sup_add_finrank_inf_eq (Module.End.eigenspace Th ((1 : ℤ) : ℂ_[p]))
      (HCb p x N)
    rw [h2, finrank_top] at this
    exact this
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
