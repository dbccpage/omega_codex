import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroLemmas.CyclicSubgroup

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem genusZero_three_holds : AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant.OpenSubgroupHasThreeCusps p := by
  classical
  intro F _ _ _ _ _ _ n α β x hM hn V g' n' α' β' y hVo hM' hC
  have hfin : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hf : ∀ c, ∃ e, ∃ v ∈ V, Cyc (x c) ⊓ V = Cyc (v * (y e : F) * v⁻¹) := by
    intro c
    obtain ⟨e, v, hv, h⟩ := hC.2 c 1
    exact ⟨e, v, hv, by simpa using h⟩
  choose f w hw hfw using hf
  have hinj : Function.Injective f := by
    intro c c' hcc
    by_contra hne
    obtain ⟨j, k, hj, hk, hjk⟩ := AbsoluteGrothendieck.PointsSpecialisationsForms.Hv.exists_two_other_indices_of_three_le hn c
    obtain ⟨d, hdc, hdc'⟩ : ∃ d, d ≠ c ∧ d ≠ c' := by
      by_cases hj' : j = c'
      · exact ⟨k, Ne.symm hk, fun h => hjk (hj'.trans h.symm)⟩
      · exact ⟨j, Ne.symm hj, hj'⟩
    obtain ⟨l, hl, hlx⟩ := AbsoluteGrothendieck.DeterminantFactorization.De.exists_isHom_cusp_values_of_sum_eq_zero hM (Pi.single c 1 - Pi.single d 1)
      (by simp [Finset.sum_sub_distrib])
    have hc' : l (x c') = 0 := by
      rw [hlx]; simp [Pi.single_apply, hne, Ne.symm hne, hdc', Ne.symm hdc']
    have hc1 : l (x c) = 1 := by
      rw [hlx]; simp [Pi.single_apply, hdc, Ne.symm hdc]
    have hyz : l (w c' * (y (f c') : F) * (w c')⁻¹) = 0 := by
      have hm : w c' * (y (f c') : F) * (w c')⁻¹ ∈ Cyc (x c') ⊓ V := by
        rw [hfw c']; exact self_mem_cyc₂ _
      exact isHom_eq_zero_on_cyc hl hc' _ (Subgroup.mem_inf.1 hm).1
    have hy0 : l (w c * (y (f c) : F) * (w c)⁻¹) = 0 := by
      rw [hcc]
      have e : w c * (y (f c') : F) * (w c)⁻¹ =
          (w c * (w c')⁻¹) * (w c' * (y (f c') : F) * (w c')⁻¹) * (w c * (w c')⁻¹)⁻¹ := by group
      rw [e, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_conj p hl, hyz]
    obtain ⟨N, hN0, -, hNV⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := V)) (x c)
    have hmem : x c ^ N ∈ Cyc (x c) ⊓ V :=
      Subgroup.mem_inf.2 ⟨(Subgroup.le_topologicalClosure _) ((Subgroup.zpowers (x c)).pow_mem
        (Subgroup.mem_zpowers _) N), hNV⟩
    rw [hfw c] at hmem
    have h0 := isHom_eq_zero_on_cyc hl hy0 _ hmem
    rw [isHom_map_pow hl, hc1, mul_one] at h0
    exact hN0.ne' (by exact_mod_cast h0)
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at this
  omega

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
