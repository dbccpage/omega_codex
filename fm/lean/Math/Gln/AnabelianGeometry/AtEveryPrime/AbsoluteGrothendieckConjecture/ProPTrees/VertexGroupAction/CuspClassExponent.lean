import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.CuspClassExponent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexCuspsPreserved_holds_atEveryPrime : OpenKeepsVertexCuspClassesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM k z D g' n' α' β' y hD hM' hz hy hPer H1 h f ρ1 hH1 hTw hA e
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨hmax, -, hmal⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hM.1.1 D g' n' α' β' y (proP_subgroup_of_proP p hM.1.2.2.1 D) hM'
  obtain ⟨s, u, hsu⟩ := hy e
  obtain ⟨Hs, hHo, -, hk⟩ := (hz s).2
  have hc : Continuous fun σ : H1 => ρ1 σ (y e) := hA.comp (continuous_id.prodMk continuous_const)
  obtain ⟨H, h1, h2, h3⟩ := exists_openSubgroup_inertia_subset p hH1
    (⋂ e' : {e' // e' ≠ e}, (fun σ : H1 => ρ1 σ (y e)) ⁻¹' (Cusp fun _ : Fin 1 => y e')ᶜ)
    (isOpen_iInter_of_finite fun e' => (GenusZeroAndOpenSubgroups.CuspidalElements.cusp_closed _).isOpen_compl.preimage hc)
    (Set.mem_iInter.2 fun e' => by
      rintro ⟨_, t, ht⟩
      simp only [map_one, MulAut.one_apply] at ht
      refine e'.2 (hmal e e' t⁻¹ (y e) (hmax e).1 (grp_self _) ?_).1.symm
      have := conj_mem_cyc_conj_of_mem₂ t⁻¹ ht
      rwa [show t⁻¹ * (t * y e' * t⁻¹) * t⁻¹⁻¹ = y e' by group] at this)
  refine ⟨H ⊓ Hs, by rw [Subgroup.coe_inf]; exact h1.inter hHo, inf_le_left.trans h2, fun σ hσ => ?_⟩
  have hρc : Continuous (ρ ⟨σ, h σ.2⟩) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have h4 : ((ρ1 σ (y e) : D) : F) ∈ Cusp z := by
    rw [hTw.2.2]
    refine conj_mem_cusp₂ (Top.mem_cusp_of_conjCyc (s := ρ ⟨σ, h σ.2⟩ u) s (hk ⟨σ, h σ.2⟩ hσ.2) ?_) _
    have := map_mem_cyc_map ((ρ ⟨σ, h σ.2⟩ : MulAut F) : F →* F) hρc (hsu ▸ grp_self (y e : F))
    simpa using this
  obtain ⟨e', t, ht⟩ := hPer _ h4
  have he : e' = e := by
    by_contra hne
    exact Set.mem_iInter.1 (h3 σ hσ.1) ⟨e', hne⟩ ⟨0, t, ht⟩
  subst he
  have hm : MaxCyc (ρ1 σ (y e')) := maxCyc_map_of_continuous_inverse ((ρ1 σ : MulAut D) : D →* D) ((ρ1 σ⁻¹ : MulAut D) : D →* D)
    (hA.comp (continuous_const.prodMk continuous_id)) (hA.comp (continuous_const.prodMk continuous_id))
    (fun w => by simp) (fun w => by simp) (hmax e')
  exact ⟨t, le_antisymm (grp_le_of_mem ht) (hm.2 _ (grp_le_of_mem ht))⟩

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
