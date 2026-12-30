import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.WeightSymmetry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.CharacterOnH2
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.SenWeightsSurfaceGroups AbsoluteGrothendieck.UniformWeightSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightSetSymmetric_holds : SymAuxiliaryStatement p := weightSetSymmetric_of_uniform_weights p

theorem openSubgroupInheritsHypotheses_holds₂ : SubAuxiliaryStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH V hV
  obtain ⟨hG, hS, hH2, hU⟩ := hH
  obtain ⟨h, a1, b1, hS1, he⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hG.2.2.1 a b hS V hV
  refine ⟨⟨h, a1, b1, hS1⟩, ?_, ?_⟩
  · obtain ⟨H, hHo, hH0, hK, -⟩ := hG.2.2.2.2.2 V hV
    exact ⟨H, restrictedActionHom p V ρ H hH0 hK, hHo, hH0, fun σ v => rfl⟩
  intro H1 ρ1 hH1 hR
  obtain ⟨h10, hρ1⟩ := hR
  refine ⟨fun g' a' b' hS' => ⟨?_, ?_⟩, fun hN => no_negative_weights_restrict_open p (h10 := h10) hρ1 hH1 hV hN,
    fun U k φ _ => mem_Hw_iff_mem_Hw_map_subtype p (h10 := h10) hρ1 hH1 U k φ,
    fun U _ => ⟨fun i => tower_restrict_map_subtype p (h10 := h10) hρ1 hH1 U i, NV_map_subtype p (h10 := h10) hρ1 hH1 U⟩⟩
  · have h1 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p V hV a' b' hS'
    have h2 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p V hV a1 b1 hS1
    have hg : 2 ≤ g := hS.1
    have e : V.index * (g - 1) = V.index * g - V.index := Nat.mul_sub_one _ _
    have h3 : V.index ≤ V.index * g := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hST := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a' b' hS'
    refine ⟨⟨hG.1, hH1, proP_subgroup_of_isOpen p hG.2.2.1 hV, ⟨g', _, _, hST⟩,
      isAction_restrict_subgroup p (h10 := h10) ρ1 hρ1 hG.2.2.2.2.1,
      restriction_g1 p (h10 := h10) ρ1 hρ1 hV hH1 hG.2.2.2.2.2⟩, hST, ?_, uniform_weights_restrict_index_mul p (h10 := h10) hρ1 hG hU hV hH1⟩
    intro σ l l' hl hl'
    obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
    obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
    have hKV : ∀ u, ρ ⟨σ, h10 σ.2⟩ u ∈ V ↔ u ∈ V := by
      intro u
      constructor
      · intro hu
        have e := hρ1 σ ((ρ1 σ).symm ⟨_, hu⟩)
        rw [MulEquiv.apply_symm_apply] at e
        have e' : u = (((ρ1 σ).symm ⟨_, hu⟩ : V) : F) := (ρ ⟨σ, h10 σ.2⟩).injective e
        have hm := ((ρ1 σ).symm ⟨_, hu⟩).2
        rwa [← e'] at hm
      · intro hu
        have e : ((ρ1 σ ⟨u, hu⟩ : V) : F) = ρ ⟨σ, h10 σ.2⟩ u := hρ1 σ ⟨u, hu⟩
        rw [← e]
        exact (ρ1 σ ⟨u, hu⟩).2
    have h := cupForm_action_eq_cyclotomicChar_mul p hG.2.2.1 hG.2.2.2.2.1 hS hH2 hV hS' ⟨σ, h10 σ.2⟩ hKV L L' hL hL'
    unfold om at h ⊢
    simp only [← hρ1, hLv, hLv'] at h
    exact h
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
