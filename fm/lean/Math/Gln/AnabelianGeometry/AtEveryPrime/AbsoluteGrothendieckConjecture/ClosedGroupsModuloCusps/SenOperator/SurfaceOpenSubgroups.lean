import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.ClosedSurfaceClasses.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_surface_data_range_eq_openSubgroup_atEveryPrime (B : BaseAtEveryPrime p) (V : Subgroup B.F) (hV : IsOpen (V : Set B.F)) :
    ∃ (B1 : BaseAtEveryPrime p) (j : B1.F →* B.F), Continuous j ∧ Function.Injective j ∧ j.range = V ∧ B1.H0 ≤ B.H0 ∧
      (∀ (τ1 : B1.H0) (τ : B.H0), (τ1 : padicInertiaSubgroup p) = τ → ∀ v, j (B1.ρ τ1 v) = B.ρ τ (j v)) ∧
      (HasUniformSymmetricWeightsAtEveryPrime p B → HasUniformSymmetricWeightsAtEveryPrime p B1) := by
  obtain ⟨hG, hS, hH2⟩ := B.hyp
  obtain ⟨g, a, b, hS', -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hG.2.2.1 B.α B.β hS V hV
  obtain ⟨H1, hH1, h10, hK, -⟩ := hG.2.2.2.2.2 V hV
  let ρ1 := restrictedActionHom p V B.ρ H1 h10 hK
  have hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : B.F) = B.ρ ⟨σ, h10 σ.2⟩ v := fun _ _ => rfl
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hV).isCompact
  have hST := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hS'
  refine ⟨
    { H0 := H1, F := V, ρ := ρ1, g := g, α := _, β := _
      hyp := ⟨⟨hG.1, hH1, proP_subgroup_of_isOpen p hG.2.2.1 hV, ⟨g, _, _, hST⟩, isAction_restrict_subgroup p ρ1 hρ1 hG.2.2.2.2.1,
        restriction_g1 p ρ1 hρ1 hV hH1 hG.2.2.2.2.2⟩, hST, ?_⟩
      w01 := weightsZeroOne_restrict_open p ρ1 hρ1 hV B.w01 }, V.subtype, continuous_subtype_val, V.subtype_injective,
    V.range_subtype, h10, fun τ1 τ hτ v => ?_,
    fun ⟨s, hU, hs⟩ => ⟨_, AbsoluteGrothendieck.WeightTowerSplitting.Sub.uniform_weights_restrict_index_mul_atEveryPrime p hρ1 hG hU hV hH1, fun k => by rw [hs k]⟩⟩
  · intro σ l l' hl hl'
    obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
    obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
    have h := AbsoluteGrothendieck.WeightTowerSplitting.Sub.cupForm_action_eq_cyclotomicChar_mul p hG.2.2.1 hG.2.2.2.2.1 hS hH2 hV hS' ⟨σ, h10 σ.2⟩ (hK _ σ.2) L L' hL hL'
    unfold om at h ⊢
    simp only [← hρ1, hLv, hLv'] at h
    exact h
  · have : τ = ⟨τ1, h10 τ1.2⟩ := Subtype.ext hτ.symm
    rw [this]
    exact hρ1 τ1 v

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
