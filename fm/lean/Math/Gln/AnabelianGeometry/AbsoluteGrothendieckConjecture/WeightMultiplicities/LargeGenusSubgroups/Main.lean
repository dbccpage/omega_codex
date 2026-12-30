import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.LargeGenusSubgroups.LargeGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.LargeGenusSubgroups.RestrictedWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hypothesesPassToLargeGenus_holds : HypothesesPassToLargeGenus p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH2 B
  obtain ⟨V, g1, a1, b1, hV, hB, hS1⟩ := exists_open_surfSys_genus_ge p g a b hS B
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨H1, hH1o, h10, hK, hom⟩ :=
    AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p H0 F ρ hG Ph g gen pr ρt e hLS V hV g1 a1 b1 hS1
  have hρ1 : ∀ (σ : H1) (v : V), ((restrictedActionHom p V ρ H1 h10 hK σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v :=
    fun _ _ => rfl
  have hST := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a1 b1 hS1
  refine ⟨V, H1, restrictedActionHom p V ρ H1 h10 hK, g1, _, _, hV, hB, ⟨hG.1, hH1o, proP_subgroup_of_isOpen p hG.2.2.1 hV,
    ⟨g1, _, _, hST⟩, isAction_restrict_subgroup p _ hρ1 hG.2.2.2.2.1, restriction_g1 p _ hρ1 hV hH1o hG.2.2.2.2.2⟩, hST, ?_,
    fun S => weights_top_of_weights_subgroup p hK _ hρ1 S⟩
  intro σ l l' hl hl'
  obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
  obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
  have h := hom ⟨σ, h10 σ.2⟩ σ.2 L L' hL hL'
  unfold om at h ⊢
  simp only [← hρ1, hLv, hLv'] at h
  exact h
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.LargeGenusSubgroups
