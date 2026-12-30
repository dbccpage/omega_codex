import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem actsOnSecondHomologyBy_restrict {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)}
    (hS : SurfSys p ⊤ g A B) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (g' : ℕ) (a b : Fin g' → (⊤ : Subgroup V)), SurfSys p ⊤ g' a b ∧
      ∀ (φ : MulAut F) (u : ℤ_[p]) (ψ : MulAut V), Continuous φ → ActsOnSecondHomologyBy p A B φ u →
        (∀ v : V, ((ψ v : V) : F) = φ v) → ActsOnSecondHomologyBy p a b ψ u := by
  obtain ⟨g1, a, b, hS1, y, hy, hom⟩ :=
    h2_good_all p AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hP hS V hV
  refine ⟨g1, _, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hS1, fun φ u ψ hc hO hψ l l' hl hl' => ?_⟩
  have hrel : (List.ofFn fun i => ψ (a i) * ψ (b i) * (ψ (a i))⁻¹ * (ψ (b i))⁻¹).prod = 1 := by
    have h0 := congrArg ψ hS1.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h0
    simpa [Function.comp_def] using h0
  obtain ⟨z, hz⟩ := surfaceForm_proportional p F V g1 g1 a b (fun i => ψ (a i)) (fun i => ψ (b i)) hS1 hrel
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p hS
  have e1 : om p a b (fun x => l0 (φ x)) (fun x => m0 (φ x)) = z * om p a b l0 m0 := by
    rw [← hz l0 m0 (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)]
    simp only [om, hψ]
  rw [hom _ _ (h2_hom_comp p hc hl0) (h2_hom_comp p hc hm0), hO l0 m0 hl0 hm0, hom l0 m0 hl0 hm0, h1] at e1
  have hz0 : z = u := by
    apply mul_left_cancel₀ hy
    linear_combination -e1
  obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
  obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
  have h := hz L L' hL hL'
  rw [hz0] at h
  unfold om at h ⊢
  simp only [hLv, hLv'] at h
  exact h

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
