import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.FixedLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.StabilizerActsTrivially
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.StabilizerSubgroupNormal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.GaloisCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.FiniteGaloisSubextension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem tower_restriction_kernel_of_unramified (hU : TowerUnramifiedOutside) : TowerRestrictionKernel₂ := by
  intro k L A _ _ _ _ _ l S S' hB hSS g
  have hle := proLTower_mono_places k L A l S S' hSS
  have : IsGalois L (twT k L A l S) := tower_isGalois k L A l S
  have : IsGalois L (twT k L A l S') := tower_isGalois k L A l S'
  change (_ ↔ g ∈ (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S))).topologicalClosure)
  have hHc : IsClosed ((Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S))).topologicalClosure :
      Set (towerGaloisGroup₂ k L A l S')) := Subgroup.isClosed_topologicalClosure _
  have hHn : (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S))).topologicalClosure.Normal := by
    have := closure_stabilizerUnionOver_normal (A := A) (l := l) S' (S' \ S)
    exact Subgroup.is_normal_topologicalClosure _
  constructor
  · intro hg
    have h1 : restrictNormalOfLE hle g = 1 := (restrictNormalOfLE_ker hle g).2 hg
    refine mem_closedSubgroup_of_restrict_eq_one hle _ hHc ?_ g h1
    intro x hx
    have : IsGalois L (IntermediateField.fixedField
        (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S))).topologicalClosure) :=
      isGalois_fixedField_of_isClosed_normal _ hHc hHn
    obtain ⟨N, hNf, hNg, hxN, hNM⟩ := exists_finite_galois_subextension_mem _ x hx
    refine galois_layer_le_tower_of_fixed_by_stabilizers hU hB hSS N ?_ ⟨x, hxN, rfl⟩
    intro W hW u hu y hy
    have huH : u ∈ (Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S))).topologicalClosure :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        (Set.mem_iUnion.2 ⟨W, Set.mem_iUnion.2 ⟨hW, hu⟩⟩))
    have := (IntermediateField.mem_fixedField_iff _ _).1 (hNM hy) u huH
    exact this
  · intro hg
    have : T2Space (towerGaloisGroup₂ k L A l S) := krullTopology_t2
    have hKc : IsClosed ((restrictNormalOfLE hle).ker : Set (towerGaloisGroup₂ k L A l S')) :=
      isClosed_eq (restrictNormalOfLE_cont hle) continuous_const
    have hXK : Subgroup.closure (stabilizerUnionOver (A := A) (l := l) S' (S' \ S)) ≤ (restrictNormalOfLE hle).ker := by
      refine (Subgroup.closure_le _).2 ?_
      intro u hu
      simp only [stabilizerUnionOver, Set.mem_iUnion] at hu
      obtain ⟨W, hW, hu⟩ := hu
      exact (restrictNormalOfLE_ker hle u).2 (stabilizer_fixes_smaller_tower hU hB hSS W hW u hu)
    have hle2 := Subgroup.topologicalClosure_minimal _ hXK hKc
    exact (restrictNormalOfLE_ker hle g).1 (hle2 hg)

end G
end PadicSections

end
