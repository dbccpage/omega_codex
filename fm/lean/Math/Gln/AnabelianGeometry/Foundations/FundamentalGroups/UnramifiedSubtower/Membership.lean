import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSubtower.InertiaFixed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.LayerInertia

noncomputable section

namespace PadicSections
namespace G

open B

section UnramifiedTowerMembership

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem mem_unramifiedTower_iff_inertia_fixes (hRes : RestrictionToUnramifiedTower) (hb : twBase k L A l)
    [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) :
    letI := layerConstantAlgebra H
    letI := layerAmbientAlgebra H
    ((y : A) ∈ twT k (towerLayerField H) A l ∅ ↔ ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ g ∈ I ⊓ H, g y = y) := by
  let _ := layerConstantAlgebra H
  let _ := layerAmbientAlgebra H
  obtain ⟨-, -, hinc, r, -, -, hr, hker⟩ := hRes k L A l S hb H hH
  constructor
  · intro hy I hI g hg
    have hgN : g ∈ inertiaClosureSubgroup H :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_biUnion hI hg))
    have hgH : g ∈ H := (Subgroup.mem_inf.mp hg).2
    have h1 := (hker ⟨g, hgH⟩).mpr hgN
    have h2 := hr ⟨g, hgH⟩ y hy y.2
    rw [h1] at h2
    exact Subtype.ext h2.symm
  · intro hy
    have hN := inertiaClosureSubgroup_fixes_of_inertia_fixes H y hy
    let TL : IntermediateField L (twT k L A l S) :=
      ((twT k (towerLayerField H) A l ∅).toSubfield.comap (twT k L A l S).val.toRingHom).toIntermediateField
        (fun x => (twT k (towerLayerField H) A l ∅).algebraMap_mem
          (⟨algebraMap L (twT k L A l S) x, (IntermediateField.fixedField H).algebraMap_mem x⟩ :
            towerLayerField H))
    have hTL : ∀ z : twT k L A l S, z ∈ TL ↔ (z : A) ∈ twT k (towerLayerField H) A l ∅ := fun z => Iff.rfl
    have hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
    have eH := InfiniteGalois.fixingSubgroup_fixedField
      (⟨H, hc⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S))
    have hsub : ∀ g ∈ TL.fixingSubgroup, g ∈ inertiaClosureSubgroup H := by
      intro g hg
      rw [IntermediateField.mem_fixingSubgroup_iff] at hg
      have hgH : g ∈ H := by
        change g ∈ (⟨H, hc⟩ : ClosedSubgroup (towerGaloisGroup₂ k L A l S)).1
        rw [← eH, IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        apply hg x
        rw [hTL]
        exact (twT k (towerLayerField H) A l ∅).algebraMap_mem (⟨x, hx⟩ : towerLayerField H)
      refine (hker ⟨g, hgH⟩).mp ?_
      refine towerGaloisGroup_ext _ _ fun z hz => ?_
      rw [hr ⟨g, hgH⟩ z hz (hinc z hz)]
      have := hg ⟨z, hinc z hz⟩ ((hTL _).mpr hz)
      exact congrArg Subtype.val this
    have hyF : y ∈ IntermediateField.fixedField TL.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      exact hN g (hsub g hg)
    rw [InfiniteGalois.fixedField_fixingSubgroup TL] at hyF
    exact hyF

end UnramifiedTowerMembership

end G
end PadicSections

end
