import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.RootExistsKey
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.RootStabiliserKey

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem key_kerCharLayer_adjoin_root_eq_top (hl : l.Prime) (z : ℕ → k) (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (f0 : towerLayerField H)
    (hf0 : f0 ≠ 0) (ch0 : H →* Multiplicative (ZMod l)) (hrel : isKummerCharacterOf z H f0 ch0)
    (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H) (hker : H₁.subgroupOf H = ch0.ker)
    (y : twT k L A l S) (hy : y ^ l = (f0 : twT k L A l S)) :
    letI := fixedLayerInclusionAlgebra h1
    IntermediateField.adjoin (towerLayerField H)
      {(⟨y, root_mem_fixedField_of_ker z H f0 ch0 hrel H₁ h1 hker y hy⟩ : towerLayerField H₁)} = ⊤ := by
  letI := fixedLayerInclusionAlgebra h1
  have := isGalois_proLTower k L A l S
  set y' : towerLayerField H₁ := ⟨y, root_mem_fixedField_of_ker z H f0 ch0 hrel H₁ h1 hker y hy⟩ with hy'
  let Fy : IntermediateField (towerLayerField H) (twT k L A l S) := IntermediateField.adjoin (towerLayerField H) {y}
  let ι : towerLayerField H₁ →ₐ[towerLayerField H] twT k L A l S :=
    { toRingHom := (IntermediateField.val _).toRingHom, commutes' := fun _ => rfl }
  have hmap : (IntermediateField.adjoin (towerLayerField H) {y'}).map ι = Fy := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [eq_top_iff]
  intro x _
  have hxM : (x : twT k L A l S) ∈ Fy.restrictScalars L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (Fy.restrictScalars L),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    have hσF : σ ∈ (IntermediateField.fixedField H).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact hσ a (Fy.algebraMap_mem (⟨a, ha⟩ : towerLayerField H))
    have hσy : σ y = y := hσ y (IntermediateField.mem_adjoin_simple_self _ y)
    have hσ1 := mem_subgroup_of_fixes_root hl z hz H hH f0 hf0 ch0 hrel H₁ hker y hy σ hσF hσy
    exact (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ hσ1
  rw [IntermediateField.mem_restrictScalars, ← hmap] at hxM
  obtain ⟨x', hx', hxx⟩ := hxM
  have hx : x' = x := Subtype.ext hxx
  rw [← hx]
  exact hx'

end G
end PadicSections

end
