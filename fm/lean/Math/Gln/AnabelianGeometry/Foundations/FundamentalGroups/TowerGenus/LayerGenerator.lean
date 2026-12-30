import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.SimpleLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.LayerExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem self_mem_fixedField_simpleLayer_group {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S) :
    y ∈ IntermediateField.fixedField (ptTwBigB_H R y) := by
  rw [ptTwBigB_fix]; exact self_mem_simpleLayer R y

def ptTwBigC_y {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S) :
    layerField (ptTwBigB_H R y) :=
  show towerLayerField (ptTwBigB_H R y) from ⟨y, self_mem_fixedField_simpleLayer_group R y⟩

def ptTwBigC_val {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    layerField H →+* twT k L A l S :=
  (IntermediateField.val (IntermediateField.fixedField H)).toRingHom

theorem ptTwBigC_val_inj {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    Function.Injective (ptTwBigC_val H) :=
  fun _ _ e => Subtype.ext e

theorem ptTwBigC_adj {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) :
    letI := layerFieldInclusionAlgebra (ptTwBigB_le R hR y)
    IntermediateField.adjoin (towerLayerField R) {ptTwBigC_y R y} = ⊤ := by
  letI := layerFieldInclusionAlgebra (ptTwBigB_le R hR y)
  have hM : (ptTwBigB_M R y).toSubfield ≤
      (IntermediateField.adjoin (towerLayerField R) {ptTwBigC_y R y}).toSubfield.map
        (ptTwBigC_val (ptTwBigB_H R y)) := by
    unfold ptTwBigB_M
    rw [IntermediateField.sup_toSubfield]
    refine sup_le ?_ ?_
    · intro a ha
      exact ⟨algebraMap (towerLayerField R) (layerField (ptTwBigB_H R y)) ⟨a, ha⟩,
        IntermediateField.algebraMap_mem _ _, rfl⟩
    · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro b (⟨c, rfl⟩ | hb)
      · exact ⟨algebraMap (towerLayerField R) (layerField (ptTwBigB_H R y)) (algebraMap L (towerLayerField R) c),
          IntermediateField.algebraMap_mem _ _, rfl⟩
      · rw [Set.mem_singleton_iff] at hb
        subst hb
        exact ⟨ptTwBigC_y R b, IntermediateField.subset_adjoin _ _ rfl, rfl⟩
  rw [eq_top_iff]
  intro x _
  have hx : ptTwBigC_val (ptTwBigB_H R y) x ∈ ptTwBigB_M R y := by
    rw [← ptTwBigB_fix]; exact x.2
  obtain ⟨x', hx', e⟩ := hM hx
  rw [← ptTwBigC_val_inj _ e]
  exact hx'

end G
end PadicSections

end
