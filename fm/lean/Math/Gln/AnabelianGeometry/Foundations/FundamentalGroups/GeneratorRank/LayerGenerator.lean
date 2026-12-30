import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.LayerExtension

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def layerFieldElement {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S)
    (hyH : ∀ σ ∈ H, σ y = y) : layerField H :=
  (⟨y, (IntermediateField.mem_fixedField_iff _ _).2 hyH⟩ : towerLayerField H)

theorem layerFieldElement_val {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (y : twT k L A l S) (hyH : ∀ σ ∈ H, σ y = y) :
    (show towerLayerField H from layerFieldElement H y hyH).1 = y := rfl

theorem coe_algebraMap_layer {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R)
    (x : towerLayerField R) :
    letI := layerFieldInclusionAlgebra hle
    (show towerLayerField H from algebraMap (towerLayerField R) (layerField H) x).1 = x.1 := rfl

theorem adjoin_layer_generator {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R)
    (hRc : IsClosed (R : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) (hyH : ∀ σ ∈ H, σ y = y)
    (hsep : ∀ σ : towerGaloisGroup₂ k L A l S, σ ∈ R → σ y = y → σ ∈ H) :
    letI := layerFieldInclusionAlgebra hle
    IntermediateField.adjoin (towerLayerField R) {layerFieldElement H y hyH} = ⊤ := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldBaseAlgebra H
  haveI := isScalarTower_base_layers₂ hle
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set K := IntermediateField.adjoin (towerLayerField R) {layerFieldElement H y hyH}
  let v : layerField H →ₐ[L] twT k L A l S := (IntermediateField.fixedField H).val
  have hv : ∀ a : layerField H, v a = (show towerLayerField H from a).1 := fun a => rfl
  set M : IntermediateField L (twT k L A l S) := (K.restrictScalars L).map v
  have hfix : M.fixingSubgroup ≤ H := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    apply hsep σ
    · have hRcl : (IntermediateField.fixedField R).fixingSubgroup = R :=
        InfiniteGalois.fixingSubgroup_fixedField ⟨R, hRc⟩
      rw [← hRcl, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply hσ
      rw [IntermediateField.mem_map]
      exact ⟨algebraMap (towerLayerField R) (layerField H) ⟨x, hx⟩, K.algebraMap_mem _,
        (hv _).trans (coe_algebraMap_layer hle ⟨x, hx⟩)⟩
    · apply hσ
      rw [IntermediateField.mem_map]
      exact ⟨layerFieldElement H y hyH, (IntermediateField.mem_restrictScalars L).2
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)),
        (hv _).trans (layerFieldElement_val H y hyH)⟩
  have hM : IntermediateField.fixedField H ≤ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    exact fun σ hσ => hx σ (hfix hσ)
  rw [eq_top_iff]
  intro a _
  have ha : (show towerLayerField H from a).1 ∈ M := hM (show towerLayerField H from a).2
  rw [IntermediateField.mem_map] at ha
  obtain ⟨b, hb, hba⟩ := ha
  rw [hv] at hba
  have : b = a := (Subtype.ext hba : (show towerLayerField H from b) = (show towerLayerField H from a))
  rw [← this]
  exact hb

end G
end PadicSections

end
