import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem fixedField_le_fixedField_of_le₂ {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R) :
    IntermediateField.fixedField R ≤ IntermediateField.fixedField H := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun σ hσ => hx σ (hle hσ)

def layerField {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Type := towerLayerField H

instance layerField_field {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    Field (layerField H) := inferInstanceAs (Field (towerLayerField H))

def layerFieldBaseAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    Algebra L (layerField H) := inferInstanceAs (Algebra L (towerLayerField H))

def layerFieldConstAlgebra {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    Algebra k (layerField H) := layerConstantAlgebra H

def layerFieldInclusionAlgebra {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)} (hle : H ≤ R) :
    Algebra (towerLayerField R) (layerField H) :=
  RingHom.toAlgebra (IntermediateField.inclusion (fixedField_le_fixedField_of_le₂ hle) : towerLayerField R →+* towerLayerField H)

theorem isScalarTower_base_layers₂ {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)}
    (hle : H ≤ R) :
    letI := layerFieldInclusionAlgebra hle
    letI := layerFieldBaseAlgebra H
    IsScalarTower L (towerLayerField R) (layerField H) := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldBaseAlgebra H
  exact IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext rfl)

theorem isScalarTower_constants_layers₂ {S : Set (HPlace k L)} {R H : Subgroup (towerGaloisGroup₂ k L A l S)}
    (hle : H ≤ R) :
    letI := layerFieldInclusionAlgebra hle
    letI := layerFieldConstAlgebra H
    letI := layerConstantAlgebra R
    IsScalarTower k (towerLayerField R) (layerField H) := by
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  letI := layerConstantAlgebra R
  exact IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext rfl)

end G
end PadicSections

end
