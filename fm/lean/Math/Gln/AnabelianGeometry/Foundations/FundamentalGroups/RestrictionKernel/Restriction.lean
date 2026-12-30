import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

abbrev intermediateFieldInclusionAlgebra {E E' : IntermediateField L A} (h : E ≤ E') : Algebra E E' :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

theorem inclusionAlgebra_isScalarTower {E E' : IntermediateField L A} (h : E ≤ E') :
    @IsScalarTower L E E' _ (intermediateFieldInclusionAlgebra h).toSMul _ := by
  let _ := intermediateFieldInclusionAlgebra h
  exact IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext; rfl

def restrictNormalOfLE {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E] :
    (E' ≃ₐ[L] E') →* (E ≃ₐ[L] E) :=
  let _ := intermediateFieldInclusionAlgebra h
  have := inclusionAlgebra_isScalarTower h
  AlgEquiv.restrictNormalHom E

theorem restrictNormalOfLE_spec {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E]
    (g : E' ≃ₐ[L] E') (y : E) :
    ((restrictNormalOfLE h g y : E) : A) = ((g (IntermediateField.inclusion h y) : E') : A) := by
  let _ := intermediateFieldInclusionAlgebra h
  have := inclusionAlgebra_isScalarTower h
  have := AlgEquiv.restrictNormal_commutes g E y
  exact congrArg (fun z : E' => (z : A)) this

theorem restrictNormalOfLE_spec' {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E]
    (g : E' ≃ₐ[L] E') (y : E) (y' : E') (hy : (y' : A) = (y : A)) :
    ((restrictNormalOfLE h g y : E) : A) = ((g y' : E') : A) := by
  have : y' = IntermediateField.inclusion h y := Subtype.ext hy
  rw [this]; exact restrictNormalOfLE_spec h g y

theorem restrictNormalOfLE_surj {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E] [Normal L E'] :
    Function.Surjective (restrictNormalOfLE h) := by
  let _ := intermediateFieldInclusionAlgebra h
  have := inclusionAlgebra_isScalarTower h
  exact AlgEquiv.restrictNormalHom_surjective E'

theorem restrictNormalOfLE_ker {E E' : IntermediateField L A} (h : E ≤ E') [Normal L E]
    (g : E' ≃ₐ[L] E') : restrictNormalOfLE h g = 1 ↔
      ∀ (y : E) (y' : E'), (y' : A) = (y : A) → ((g y' : E') : A) = (y' : A) := by
  constructor
  · intro hg y y' hy
    rw [← restrictNormalOfLE_spec' h g y y' hy, hg, hy]; rfl
  · intro hg
    ext y
    rw [restrictNormalOfLE_spec h g y]
    exact hg y _ rfl

end G
end PadicSections

end
