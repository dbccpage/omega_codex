import Mathlib.CategoryTheory.Subobject.Types
open CategoryTheory
noncomputable def topos_subobject_classifier_type : (Ω : Type u) × (∀ X : Type u, Nonempty ((X ⟶ Ω) ≃ Subobject X)) := ⟨Prop, fun X => ⟨Equiv.trans (Equiv.refl _) (Types.subobjectEquivSet X).toEquiv.symm⟩⟩
