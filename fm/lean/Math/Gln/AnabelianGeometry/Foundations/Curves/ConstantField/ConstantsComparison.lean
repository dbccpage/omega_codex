import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.ConstantFieldLevel

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def ConstantSubfieldEqConstants : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ) (c : M ka K l),
    c ∈ AkM ka K l ↔ IsConstM c

theorem isConst_constants_of_constantSubfieldEqConstants (hA : ConstantSubfieldEqConstants) {ka K : Type} [Field ka] [Finite ka] [Field K]
    [Algebra ka K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    letI := FixedFieldConstantsAlgebra H
    TIsConst H (AkM ka K l) := by
  letI := FixedFieldConstantsAlgebra H
  intro x
  rw [← hA ka K l (x : M ka K l)]
  constructor
  · rintro ⟨c, rfl⟩
    exact c.2
  · intro h
    exact ⟨⟨x, h⟩, Subtype.ext rfl⟩

theorem constant_subfield_isAlgClosed (hT : TLeaves) (hA : ConstantSubfieldEqConstants) : ConstantsAlgClosed := by
  intro ka K _ _ _ _ l _
  letI := FixedFieldConstantsAlgebra (⊤ : Subgroup (Gal ka K l))
  obtain ⟨h1, h2, h3, -⟩ := hT.kk ka K l ⊤ (AkM ka K l) (isConst_constants_of_constantSubfieldEqConstants hA ⊤)
  refine ⟨h1, h2, fun hl h0 => hl ?_⟩
  rw [ringChar.spec] at h0 ⊢
  rwa [← h3]

theorem constant_subfield_function_field (hT : TLeaves) (hA : ConstantSubfieldEqConstants) : LevelIsFunctionField := by
  intro ka K _ _ _ _ l _ _ hK H hH
  letI := FixedFieldConstantsAlgebra H
  exact hT.fn ka K l hK H hH (AkM ka K l) (isConst_constants_of_constantSubfieldEqConstants hA H)

end G
end PadicSections

end
