import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.LevelAlgebras
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.ConstantField

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem lowerConstants_isConst_upperLevel (H H₁ : Subgroup (Gal ka K l)) (hle : FixedFieldInfDelta H ≤ FixedFieldInfDelta H₁) :
    @TIsConst _ _ _ _ _ H₁ (towerFieldConstants (FixedFieldInfDelta H)) _ (lowerConstantsAlgebra hle) := by
  letI := lowerConstantsAlgebra hle
  intro x
  constructor
  · rintro ⟨c, rfl⟩
    exact (tLeaves.const ka K l H c).1 c.2
  · intro hx
    have hmem : (x : M ka K l) ∈ FixedFieldInfDelta H :=
      (IntermediateField.mem_fixedField_iff _ _).2 (fun g hg => hg.2 x hx)
    exact ⟨⟨⟨x, hmem⟩, (tLeaves.const ka K l H _).2 hx⟩, rfl⟩

def kummerCoverOverLowerLevel (H H₁ : Subgroup (Gal ka K l)) (hle : FixedFieldInfDelta H ≤ FixedFieldInfDelta H₁) (n : ℕ) (h : FixedFieldInfDelta H)
    (y : M ka K l) (hy : y ∈ FixedFieldInfDelta H₁) (hpow : y ^ n = (h : M ka K l))
    (hE : FixedFieldInfDelta H₁ = IntermediateField.adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y}))
    (hff : @IsFunField (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H₁) _ _ (lowerConstantsAlgebra hle)) :
    KummerCover (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) n h where
  E := FixedFieldInfDelta H₁
  aFE := inclusionAlgebra hle
  akE := lowerConstantsAlgebra hle
  tow := isScalarTower_lowerConstants_inclusion hle
  y := ⟨y, hy⟩
  pow := Subtype.ext (by rw [IntermediateField.coe_pow]; exact hpow)
  gen := adjoin_singleton_eq_top_of_eq_adjoin_union hle y hy hE
  ff := hff

end G
end PadicSections

end
