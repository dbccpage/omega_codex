import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04

namespace PadicSections
namespace G

variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem tower_fixedField_antitone {G H : Subgroup (Gal ka K l)} (h : G ≤ H) : FixedFieldInfDelta H ≤ FixedFieldInfDelta G := by
  intro x hx g
  exact hx ⟨g.1, inf_le_inf_right _ h g.2⟩

theorem mem_tower_fixedField_of_isConst (H : Subgroup (Gal ka K l)) (x : M ka K l) (hx : IsConstM x) :
    x ∈ FixedFieldInfDelta H := by
  intro g
  exact g.2.2 x hx

theorem stabIn_le (H : Subgroup (Gal ka K l)) (r : M ka K l) : stabIn H r ≤ H := inf_le_left

theorem mem_fixedField_stabIn₂ (H : Subgroup (Gal ka K l)) (r : M ka K l) : r ∈ FixedFieldInfDelta (stabIn H r) := by
  intro g
  exact g.2.1.2

theorem mem_delta_iff_actsAs_zero (g : Gal ka K l) [Field ka] [Algebra ka K] :
    g ∈ Delta ka K l ↔ ActsAs ka K l g 0 := by
  simp only [ActsAs, pow_zero, pow_one]
  rfl

end G
end PadicSections
