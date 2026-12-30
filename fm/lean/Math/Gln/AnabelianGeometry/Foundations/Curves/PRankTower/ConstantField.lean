import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.GeometricSubgroup

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

omit [Field ka] [Algebra ka K] in
theorem isConstantField_transfer_fixedField {G H : Subgroup (Gal ka K l)} (k : Type) [Field k] [Algebra k (FixedFieldInfDelta H)]
    [Algebra k (FixedFieldInfDelta G)] (φ : FixedFieldInfDelta H →+* FixedFieldInfDelta G) (hc : ∀ y : FixedFieldInfDelta H, ((φ y : FixedFieldInfDelta G) : M ka K l) = y)
    (hkm : ∀ c : k, algebraMap k (FixedFieldInfDelta G) c = φ (algebraMap k (FixedFieldInfDelta H) c))
    (hk : TIsConst H k) : TIsConst G k := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩
    rw [hkm, hc]
    exact (hk _).1 ⟨c, rfl⟩
  · intro hx
    obtain ⟨c, hc'⟩ := (hk ⟨x, mem_tower_fixedField_of_isConst H x hx⟩).2 hx
    refine ⟨c, Subtype.ext ?_⟩
    rw [hkm, hc, hc']

end G
end PadicSections
