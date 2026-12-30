import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace FinrankNonzero

variable {k T : Type} [Field k] [Field T] [Algebra k T]

theorem finrank_ne_zero (F E : IntermediateField k T) (hFE : F ≤ E) (H : Subgroup (E ≃ₐ[k] E)) [Finite H]
    (hfix : IntermediateField.fixedField H = (IntermediateField.inclusion hFE).fieldRange) :
    @Module.finrank F E _ _ (IntermediateField.inclusion hFE).toRingHom.toAlgebra.toModule ≠ 0 := by
  letI : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have h1 : FiniteDimensional (FixedPoints.subfield H E) E := inferInstance
  have h2 : Module.finrank (FixedPoints.subfield H E) E ≠ 0 := Module.finrank_pos.ne'
  let i : F ≃+* FixedPoints.subfield H E :=
    (AlgEquiv.ofInjectiveField (IntermediateField.inclusion hFE)).toRingEquiv.trans
      (RingEquiv.subfieldCongr (congrArg IntermediateField.toSubfield hfix.symm))
  have h3 := Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (by ext x; rfl)
  rw [h3]
  exact h2

end FinrankNonzero

end PadicSections.G.Mv
