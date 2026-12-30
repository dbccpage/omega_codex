import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionSubfields.FiniteIndexSubfield

noncomputable section

namespace PadicSections.G.Mv

theorem finiteDimensional_of_funField_algHom {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E) :
    @FiniteDimensional F E _ _ a.toRingHom.toAlgebra.toModule := by
  letI : Algebra F E := a.toRingHom.toAlgebra
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hF
  have hax : Transcendental k (a x) := fun h =>
    hx ((isAlgebraic_algHom_iff a a.toRingHom.injective).1 h)
  have hfin : FiniteDimensional a.fieldRange E := (isFunField_and_finiteDimensional_of_transcendental hE a.fieldRange ⟨x, rfl⟩ hax).2
  let e : F ≃ₐ[k] a.fieldRange := AlgEquiv.ofInjectiveField a
  letI : Algebra F a.fieldRange := e.toRingEquiv.toRingHom.toAlgebra
  haveI : IsScalarTower F a.fieldRange E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite F a.fieldRange :=
    Module.Finite.of_surjective (Algebra.linearMap F a.fieldRange) e.surjective
  exact Module.Finite.trans a.fieldRange E

end PadicSections.G.Mv
