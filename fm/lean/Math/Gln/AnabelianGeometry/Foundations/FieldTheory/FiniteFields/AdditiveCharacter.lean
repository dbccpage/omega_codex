import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem psiEx_holds : PsiEx := by
  intro l _ ka _ _
  have hch : ringChar (EllAdicAlgClosure l) ≠ ringChar ka := by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime ka (ringChar ka)).ne_zero.symm
  let ψ := AddChar.FiniteField.primitiveChar ka (EllAdicAlgClosure l) hch
  have : FiniteDimensional (EllAdicAlgClosure l) (CyclotomicField ψ.n (EllAdicAlgClosure l)) := by
    exact IsCyclotomicExtension.finite {(ψ.n : ℕ)} (EllAdicAlgClosure l) _
  have : Algebra.IsAlgebraic (EllAdicAlgClosure l) (CyclotomicField ψ.n (EllAdicAlgClosure l)) := Algebra.IsAlgebraic.of_finite _ _
  let f : CyclotomicField ψ.n (EllAdicAlgClosure l) →ₐ[EllAdicAlgClosure l] EllAdicAlgClosure l := IsAlgClosed.lift
  refine ⟨f.toRingHom.toMonoidHom.compAddChar ψ.char, ?_⟩
  have h1 : ψ.char ≠ 1 := by
    have := ψ.prim one_ne_zero
    rwa [AddChar.mulShift_one] at this
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 h1
  rw [AddChar.ne_one_iff]
  refine ⟨a, fun h => ha ?_⟩
  apply f.toRingHom.injective
  simpa using h

end FunctionFieldLFunctionRoots
end G
end PadicSections
