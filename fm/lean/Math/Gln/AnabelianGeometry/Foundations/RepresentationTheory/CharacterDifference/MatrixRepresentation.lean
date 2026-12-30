import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.TraceInverse
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Induction

namespace PadicSections
namespace G

open Module

noncomputable def ColumnVectorRep {Γ : Type} [Group Γ] {n : ℕ}
    (r : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Representation ℂ Γ (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toAlgHom.toRingHom.toMonoidHom.comp
    ((Units.coeHom _).comp r)

theorem columnVectorRep_char {Γ : Type} [Group Γ] {n : ℕ}
    (r : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : Γ) :
    (ColumnVectorRep r).character g = Matrix.trace (r g : Matrix (Fin n) (Fin n) ℂ) := by
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix']
  simp only [ColumnVectorRep]
  exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' _)

end G
end PadicSections
