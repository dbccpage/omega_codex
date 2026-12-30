import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace FunLeftTrace

open Classical in
theorem trace_funLeft (R Q : Type) [CommRing R] [Fintype Q] [DecidableEq Q] (π : Q → Q) :
    LinearMap.trace R (Q → R) (LinearMap.funLeft R R π) =
      ((Finset.univ.filter (fun c => π c = c)).card : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R Q), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.funLeft_apply, Pi.single_apply]
  rw [Finset.sum_boole]

end FunLeftTrace
end G
end PadicSections
