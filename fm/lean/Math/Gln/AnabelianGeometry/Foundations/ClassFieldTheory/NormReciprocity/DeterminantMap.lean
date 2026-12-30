import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem map_det_oneAddGenericMatrix {Ω Ω' : Type} [Field Ω] [Field Ω'] (f : Ω →+* Ω') {n : Type} [Fintype n] [DecidableEq n]
    {m : ℕ} (N : Fin m → Matrix n n Ω) :
    MvPolynomial.map f (oneAddGenericMatrix N).det = (oneAddGenericMatrix (fun i => (N i).map f)).det := by
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp [oneAddGenericMatrix, Matrix.one_apply, Matrix.sum_apply]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
