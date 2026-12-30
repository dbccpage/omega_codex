import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.UnipotentTrace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem linearMap_trace_toLin_eq_matrix_trace {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R) :
    LinearMap.trace R (Fin s → R) (Matrix.toLin' M) = Matrix.trace M := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin s)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem matrix_trace_mul_eq_of_intertwining {R : Type*} [CommRing R] [IsReduced R] {r s : ℕ}
    (N : Submodule R (Fin r → R)) (io : Matrix (Fin r) (Fin s) R)
    (hio : Function.Injective io.mulVec) (a b : Matrix (Fin s) (Fin s) R)
    (A K : Matrix (Fin r) (Fin r) R) (hA : io * a = A * io) (hK : io * b = K * io)
    (hAN : ∀ y ∈ N, A.mulVec y ∈ N) (hK1 : ∀ x, K.mulVec x - x ∈ N) (hK0 : ∀ y ∈ N, K.mulVec y = y) :
    Matrix.trace (a * b) = Matrix.trace a := by
  have h := trace_mul_eq_trace_of_unipotent N (Matrix.toLin' io) hio (Matrix.toLin' a) (Matrix.toLin' b)
    (Matrix.toLin' A) (Matrix.toLin' K)
    (by rw [← Matrix.toLin'_mul, hA, Matrix.toLin'_mul])
    (by rw [← Matrix.toLin'_mul, hK, Matrix.toLin'_mul])
    (fun y hy => by simpa using hAN y hy) (fun x => by simpa using hK1 x)
    (fun y hy => by simpa using hK0 y hy)
  have e : Matrix.toLin' a * Matrix.toLin' b = Matrix.toLin' (a * b) := (Matrix.toLin'_mul a b).symm
  rw [e] at h
  rwa [linearMap_trace_toLin_eq_matrix_trace, linearMap_trace_toLin_eq_matrix_trace] at h

end Hzk
end G
end PadicSections
