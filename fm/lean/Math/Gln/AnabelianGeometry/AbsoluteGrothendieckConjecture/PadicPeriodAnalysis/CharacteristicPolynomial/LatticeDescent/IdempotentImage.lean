import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

theorem nonempty_basis_range_idempotent_of_trace {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    {n m : ℕ} (e : Matrix (Fin n) (Fin n) R) (he : e * e = e) (htr : e.trace = (m : R)) :
    Nonempty (Module.Basis (Fin m) R (LinearMap.range e.mulVecLin)) := by
  have hf : IsIdempotentElem e.mulVecLin := by
    change e.mulVecLin * e.mulVecLin = e.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, he]
  have htr' : LinearMap.trace R (Fin n → R) e.mulVecLin = (m : R) := by
    change LinearMap.trace R (Fin n → R) (Matrix.toLin' e) = _
    rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', htr]
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hf).trace] at htr'
  have hrank : Module.finrank R (LinearMap.range e.mulVecLin) = m := by exact_mod_cast htr'
  exact ⟨Module.finBasisOfFinrankEq R _ hrank⟩

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
