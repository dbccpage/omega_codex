import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.LeibnizRule

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open Matrix

theorem derivation_det_eq_det_mul_trace_sub {A : Type} [CommRing A] {R : ℕ} (D : A → A) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y) (U T S : Matrix (Fin R) (Fin R) A)
    (h : U * S = U.map D + T * U) : D U.det = U.det * (S.trace - T.trace) := by
  have h1 : ∀ j, (updateCol U j (fun i => D (U i j))).det = (U.adjugate * U.map D) j j := fun j => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  have h2 : U.map D = U * S - T * U := by rw [h, add_sub_cancel_right]
  rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant.derivation_det_eq_sum_updateCol D hadd hmul]
  simp only [h1]
  change (U.adjugate * U.map D).trace = _
  rw [h2, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, adjugate_mul, trace_mul_comm U.adjugate, Matrix.mul_assoc,
    mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_sub]

end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
