import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.CoordinatesStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

theorem coordinatesIntegralInBasis_thm : coordinatesIntegralInBasis := by
  intro R _ _ K _ _ _ n m w hw E hE B c h
  have key : ∀ i j, (E.map (algebraMap R K) * B) i j = algebraMap R K (c i j) := by
    intro i0 j
    rw [Fintype.linearIndependent_iff] at hw
    have h0 := hw (fun i => (E.map (algebraMap R K) * B) i j - algebraMap R K (c i j)) ?_ i0
    · exact sub_eq_zero.1 h0
    funext l
    have hj := congrFun (h j) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply,
      Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [sub_eq_zero, ← hj]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hE' : IsUnit (E.map (algebraMap R K)).det := by
    rw [show (E.map (algebraMap R K)).det = algebraMap R K E.det from (RingHom.map_det _ E).symm]
    exact hE.map _
  refine ⟨E⁻¹ * c, ?_⟩
  have hinv : (E⁻¹).map (algebraMap R K) * E.map (algebraMap R K) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul E hE]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hEB : E.map (algebraMap R K) * B = c.map (algebraMap R K) := by
    ext i j; rw [key]; rfl
  calc B = ((E⁻¹).map (algebraMap R K) * E.map (algebraMap R K)) * B := by rw [hinv, Matrix.one_mul]
    _ = (E⁻¹).map (algebraMap R K) * c.map (algebraMap R K) := by rw [Matrix.mul_assoc, hEB]
    _ = (E⁻¹ * c).map (algebraMap R K) := by rw [Matrix.map_mul]

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
