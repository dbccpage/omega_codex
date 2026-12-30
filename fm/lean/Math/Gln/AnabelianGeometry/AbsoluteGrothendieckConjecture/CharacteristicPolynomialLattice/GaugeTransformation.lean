import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.Basic

open Polynomial Matrix

namespace AbsoluteGrothendieck

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma gauge_int (ε : NNReal) (δ : F →+ F) (hδ : ∀ f, ‖δ f‖ ≤ ε * ‖f‖)
    {k k' : Matrix n n F} (hk : isUnitBallMatrix k) (hk' : isUnitBallMatrix k') (h1 : k' * k = 1)
    (A B : Matrix n n (ultrametricUnitBallSubring F)) (h : k * unitBallMatrixCoe B = unitBallMatrixCoe A * k + k.map δ) :
    A.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) =
      B.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) := by
  have hB : unitBallMatrixCoe B = k' * unitBallMatrixCoe A * k + k' * k.map δ := by
    have := congrArg (HMul.hMul k') h
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have hC : isUnitBallMatrix (k' * unitBallMatrixCoe A * k) :=
    isUnitBallMatrix_mul (isUnitBallMatrix_mul hk' (isInt_co A)) hk
  have hsmall : ∀ i j, ‖(k' * k.map δ) i j‖ ≤ 1 * ε :=
    norm_matrix_mul_apply_le _ _ zero_le_one ε.coe_nonneg hk' (fun i j => by
      simpa using (hδ (k i j)).trans (mul_le_of_le_one_right ε.coe_nonneg (hk i j)))
  rw [unitBall_charpoly_eq_of_conj A (unitBallMatrixLift _ hC) k k' h1 (by rw [unitBallMatrixCoe_lift])]
  apply charpoly_map_quotient_eq_of_norm_sub_le
  intro i j
  show ‖(k' * unitBallMatrixCoe A * k) i j - (unitBallMatrixCoe B) i j‖ ≤ ε
  rw [hB, Matrix.add_apply, sub_add_cancel_left, norm_neg]
  simpa using hsmall i j

lemma gauge_diag (ε : NNReal) (hε : (ε : ℝ) ≤ 1) (δ : F →+ F)
    (hδ : ∀ f, ‖δ f‖ ≤ ε * ‖f‖) (d : n → F) (hd : ∀ i, d i ≠ 0)
    (A B : Matrix n n (ultrametricUnitBallSubring F))
    (h : diagonal d * unitBallMatrixCoe B = unitBallMatrixCoe A * diagonal d + (diagonal d).map δ) :
    A.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) =
      B.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) := by
  set t : n → n → F := fun i j => if i = j then δ (d i) / d i else 0 with ht
  have htle : ∀ i j, ‖t i j‖ ≤ ε := by
    intro i j
    simp only [ht]
    split_ifs
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hd i))]
      exact hδ (d i)
    · simp
  have he : ∀ i j, (d i)⁻¹ * (A i j : F) * d j = B i j - t i j := by
    intro i j
    have e := congrFun (congrFun h i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply] at e
    change d i * (B i j : F) = (A i j : F) * d j + δ (if i = j then d i else 0) at e
    have e' : (B i j : F) = (d i)⁻¹ * ((A i j : F) * d j + δ (if i = j then d i else 0)) := by
      rw [← e, ← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
    rw [e', ht]
    show _ = _ - (if i = j then δ (d i) / d i else 0)
    split_ifs with hij
    · subst hij
      rw [div_eq_mul_inv]
      ring
    · rw [map_zero]
      ring
  have hC : isUnitBallMatrix (diagonal (fun i => (d i)⁻¹) * unitBallMatrixCoe A * diagonal d) := by
    intro i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    rw [show (d i)⁻¹ * ((ultrametricUnitBallSubring F).subtype (A i j)) * d j = (d i)⁻¹ * (A i j : F) * d j from rfl,
      he, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (B i j).2 (by rw [norm_neg]; exact (htle i j).trans hε))
  have h1 : diagonal (fun i => (d i)⁻¹) * diagonal d = (1 : Matrix n n F) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hd i)
  rw [unitBall_charpoly_eq_of_conj A (unitBallMatrixLift _ hC) (diagonal d) _ h1 (by rw [unitBallMatrixCoe_lift])]
  apply charpoly_map_quotient_eq_of_norm_sub_le
  intro i j
  show ‖(diagonal (fun i => (d i)⁻¹) * unitBallMatrixCoe A * diagonal d) i j - (B i j : F)‖ ≤ ε
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  rw [show (d i)⁻¹ * ((ultrametricUnitBallSubring F).subtype (A i j)) * d j = (d i)⁻¹ * (A i j : F) * d j from rfl,
    he, sub_sub_cancel_left, norm_neg]
  exact htle i j

end AbsoluteGrothendieck
