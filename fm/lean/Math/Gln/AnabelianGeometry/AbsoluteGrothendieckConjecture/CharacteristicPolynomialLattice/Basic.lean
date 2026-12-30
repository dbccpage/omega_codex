import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialStatement

open Polynomial Matrix

namespace AbsoluteGrothendieck

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {n : Type*} [Fintype n] [DecidableEq n]

def isUnitBallMatrix (M : Matrix n n F) : Prop := ∀ i j, ‖M i j‖ ≤ 1

def isIntegralInvertibleMatrix (k : Matrix n n F) : Prop :=
  ∃ k' : Matrix n n F, isUnitBallMatrix k ∧ isUnitBallMatrix k' ∧ k' * k = 1 ∧ k * k' = 1

def unitBallMatrixLift (M : Matrix n n F) (h : isUnitBallMatrix M) : Matrix n n (ultrametricUnitBallSubring F) :=
  fun i j => ⟨M i j, h i j⟩

abbrev unitBallMatrixCoe (A : Matrix n n (ultrametricUnitBallSubring F)) : Matrix n n F := A.map (ultrametricUnitBallSubring F).subtype

omit [Fintype n] [DecidableEq n] in
lemma unitBallMatrixCoe_lift (M : Matrix n n F) (h : isUnitBallMatrix M) : unitBallMatrixCoe (unitBallMatrixLift M h) = M := by
  ext i j; rfl

omit [Fintype n] [DecidableEq n] in
lemma isInt_co (A : Matrix n n (ultrametricUnitBallSubring F)) : isUnitBallMatrix (unitBallMatrixCoe A) := fun i j => (A i j).2

lemma ultrametric_norm_sum_le₃ {ι : Type*} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

omit [DecidableEq n] in
lemma norm_matrix_mul_apply_le (M N : Matrix n n F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ∀ i j, ‖M i j‖ ≤ a) (hN : ∀ i j, ‖N i j‖ ≤ b) : ∀ i j, ‖(M * N) i j‖ ≤ a * b := by
  intro i j
  rw [Matrix.mul_apply]
  refine ultrametric_norm_sum_le₃ _ _ (mul_nonneg ha hb) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hM i k) (hN k j) (norm_nonneg _) ha

omit [DecidableEq n] in
lemma isUnitBallMatrix_mul {M N : Matrix n n F} (hM : isUnitBallMatrix M) (hN : isUnitBallMatrix N) :
    isUnitBallMatrix (M * N) := by
  intro i j
  simpa using norm_matrix_mul_apply_le M N zero_le_one zero_le_one hM hN i j

lemma isUnitBallMatrix_one : isUnitBallMatrix (1 : Matrix n n F) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma isIntegralInvertibleMatrix_mul {k l : Matrix n n F} (hk : isIntegralInvertibleMatrix k) (hl : isIntegralInvertibleMatrix l) :
    isIntegralInvertibleMatrix (k * l) := by
  obtain ⟨k', hk1, hk2, hk3, hk4⟩ := hk
  obtain ⟨l', hl1, hl2, hl3, hl4⟩ := hl
  refine ⟨l' * k', isUnitBallMatrix_mul hk1 hl1, isUnitBallMatrix_mul hl2 hk2, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc k', hk3, Matrix.one_mul, hl3]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc l, hl4, Matrix.one_mul, hk4]

lemma charpoly_map_quotient_eq_of_norm_sub_le (ε : NNReal) (A B : Matrix n n (ultrametricUnitBallSubring F))
    (h : ∀ i j, ‖(A i j : F) - B i j‖ ≤ ε) :
    A.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) =
      B.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  rw [Ideal.Quotient.eq]
  show ‖((A i j - B i j : ultrametricUnitBallSubring F) : F)‖ ≤ ε
  simpa using h i j

lemma unitBall_charpoly_eq_of_conj (A B : Matrix n n (ultrametricUnitBallSubring F)) (g g' : Matrix n n F) (hg : g' * g = 1)
    (h : unitBallMatrixCoe B = g' * unitBallMatrixCoe A * g) : A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (ultrametricUnitBallSubring F).subtype Subtype.val_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  change (unitBallMatrixCoe A).charpoly = (unitBallMatrixCoe B).charpoly
  rw [h]
  have hg2 : g * g' = 1 := mul_eq_one_comm.mp hg
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hg2, Matrix.one_mul]

end AbsoluteGrothendieck
