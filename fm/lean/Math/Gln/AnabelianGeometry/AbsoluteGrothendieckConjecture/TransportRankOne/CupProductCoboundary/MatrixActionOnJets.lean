import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.ConnectionJetMap

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

theorem powerSeries_coeff_zero_mul (f g : PowerSeries CC) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_zero_eq_constantCoeff_apply]

theorem powerSeries_coeff_one_mul₂ (f g : PowerSeries CC) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem coeff_zero_one_C_mul_X_mul (b : CC) (f : PowerSeries CC) :
    coeff 0 (C b * X * f) = 0 ∧ coeff 1 (C b * X * f) = b * coeff 0 f := by
  rw [mul_assoc, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_succ_X_mul]
  simp

def oneJetBlockMatrix (X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) CC :=
  Matrix.fromBlocks (X.map (coeff 0)) 0 (X.map (coeff 1) + b • X.map (coeff 0)) (X.map (coeff 0))

theorem oneJetBlockMatrix_mulVec_inl (X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) (u : Fin R ⊕ Fin R → CC) (r : Fin R) :
    (oneJetBlockMatrix X b).mulVec u (Sum.inl r) = ∑ r', coeff 0 (X r r') * u (Sum.inl r') := by
  simp [oneJetBlockMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem oneJetBlockMatrix_mulVec_inr (X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) (u : Fin R ⊕ Fin R → CC) (r : Fin R) :
    (oneJetBlockMatrix X b).mulVec u (Sum.inr r) = ∑ r', ((coeff 1 (X r r') + b * coeff 0 (X r r')) * u (Sum.inl r') +
      coeff 0 (X r r') * u (Sum.inr r')) := by
  simp [oneJetBlockMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]

theorem oneJetBlockMatrix_mul (X Y : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b b' : CC) :
    oneJetBlockMatrix (X * Y) (b + b') = oneJetBlockMatrix X b * oneJetBlockMatrix Y b' := by
  have h0 : (X * Y).map (coeff 0) = X.map (coeff 0) * Y.map (coeff 0) := by
    ext i j; simp [Matrix.mul_apply, map_sum, powerSeries_coeff_zero_mul]
  have h1 : (X * Y).map (coeff 1) = X.map (coeff 0) * Y.map (coeff 1) + X.map (coeff 1) * Y.map (coeff 0) := by
    ext i j; simp [Matrix.mul_apply, map_sum, powerSeries_coeff_one_mul₂, Finset.sum_add_distrib]
  rw [oneJetBlockMatrix, oneJetBlockMatrix, oneJetBlockMatrix, Matrix.fromBlocks_multiply, h0, h1]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, add_smul, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero]
    abel
  · simp

theorem oneJetBlockMatrix_sub (X Y : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) :
    oneJetBlockMatrix (X - Y) b = oneJetBlockMatrix X b - oneJetBlockMatrix Y b := by
  ext (i | i) (j | j) <;> simp [oneJetBlockMatrix, mul_sub] <;> ring

theorem oneJetBlockMatrix_smul (c : CC) (X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) :
    oneJetBlockMatrix ((C c : PowerSeries CC) • X) b = c • oneJetBlockMatrix X b := by
  ext (i | i) (j | j) <;> simp [oneJetBlockMatrix, coeff_C_mul] <;> ring

theorem jetBlock_expSeries_smul_one (y : CC) : oneJetBlockMatrix ((es y : PowerSeries CC) • (1 : Matrix (Fin R) (Fin R) (PowerSeries CC))) (-y) = 1 := by
  have e0 : coeff 0 (es y) = 1 := by simp [es, coeff_rescale, coeff_exp]
  have e1 : coeff 1 (es y) = y := by simp [es, coeff_rescale, coeff_exp]
  have e0' : constantCoeff (es y) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact e0
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [oneJetBlockMatrix, Matrix.one_apply, hij, e0, e1, e0']

def isKernelOneJet (δ : Fin R → PowerSeries CC) (u : Fin R ⊕ Fin R → CC) : Prop :=
  ∑ r, coeff 0 (δ r) * u (Sum.inl r) = 0 ∧
    ∑ r, (coeff 1 (δ r) * u (Sum.inl r) + coeff 0 (δ r) * u (Sum.inr r)) = 0

theorem jetBlock_vecMulVec_mulVec_eq_zero (m δ : Fin R → PowerSeries CC) (b : CC) {u : Fin R ⊕ Fin R → CC} (hu : isKernelOneJet δ u) :
    (oneJetBlockMatrix (Matrix.vecMulVec m δ) b).mulVec u = 0 := by
  funext i
  rcases i with r | r
  · rw [oneJetBlockMatrix_mulVec_inl]
    simp only [Matrix.vecMulVec_apply, powerSeries_coeff_zero_mul, Pi.zero_apply]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hu.1, mul_zero]
  · rw [oneJetBlockMatrix_mulVec_inr]
    simp only [Matrix.vecMulVec_apply, powerSeries_coeff_zero_mul, powerSeries_coeff_one_mul₂, Pi.zero_apply]
    have : ∑ r', ((coeff 0 (m r) * coeff 1 (δ r') + coeff 1 (m r) * coeff 0 (δ r') +
        b * (coeff 0 (m r) * coeff 0 (δ r'))) * u (Sum.inl r') + coeff 0 (m r) * coeff 0 (δ r') * u (Sum.inr r')) =
        coeff 0 (m r) * ∑ r', (coeff 1 (δ r') * u (Sum.inl r') + coeff 0 (δ r') * u (Sum.inr r')) +
          (coeff 1 (m r) + b * coeff 0 (m r)) * ∑ r', coeff 0 (δ r') * u (Sum.inl r') := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hu.1, hu.2]
    ring

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
