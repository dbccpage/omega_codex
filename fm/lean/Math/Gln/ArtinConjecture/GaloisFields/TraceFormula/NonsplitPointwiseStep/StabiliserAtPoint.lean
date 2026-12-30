import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.StabiliserRule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

theorem stepPartialColumnMatrix_mul_matrixUnit (cc : Fin L → Q.y.K) : StepPartialColumnMatrix Q n j L cc * Eij Q n j = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, StepPartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem matrixUnit_mul_stepSuperdiagonalColumnMatrix (hLj : L + 1 < j) (cc : Fin L → Q.y.K) : Eij Q n j * StepSuperdiagonalColumnMatrix Q n L cc = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, StepSuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Eij_sq : Eij Q n j * Eij Q n j = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_add_stepPartialRow_conj_and_mul_self (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.entrywiseConjugate (LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y) = LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y ∧
    (LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y) * (LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y) = 0 := by
  refine ⟨by rw [conjMatrix_add₄, lowerBlock_bar, conj_stepPartialRowMatrix], ?_⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, lowerBlock_sq, lowerBlock_mul_stepPartialRowMatrix Q hrj, stepPartialRowMatrix_mul_lowerBlock Q hLr, stepPartialRowMatrix_mul_self Q (by omega)]
  simp

theorem act_translatedPoint_one_add_low_mul (hLr : L < r) (hrj : r < j) (y cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (W : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) ((1 + Low Q n r (j - 1) X * (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc)) * W) = Q.act (Q.LowerTranslatedPoint n r j L y) W := by
  obtain ⟨hb, hsq⟩ := lowerBlock_add_stepPartialRow_conj_and_mul_self Q hLr hrj y (n := n)
  rw [translatedPoint_eq_lowerBlock_add_stepPartialRow Q hLr hrj]
  refine stab_gen Q _ _ W hb hsq ?_ ?_ ?_ ?_
  · rw [conjMatrix_mul₇, conjMatrix_smul₄, Low_bar, conj_stepSuperdiagonalColumnMatrix, sig_delta, neg_smul, neg_mul_neg]
  · rw [Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E_Low, stepPartialRowMatrix_mul_low Q hLr]; simp
  · rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul, stepSuperdiagonalColumnMatrix_mul_lowerBlock Q hLr,
      stepSuperdiagonalColumn_mul_stepPartialRow Q (by omega)]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.δv • StepSuperdiagonalColumnMatrix Q n L cc), Matrix.smul_mul, stepSuperdiagonalColumnMatrix_mul_low Q hLr]; simp

theorem act_translatedPoint_eq_act_columnUnipotent_mul (hl : j + r = n + L) (h2r : 2 * r ≤ n) (hjn : j < n) (hLr : L < r) (hrj : r < j)
    (y cc : Fin L → Q.y.K) (W : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) ((1 + Q.δv • StepSuperdiagonalColumnMatrix Q n L cc) * W) =
      Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) *
        ((1 + (Q.δv * Q.e.f (∑ i, y i * cc i)) • Eij Q n j) * W)) := by
  obtain ⟨hb, hsq⟩ := lowerBlock_add_stepPartialRow_conj_and_mul_self Q hLr hrj y (n := n)
  have hLj : L + 1 < j := by omega
  set E' := LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y
  set Z := StepPartialColumnMatrix Q n j L cc
  set C := StepSuperdiagonalColumnMatrix Q n L cc
  set t := Q.e.f (∑ i, y i * cc i)
  set Ei := Eij Q n j
  have hg : Q.nCol n r j (Q.zc r L cc) = 1 + Z := columnUnipotent_eq_one_add_stepPartialColumnMatrix Q hLr hrj.le cc
  have hcomm : E' * (1 + Z) - (1 + Z) * E' = t • Ei - C := by
    simp only [E', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    rw [lowerBlock_mul_stepPartialColumnMatrix Q hl, stepPartialRow_mul_stepPartialColumn Q hLr hrj hjn, stepPartialColumnMatrix_mul_lowerBlock Q hl h2r hjn hLr, stepPartialColumn_mul_stepPartialRow]
    abel
  set s := (1 + Z) + Q.δv • (E' * (1 + Z) - (1 + Z) * E')
  have hs : s = (1 + Z) * (1 + (Q.δv * t) • Ei) * (1 - Q.δv • C) := by
    have hs0 : s = (1 + Z) + Q.δv • (t • Ei - C) := by simp only [s]; rw [hcomm]
    rw [hs0]
    have hZE : Z * Ei = 0 := stepPartialColumnMatrix_mul_matrixUnit Q cc
    have hEC : Ei * C = 0 := matrixUnit_mul_stepSuperdiagonalColumnMatrix Q hLj cc
    have hZC : Z * C = 0 := stepPartialColumn_mul_stepSuperdiagonalColumn Q hLr hrj.le cc
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hZE, hEC, hZC, smul_zero,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc, add_zero, sub_zero]
    rw [smul_sub, smul_smul]
    abel
  have hCC : (1 - Q.δv • C) * (1 + Q.δv • C) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, stepSuperdiagonalColumnMatrix_mul_self,
      smul_zero, smul_zero, add_zero, add_sub_cancel_right]
  have hu : IsUnit s.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := (1 + Q.δv • C) * (1 - (Q.δv * t) • Ei) * (1 - Z)) ?_
    rw [hs]
    have h1 : (1 + (Q.δv * t) • Ei) * (1 - (Q.δv * t) • Ei) = 1 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Eij_sq,
        smul_zero, smul_zero, sub_zero, sub_add_cancel]
    have h2 : (1 + Z) * (1 - Z) = 1 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, stepPartialColumnMatrix_mul_self Q hLr hrj.le, sub_zero,
        sub_add_cancel]
    calc (1 + Z) * (1 + (Q.δv * t) • Ei) * (1 - Q.δv • C) * ((1 + Q.δv • C) * (1 - (Q.δv * t) • Ei) * (1 - Z))
        = (1 + Z) * ((1 + (Q.δv * t) • Ei) * (((1 - Q.δv • C) * (1 + Q.δv • C)) * (1 - (Q.δv * t) • Ei)) * (1 - Z)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, Matrix.one_mul, h1, Matrix.one_mul, h2]
  have hZb : Q.entrywiseConjugate (1 + Z) = 1 + Z := by rw [conjMatrix_add₄, conjMatrix_one₆, conj_stepPartialColumnMatrix]
  have hfix := act_fix Q (1 + Z) E' hZb hb hsq hu
  rw [← translatedPoint_eq_lowerBlock_add_stepPartialRow Q hLr hrj] at hfix
  have hmain : Q.nCol n r j (Q.zc r L cc) * ((1 + (Q.δv * t) • Ei) * W) = s * ((1 + Q.δv • C) * W) := by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs, Matrix.mul_assoc _ (1 - Q.δv • C), hCC, Matrix.mul_one]
  have hfix' : Q.act (Q.LowerTranslatedPoint n r j L y) s = Q.LowerTranslatedPoint n r j L y := hfix
  rw [hmain, ← act_act Q (Q.LowerTranslatedPoint n r j L y) s, hfix']

end
end ArtinGaloisProofs.PointwiseOrbitStep
