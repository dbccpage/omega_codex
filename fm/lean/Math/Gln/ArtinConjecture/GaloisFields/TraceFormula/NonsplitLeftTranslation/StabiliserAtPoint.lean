import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.StabiliserRule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

theorem partialColumnMatrix_mul_Eij (cc : Fin L → Q.y.K) : PartialColumnMatrix Q n j L cc * Eij Q n j = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, PartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Eij_mul_superdiagonalColumnMatrix (hLj : L + 1 < j) (cc : Fin L → Q.y.K) : Eij Q n j * SuperdiagonalColumnMatrix Q n L cc = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, SuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Eij_sq : Eij Q n j * Eij Q n j = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [Eij, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_add_partialRowMatrix_mul_self (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.entrywiseConjugate (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y) = LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y ∧
    (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y) * (LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y) = 0 := by
  refine ⟨by rw [barM_add, lowerBlock_bar, barM_partialRowMatrix], ?_⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, lowerBlock_sq, lowerBlock_mul_partialRowMatrix Q hrj, partialRowMatrix_mul_lowerBlock Q hLr, partialRowMatrix_mul_self Q (by omega)]
  simp

theorem act_Ty_one_add_low_mul (hLr : L < r) (hrj : r < j) (y cc : Fin L → Q.y.K) (X : Fin (j - 1 - r) × Fin r → Q.y.K)
    (W : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) ((1 + Low Q n r (j - 1) X * (Q.δv • SuperdiagonalColumnMatrix Q n L cc)) * W) = Q.act (Q.LowerTranslatedPoint n r j L y) W := by
  obtain ⟨hb, hsq⟩ := lowerBlock_add_partialRowMatrix_mul_self Q hLr hrj y (n := n)
  rw [Ty_eq_one_add_smul Q hLr hrj]
  refine stab_gen Q _ _ W hb hsq ?_ ?_ ?_ ?_
  · rw [barM_mul, barM_smul, Low_bar, barM_superdiagonalColumnMatrix, sig_delta, neg_smul, neg_mul_neg]
  · rw [Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E_Low, partialRowMatrix_mul_low Q hLr]; simp
  · rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul, superdiagonalColumnMatrix_mul_lowerBlock Q hLr,
      superdiagonalColumnMatrix_mul_partialRowMatrix Q (by omega)]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.δv • SuperdiagonalColumnMatrix Q n L cc), Matrix.smul_mul, superdiagonalColumnMatrix_mul_low Q hLr]; simp

theorem act_Ty_eq_act_one_add_smul_Eij (hl : j + r = n + L) (h2r : 2 * r ≤ n) (hjn : j < n) (hLr : L < r) (hrj : r < j)
    (y cc : Fin L → Q.y.K) (W : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.LowerTranslatedPoint n r j L y) ((1 + Q.δv • SuperdiagonalColumnMatrix Q n L cc) * W) =
      Q.act (Q.LowerTranslatedPoint n r j L y) (Q.nCol n r j (Q.zc r L cc) *
        ((1 + (Q.δv * Q.e.f (∑ i, y i * cc i)) • Eij Q n j) * W)) := by
  obtain ⟨hb, hsq⟩ := lowerBlock_add_partialRowMatrix_mul_self Q hLr hrj y (n := n)
  have hLj : L + 1 < j := by omega
  set E' := LowerBlock Q n r (Q.eJ n r j) + PartialRowMatrix Q n j L y
  set Z := PartialColumnMatrix Q n j L cc
  set C := SuperdiagonalColumnMatrix Q n L cc
  set t := Q.e.f (∑ i, y i * cc i)
  set Ei := Eij Q n j
  have hg : Q.nCol n r j (Q.zc r L cc) = 1 + Z := nCol_zc_eq_one_add_partialColumnMatrix Q hLr hrj.le cc
  have hcomm : E' * (1 + Z) - (1 + Z) * E' = t • Ei - C := by
    simp only [E', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    rw [lowerBlock_mul_partialColumnMatrix Q hl, partialRowMatrix_mul_partialColumnMatrix Q hLr hrj hjn, partialColumnMatrix_mul_lowerBlock Q hl h2r hjn hLr, partialColumnMatrix_mul_partialRowMatrix]
    abel
  set s := (1 + Z) + Q.δv • (E' * (1 + Z) - (1 + Z) * E')
  have hs : s = (1 + Z) * (1 + (Q.δv * t) • Ei) * (1 - Q.δv • C) := by
    have hs0 : s = (1 + Z) + Q.δv • (t • Ei - C) := by simp only [s]; rw [hcomm]
    rw [hs0]
    have hZE : Z * Ei = 0 := partialColumnMatrix_mul_Eij Q cc
    have hEC : Ei * C = 0 := Eij_mul_superdiagonalColumnMatrix Q hLj cc
    have hZC : Z * C = 0 := partialColumnMatrix_mul_superdiagonalColumnMatrix Q hLr hrj.le cc
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hZE, hEC, hZC, smul_zero,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc, add_zero, sub_zero]
    rw [smul_sub, smul_smul]
    abel
  have hCC : (1 - Q.δv • C) * (1 + Q.δv • C) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, superdiagonalColumnMatrix_mul_self,
      smul_zero, smul_zero, add_zero, add_sub_cancel_right]
  have hu : IsUnit s.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := (1 + Q.δv • C) * (1 - (Q.δv * t) • Ei) * (1 - Z)) ?_
    rw [hs]
    have h1 : (1 + (Q.δv * t) • Ei) * (1 - (Q.δv * t) • Ei) = 1 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Eij_sq,
        smul_zero, smul_zero, sub_zero, sub_add_cancel]
    have h2 : (1 + Z) * (1 - Z) = 1 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, partialColumnMatrix_mul_self Q hLr hrj.le, sub_zero,
        sub_add_cancel]
    calc (1 + Z) * (1 + (Q.δv * t) • Ei) * (1 - Q.δv • C) * ((1 + Q.δv • C) * (1 - (Q.δv * t) • Ei) * (1 - Z))
        = (1 + Z) * ((1 + (Q.δv * t) • Ei) * (((1 - Q.δv • C) * (1 + Q.δv • C)) * (1 - (Q.δv * t) • Ei)) * (1 - Z)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, Matrix.one_mul, h1, Matrix.one_mul, h2]
  have hZb : Q.entrywiseConjugate (1 + Z) = 1 + Z := by rw [barM_add, barM_one, barM_partialColumnMatrix]
  have hfix := act_fix Q (1 + Z) E' hZb hb hsq hu
  rw [← Ty_eq_one_add_smul Q hLr hrj] at hfix
  have hmain : Q.nCol n r j (Q.zc r L cc) * ((1 + (Q.δv * t) • Ei) * W) = s * ((1 + Q.δv • C) * W) := by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs, Matrix.mul_assoc _ (1 - Q.δv • C), hCC, Matrix.mul_one]
  have hfix' : Q.act (Q.LowerTranslatedPoint n r j L y) s = Q.LowerTranslatedPoint n r j L y := hfix
  rw [hmain, ← act_act Q (Q.LowerTranslatedPoint n r j L y) s, hfix']

end
end ArtinGaloisProofs.LeftColumnCoordinates
