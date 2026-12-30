import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.PointwiseStep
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

def StepPartialRowMatrix (n j L : ℕ) (y : Fin L → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : i.val + 1 = j ∧ c.val < L then Q.e.f (y ⟨c.val, h.2⟩) else 0

def Eij (n j : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c => if i.val + 1 = j ∧ c.val = j then 1 else 0

section
variable {n r j L : ℕ}

theorem rowUnipotent_eq_one_add_smul_stepPartialRowMatrix (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.nRow n r j (-(Q.δv • Q.zc r L y)) = 1 + (-Q.δv) • StepPartialRowMatrix Q n j L y := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, QL.zc, StepPartialRowMatrix, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.neg_apply, Pi.smul_apply]
  by_cases h : i = c
  · subst h; split_ifs <;> first | (exfalso; omega) | simp
  · simp only [h, if_false, zero_add]
    split_ifs <;> first | (exfalso; omega) | ring | simp

theorem conj_stepPartialRowMatrix (y : Fin L → Q.y.K) : Q.entrywiseConjugate (StepPartialRowMatrix Q n j L y) = StepPartialRowMatrix Q n j L y := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, StepPartialRowMatrix, of_apply]
  split_ifs <;> simp [fixF]

theorem stepPartialRowMatrix_mul_self (hLj : L + 1 < j) (y : Fin L → Q.y.K) : StepPartialRowMatrix Q n j L y * StepPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialRowMatrix_mul_lowerBlock (hLr : L < r) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    StepPartialRowMatrix Q n j L y * LowerBlock Q n r Y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_mul_stepPartialRowMatrix (hrj : r < j) (y : Fin L → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    LowerBlock Q n r Y * StepPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, LowerBlock, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialRowMatrix_mul_low (hLr : L < r) {J : ℕ} (y : Fin L → Q.y.K) (X : Fin (J - r) × Fin r → Q.y.K) :
    StepPartialRowMatrix Q n j L y * Low Q n r J X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepSuperdiagonalColumn_mul_stepPartialRow (hLj : L + 1 < j) (y cc : Fin L → Q.y.K) : StepSuperdiagonalColumnMatrix Q n L cc * StepPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, StepSuperdiagonalColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem stepPartialColumn_mul_stepPartialRow (y cc : Fin L → Q.y.K) : StepPartialColumnMatrix Q n j L cc * StepPartialRowMatrix Q n j L y = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StepPartialRowMatrix, StepPartialColumnMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem sum_dite_mul_eq_map_sum_mul (y cc : Fin L → Q.y.K) {m : ℕ} (hLm : L ≤ m) :
    ∑ s : Fin m, (if h : s.val < L then Q.e.f (y ⟨s.val, h⟩) * Q.e.f (cc ⟨s.val, h⟩) else 0) =
      Q.e.f (∑ i, y i * cc i) := by
  rw [map_sum]
  let f : ℕ → Q.x.K := fun s => if h : s < L then Q.e.f (y ⟨s, h⟩) * Q.e.f (cc ⟨s, h⟩) else 0
  have h1 : ∑ s : Fin m, (if h : s.val < L then Q.e.f (y ⟨s.val, h⟩) * Q.e.f (cc ⟨s.val, h⟩) else 0) =
      ∑ s ∈ Finset.range m, f s := (Fin.sum_univ_eq_sum_range f m)
  have h2 : ∑ i : Fin L, Q.e.f (y i * cc i) = ∑ s ∈ Finset.range L, f s := by
    rw [← Fin.sum_univ_eq_sum_range f L]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, i.2, map_mul]
  rw [h1, h2]
  symm
  refine Finset.sum_subset (Finset.range_mono hLm) fun s _ hs => ?_
  simp only [Finset.mem_range, not_lt] at hs
  simp [f, show ¬ s < L by omega]

theorem stepPartialRow_mul_stepPartialColumn (hLr : L < r) (hrj : r < j) (hjn : j < n) (y cc : Fin L → Q.y.K) :
    StepPartialRowMatrix Q n j L y * StepPartialColumnMatrix Q n j L cc = Q.e.f (∑ i, y i * cc i) • Eij Q n j := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Eij, of_apply]
  by_cases hab : a.val + 1 = j ∧ b.val = j
  · rw [if_pos hab, mul_one, ← sum_dite_mul_eq_map_sum_mul Q y cc (m := n) (by omega)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [StepPartialRowMatrix, StepPartialColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | rfl | simp_all
  · rw [if_neg hab, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [StepPartialRowMatrix, StepPartialColumnMatrix, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

theorem translatedPoint_eq_lowerBlock_add_stepPartialRow (hLr : L < r) (hrj : r < j) (y : Fin L → Q.y.K) :
    Q.LowerTranslatedPoint n r j L y = 1 + (2 * Q.δv) • (LowerBlock Q n r (Q.eJ n r j) + StepPartialRowMatrix Q n j L y) := by
  unfold QL.LowerTranslatedPoint
  have hLj : L + 1 < j := by omega
  rw [orbitPoint_eq_one_add_smul_lowerBlock₂, rowUnipotent_eq_one_add_smul_stepPartialRowMatrix Q hLr hrj]
  rw [act_lowshift Q _ _ ?_ ?_ ?_ ?_]
  · rw [conjMatrix_smul₄, conj_stepPartialRowMatrix, map_neg, sig_delta, neg_neg]
    rw [smul_add, show (2 * Q.δv) • StepPartialRowMatrix Q n j L y = Q.δv • StepPartialRowMatrix Q n j L y + Q.δv • StepPartialRowMatrix Q n j L y by
      rw [two_mul, add_smul]]
    rw [neg_smul, sub_neg_eq_add, add_assoc]
  · rw [Matrix.smul_mul, Matrix.mul_smul, stepPartialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, stepPartialRowMatrix_mul_lowerBlock Q hLr, smul_zero, smul_zero]
  · rw [conjMatrix_smul₄, conj_stepPartialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, lowerBlock_mul_stepPartialRowMatrix Q hrj, smul_zero, smul_zero]
  · rw [conjMatrix_smul₄, conj_stepPartialRowMatrix, Matrix.smul_mul, Matrix.mul_smul, stepPartialRowMatrix_mul_self Q hLj, smul_zero, smul_zero]

theorem stab_gen (E F0 W : Matrix (Fin n) (Fin n) Q.x.K) (hEb : Q.entrywiseConjugate E = E) (hEE : E * E = 0)
    (hFb : Q.entrywiseConjugate F0 = F0) (hEF : E * F0 = 0) (hFE : F0 * E = 0) (hFF : F0 * F0 = 0) :
    Q.act (1 + (2 * Q.δv) • E) ((1 + F0) * W) = Q.act (1 + (2 * Q.δv) • E) W := by
  have hk : (1 + F0) + Q.δv • (E * (1 + F0) - (1 + F0) * E) = 1 + F0 := by
    rw [Matrix.mul_add, Matrix.add_mul, hEF, hFE, Matrix.mul_one, Matrix.one_mul]; simp
  have hu : IsUnit ((1 + F0) + Q.δv • (E * (1 + F0) - (1 + F0) * E)).det := by
    rw [hk]
    refine Matrix.isUnit_det_of_right_inverse (B := 1 - F0) ?_
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hFF]; abel
  have hbar : Q.entrywiseConjugate (1 + F0) = 1 + F0 := by rw [conjMatrix_add₄, conjMatrix_one₆, hFb]
  have hfix := act_fix Q (1 + F0) E hbar hEb hEE hu
  rw [hk] at hfix
  rw [← act_act, hfix]

end
end ArtinGaloisProofs.PointwiseOrbitStep
