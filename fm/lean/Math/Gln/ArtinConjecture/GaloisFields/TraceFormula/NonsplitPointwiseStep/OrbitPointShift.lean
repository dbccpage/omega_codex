import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem act_lowshift {n : ℕ} (M L : Matrix (Fin n) (Fin n) Q.x.K) (hLL : L * L = 0) (hLM : L * M = 0)
    (hML : M * Q.entrywiseConjugate L = 0) (hLb : L * Q.entrywiseConjugate L = 0) :
    Q.act (1 + M) (1 + L) = 1 + M + (Q.entrywiseConjugate L - L) := by
  unfold QL.act
  have hinv : (1 + L)⁻¹ = 1 - L := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hLL]; abel
  rw [hinv, conjMatrix_add₄, conjMatrix_one₆]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hLM, hML, hLb,
    Matrix.zero_mul]
  abel

def StepShiftedMatrixUnit (n j L : ℕ) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c => if i.val + 1 = j ∧ c.val + 1 = L then 1 else 0

theorem conj_stepShiftedMatrixUnit (n j L : ℕ) : Q.entrywiseConjugate (StepShiftedMatrixUnit Q n j L) = StepShiftedMatrixUnit Q n j L := by
  refine Matrix.ext fun a b => ?_
  simp only [QL.entrywiseConjugate, Matrix.map_apply, StepShiftedMatrixUnit, of_apply]
  split_ifs <;> simp

section
variable {n r j L : ℕ}

theorem rowUnipotent_eq_one_add_smul_stepShiftedMatrixUnit (hL : 0 < L) (hlr : L < r) (hrj : r < j) :
    Q.nRow n r j (-(Q.δv • zc Q r L (eL Q L hL))) = 1 + (-Q.δv) • StepShiftedMatrixUnit Q n j L := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nRow, zc, eL, StepShiftedMatrixUnit, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp

theorem lowerBlock_shift (hl : j + r = n + L) (hL : 0 < L) (h2r : 2 * r ≤ n) (hjn : j < n) :
    LowerBlock Q n r (Q.eJ n r (j - 1)) = LowerBlock Q n r (Q.eJ n r j) + StepShiftedMatrixUnit Q n j L := by
  refine Matrix.ext fun i c => ?_
  simp only [LowerBlock, QL.eJ, StepShiftedMatrixUnit, of_apply, Matrix.add_apply]
  split_ifs <;> first | (exfalso; omega) | simp

theorem act_orbitPoint_rowUnipotent_eq_orbitPoint_pred (hl : j + r = n + L) (hL : 0 < L) (h2r : 2 * r ≤ n) (hjn : j < n) (hlr : L < r) (hrj : r < j) :
    Q.act (Q.sX n r (Q.eJ n r j)) (Q.nRow n r j (-(Q.δv • zc Q r L (eL Q L hL)))) = Q.sX n r (Q.eJ n r (j - 1)) := by
  have hEE : StepShiftedMatrixUnit Q n j L * StepShiftedMatrixUnit Q n j L = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [StepShiftedMatrixUnit, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  have hEpE : StepShiftedMatrixUnit Q n j L * LowerBlock Q n r (Q.eJ n r j) = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [StepShiftedMatrixUnit, LowerBlock, QL.eJ, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  have hEEp : LowerBlock Q n r (Q.eJ n r j) * StepShiftedMatrixUnit Q n j L = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [StepShiftedMatrixUnit, LowerBlock, QL.eJ, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  have hb : Q.entrywiseConjugate ((-Q.δv) • StepShiftedMatrixUnit Q n j L) = Q.δv • StepShiftedMatrixUnit Q n j L := by
    rw [conjMatrix_smul₄, conj_stepShiftedMatrixUnit, map_neg, sig_delta, neg_neg]
  rw [orbitPoint_eq_one_add_smul_lowerBlock₂, orbitPoint_eq_one_add_smul_lowerBlock₂, rowUnipotent_eq_one_add_smul_stepShiftedMatrixUnit Q hL hlr hrj, act_lowshift, hb, lowerBlock_shift Q hl hL h2r hjn]
  · module
  · rw [Matrix.smul_mul, Matrix.mul_smul, hEE, smul_zero, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hEpE, smul_zero, smul_zero]
  · rw [hb, Matrix.smul_mul, Matrix.mul_smul, hEEp, smul_zero, smul_zero]
  · rw [hb, Matrix.smul_mul, Matrix.mul_smul, hEE, smul_zero, smul_zero]

end

end ArtinGaloisProofs.PointwiseOrbitStep
