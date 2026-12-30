import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.ElementaryShear
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

theorem iwasawa_correction_block_identity {n : ℕ} (Zc Lw Yp Zz N E : Matrix (Fin n) (Fin n) Q.x.K) (d : Q.x.K)
    (hZcL : Zc * Lw = 0) (hZcZz : Zc * Zz = 0) (hZcZc : Zc * Zc = 0) (hYpZz : Yp * Zz = 0) (hYpZc : Yp * Zc = 0)
    (hNN : N * N = 0) (hNL : N * Lw = 0) (hEN : E * N = 0) (hEL : E * Lw = 0) (hEYp : E * Yp = 0) :
    (1 + Zc) * ((1 + Lw + Yp) * (1 + Zz)) =
      (1 + N - d • (N * E)) * ((Lw + d • (N * E) + (1 - N) * (1 - Lw * Zc) * (1 + Yp)) * (1 + Zz + Zc * (1 + Yp))) := by
  have h1 : (1 + N - d • (N * E)) * (Lw + d • (N * E) + (1 - N) * (1 - Lw * Zc) * (1 + Yp)) =
      Lw + (1 + Yp) - Lw * Zc * (1 + Yp) := by
    have hS1 : (1 + N - d • (N * E)) * (1 - N) = 1 - d • (N * E) := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hNN,
        Matrix.smul_mul, Matrix.mul_assoc, hEN, Matrix.mul_zero, smul_zero]
      abel
    have hENE : E * (N * E) = 0 := by rw [← Matrix.mul_assoc, hEN, Matrix.zero_mul]
    have hS2 : (1 + N - d • (N * E)) * (Lw + d • (N * E)) = Lw + d • (N * E) := by
      simp only [hENE, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, hNL, hEL, hEN, ← Matrix.mul_assoc N N, hNN, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
      abel
    have hS3 : (1 - d • (N * E)) * (1 - Lw * Zc) * (1 + Yp) = (1 + Yp) - Lw * Zc * (1 + Yp) - d • (N * E) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E Lw, hEL, hEYp, Matrix.zero_mul, Matrix.mul_zero,
        smul_zero]
      abel
    rw [Matrix.mul_add, hS2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS1, hS3]
    abel
  rw [← Matrix.mul_assoc (1 + N - d • (N * E)), h1]
  have hZLZ : Zc * (Lw * Zz) = 0 := by rw [← Matrix.mul_assoc, hZcL, Matrix.zero_mul]
  simp only [hZLZ, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, hZcL, hZcZz, hYpZz, hYpZc, Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc Zc Zc, hZcZc,
    ← Matrix.mul_assoc Zc Yp, ← Matrix.mul_assoc Yp Zc]
  abel

theorem stab_N {n : ℕ} (E N W : Matrix (Fin n) (Fin n) Q.x.K) (hEb : Q.entrywiseConjugate E = E) (hEE : E * E = 0)
    (hNb : Q.entrywiseConjugate N = N) (hEN : E * N = 0) (hNN : N * N = 0) :
    Q.act (1 + (2 * Q.δv) • E) ((1 + N - Q.δv • (N * E)) * W) = Q.act (1 + (2 * Q.δv) • E) W := by
  have hk : (1 + N) + Q.δv • (E * (1 + N) - (1 + N) * E) = 1 + N - Q.δv • (N * E) := by
    rw [Matrix.mul_add, Matrix.add_mul, hEN, Matrix.mul_one, Matrix.one_mul, add_zero, sub_add_eq_sub_sub, sub_self,
      zero_sub, smul_neg, ← sub_eq_add_neg]
  have hu : IsUnit ((1 + N) + Q.δv • (E * (1 + N) - (1 + N) * E)).det := by
    rw [hk]
    refine Matrix.isUnit_det_of_right_inverse (B := (1 + Q.δv • (N * E)) * (1 - N)) ?_
    have e1 : (1 + N - Q.δv • (N * E)) = (1 + N) * (1 - Q.δv • (N * E)) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hNN,
        Matrix.zero_mul, smul_zero, sub_zero]
      abel
    have e2 : (1 - Q.δv • (N * E)) * (1 + Q.δv • (N * E)) = 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, ← Matrix.mul_assoc E N, hEN, Matrix.zero_mul, Matrix.mul_zero, smul_zero, smul_zero,
        add_zero, add_sub_cancel_right]
    have e3 : (1 + N) * (1 - N) = 1 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero, sub_add_cancel]
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q.δv • (N * E)), e2, Matrix.one_mul, e3]
  have hbar : Q.entrywiseConjugate (1 + N) = 1 + N := by rw [barM_add, barM_one, hNb]
  have hfix := act_fix Q (1 + N) E hbar hEb hEE hu
  rw [hk] at hfix
  rw [← act_act, hfix]

end ArtinGaloisProofs.LeftColumnCoordinates
