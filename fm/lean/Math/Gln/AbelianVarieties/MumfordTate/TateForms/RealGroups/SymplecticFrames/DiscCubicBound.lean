import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.Logarithm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

theorem disc_expansion_algebraic_identity {n : ℕ} (u K P A Z : Mat ℝ n) (hu : u * K = K * u)
    (hA : A = (1 / 2 : ℝ) • (P * K - K * P)) (hZ : Z = u * P + u * u * A) :
    (1 + u * (K - P) + (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P)))) *
        (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) -
      (1 + u * (K + P) + (1 / 2 : ℝ) • (u * u * ((K + P) * (K + P)))) =
    (2 : ℝ) • (u * P * (u * u * A) + u * u * A * (u * P) + u * u * A * (u * u * A)) +
      (2 : ℝ) • (u * (K - P) * (u * u * A)) + (2 : ℝ) • (u * (K - P) * (Z * Z)) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * Z) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * (Z * Z)) := by
  have key : ∀ A' Z' : Mat ℝ n, A' = (1 / 2 : ℝ) • (P * K - K * P) → Z' = u * P + u * u * A' →
      (1 + u * (K - P) + (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P)))) *
        (1 + (2 : ℝ) • Z' + (2 : ℝ) • (Z' * Z')) -
      (1 + u * (K + P) + (1 / 2 : ℝ) • (u * u * ((K + P) * (K + P)))) -
      ((2 : ℝ) • (u * P * (u * u * A') + u * u * A' * (u * P) + u * u * A' * (u * u * A')) +
      (2 : ℝ) • (u * (K - P) * (u * u * A')) + (2 : ℝ) • (u * (K - P) * (Z' * Z')) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * Z') +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * (Z' * Z'))) =
      (2 : ℝ) • (u * (K * u - u * K) * P) := by
    intro A' Z' hA' hZ'
    subst hA' hZ'
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul, mul_assoc, one_mul, mul_one]
    module
  have h := key A Z hA hZ
  rw [hu, sub_self, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_eq_zero] at h
  exact h

theorem entryNorm_mul_le_of_le {n : ℕ} {X Y : Mat ℝ n} {a b : ℝ} (hX : nm X ≤ a) (hY : nm Y ≤ b) :
    nm (X * Y) ≤ a * b :=
  (matrixNorm_mul_le₄ X Y).trans (mul_le_mul hX hY (matrixNorm_nonneg₅ _) ((matrixNorm_nonneg₅ _).trans hX))

theorem entryNorm_add_le_of_le {n : ℕ} {X Y : Mat ℝ n} {a b : ℝ} (hX : nm X ≤ a) (hY : nm Y ≤ b) :
    nm (X + Y) ≤ a + b := (nm_add X Y).trans (add_le_add hX hY)

theorem entryNorm_sub_le_of_le {n : ℕ} {X Y : Mat ℝ n} {a b : ℝ} (hX : nm X ≤ a) (hY : nm Y ≤ b) :
    nm (X - Y) ≤ a + b := (matrixNorm_sub_le X Y).trans (add_le_add hX hY)

theorem entryNorm_smul_le_of_le {n : ℕ} {X : Mat ℝ n} (r : ℝ) {a : ℝ} (hX : nm X ≤ a) :
    nm (r • X) ≤ |r| * a :=
  (nm_smul r X).trans (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg r))

theorem entryNorm_neg_realMatrix {n : ℕ} (X : Mat ℝ n) : nm (-X) = nm X := by
  simp only [nm, Matrix.neg_apply, norm_neg]

set_option maxHeartbeats 4000000 in
theorem norm_sub_quadratic_le_cubic {n : ℕ} (c t : ℝ) (hc : 1 ≤ c) (ht : 0 ≤ t) (hct : c * t ≤ 1 / 10)
    (u K P A Z Er Eb Q : Mat ℝ n) (hu : u * K = K * u) (hnu : nm u ≤ c * t) (hK : nm K ≤ 1)
    (hP : nm P ≤ 1) (hA : A = (1 / 2 : ℝ) • (P * K - K * P)) (hZ : Z = u * P + u * u * A)
    (hEr : nm Er ≤ c * t ^ 3) (hEb : nm Eb ≤ c * t ^ 3)
    (hQ : (1 + u * (K - P) + (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) + Eb) * Q =
      1 + u * (K + P) + (1 / 2 : ℝ) • (u * u * ((K + P) * (K + P))) + Er) :
    nm (Q - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤
      2 * (50 * c ^ 3 + c * (nm (1 : Mat ℝ n) + 14)) * t ^ 3 := by
  have halg := disc_expansion_algebraic_identity u K P A Z hu hA hZ
  have hs0 : 0 ≤ c * t := mul_nonneg (by linarith) ht
  have ht1 : t ≤ 1 := by nlinarith
  have hm0 : 0 ≤ nm (1 : Mat ℝ n) := matrixNorm_nonneg₅ _
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have hA1 : nm A ≤ 1 := by
    rw [hA]
    have h2 := entryNorm_smul_le_of_le (1 / 2 : ℝ)
      (entryNorm_sub_le_of_le (entryNorm_mul_le_of_le hP hK) (entryNorm_mul_le_of_le hK hP))
    rw [habs] at h2
    linarith
  have hZ1 : nm (u * P) ≤ (c * t) * 1 := entryNorm_mul_le_of_le hnu hP
  have hZ2 : nm (u * u * A) ≤ (c * t) * (c * t) * 1 :=
    entryNorm_mul_le_of_le (entryNorm_mul_le_of_le hnu hnu) hA1
  have hZn : nm Z ≤ 2 * (c * t) := by
    rw [hZ]; refine (entryNorm_add_le_of_le hZ1 hZ2).trans ?_; nlinarith
  have hZZ : nm (Z * Z) ≤ 2 * (c * t) * (2 * (c * t)) := entryNorm_mul_le_of_le hZn hZn
  have hKP : nm (K - P) ≤ 1 + 1 := entryNorm_sub_le_of_le hK hP
  have hL : nm (u * (K - P)) ≤ (c * t) * (1 + 1) := entryNorm_mul_le_of_le hnu hKP
  have hM : nm ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P)))) ≤
      |(1 / 2 : ℝ)| * ((c * t) * (c * t) * ((1 + 1) * (1 + 1))) :=
    entryNorm_smul_le_of_le _ (entryNorm_mul_le_of_le (entryNorm_mul_le_of_le hnu hnu) (entryNorm_mul_le_of_le hKP hKP))
  rw [habs] at hM
  have h43 : (c * t) ^ 4 ≤ (c * t) ^ 3 := pow_le_pow_of_le_one hs0 (by linarith) (by norm_num)
  have hH : nm ((2 : ℝ) • (u * P * (u * u * A) + u * u * A * (u * P) + u * u * A * (u * u * A)) +
      (2 : ℝ) • (u * (K - P) * (u * u * A)) + (2 : ℝ) • (u * (K - P) * (Z * Z)) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * Z) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * (Z * Z))) ≤ 50 * (c * t) ^ 3 := by
    have e1 := entryNorm_smul_le_of_le (2 : ℝ) (entryNorm_add_le_of_le (entryNorm_add_le_of_le
      (entryNorm_mul_le_of_le hZ1 hZ2) (entryNorm_mul_le_of_le hZ2 hZ1)) (entryNorm_mul_le_of_le hZ2 hZ2))
    have e2 := entryNorm_smul_le_of_le (2 : ℝ) (entryNorm_mul_le_of_le hL hZ2)
    have e3 := entryNorm_smul_le_of_le (2 : ℝ) (entryNorm_mul_le_of_le hL hZZ)
    have e4 := entryNorm_smul_le_of_le (2 : ℝ) (entryNorm_mul_le_of_le hM hZn)
    have e5 := entryNorm_smul_le_of_le (2 : ℝ) (entryNorm_mul_le_of_le hM hZZ)
    rw [habs2] at e1 e2 e3 e4 e5
    refine (entryNorm_add_le_of_le (entryNorm_add_le_of_le (entryNorm_add_le_of_le (entryNorm_add_le_of_le e1 e2) e3) e4)
      e5).trans ?_
    nlinarith [pow_nonneg hs0 3]
  have hW : nm (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) ≤ nm (1 : Mat ℝ n) + 13 := by
    have e := entryNorm_add_le_of_le (entryNorm_add_le_of_le (le_refl (nm (1 : Mat ℝ n)))
      (entryNorm_smul_le_of_le (2 : ℝ) hZn)) (entryNorm_smul_le_of_le (2 : ℝ) hZZ)
    rw [habs2] at e
    refine e.trans ?_; nlinarith
  set W := 1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z) with hWdef
  set Rb0 := 1 + u * (K - P) + (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) with hRb0
  set R0 := 1 + u * (K + P) + (1 / 2 : ℝ) • (u * u * ((K + P) * (K + P))) with hR0
  set H := (2 : ℝ) • (u * P * (u * u * A) + u * u * A * (u * P) + u * u * A * (u * u * A)) +
      (2 : ℝ) • (u * (K - P) * (u * u * A)) + (2 : ℝ) • (u * (K - P) * (Z * Z)) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * Z) +
      (2 : ℝ) • ((1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) * (Z * Z)) with hHdef
  have hF : (Rb0 + Eb) * W - (R0 + Er) = H + Eb * W - Er := by
    rw [Matrix.add_mul, ← halg]; abel
  have ht3 : c * t ^ 3 ≤ c * t := by
    have : t ^ 3 ≤ t := by nlinarith [pow_nonneg ht 2]
    nlinarith
  have hFn : nm ((Rb0 + Eb) * W - (R0 + Er)) ≤ 50 * (c * t) ^ 3 + c * t ^ 3 * (nm (1 : Mat ℝ n) + 14) := by
    rw [hF]
    refine (entryNorm_sub_le_of_le (entryNorm_add_le_of_le hH (entryNorm_mul_le_of_le hEb hW)) hEr).trans ?_
    nlinarith [pow_nonneg ht 3]
  have hB : nm (Rb0 + Eb - 1) ≤ 1 / 2 := by
    have : Rb0 + Eb - 1 = u * (K - P) + (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) + Eb := by
      rw [hRb0]; abel
    rw [this]
    refine (entryNorm_add_le_of_le (entryNorm_add_le_of_le hL hM) hEb).trans ?_
    nlinarith
  have h1 : (Rb0 + Eb) * (Q - W) = -((Rb0 + Eb) * W - (R0 + Er)) := by
    rw [Matrix.mul_sub, hQ]; abel
  have h2 : Q - W = -((Rb0 + Eb) * W - (R0 + Er)) - (Rb0 + Eb - 1) * (Q - W) := by
    rw [← h1, Matrix.sub_mul, Matrix.one_mul]; abel
  have hD : nm (Q - W) ≤ nm ((Rb0 + Eb) * W - (R0 + Er)) + 1 / 2 * nm (Q - W) := by
    have e := matrixNorm_sub_le (-((Rb0 + Eb) * W - (R0 + Er))) ((Rb0 + Eb - 1) * (Q - W))
    rw [← h2] at e
    have e' := entryNorm_neg_realMatrix ((Rb0 + Eb) * W - (R0 + Er))
    have e'' := (matrixNorm_mul_le₄ (Rb0 + Eb - 1) (Q - W)).trans
      (mul_le_mul_of_nonneg_right hB (matrixNorm_nonneg₅ (Q - W)))
    linarith
  have hc3 : (c * t) ^ 3 = c ^ 3 * t ^ 3 := mul_pow c t 3
  rw [hc3] at hFn
  nlinarith [matrixNorm_nonneg₅ (Q - W)]

end MumfordTateTateForms
