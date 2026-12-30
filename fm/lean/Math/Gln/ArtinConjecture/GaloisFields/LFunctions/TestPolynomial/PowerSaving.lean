import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.ExponentInequality
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12

theorem final_bound (r : ℕ) (s : ℝ) (hs : 1 ≤ s) (N : ℝ) (X Y : ℝ) (hX : X = s ^ N)
    (hY : Y = X ^ ((r : ℝ) + 6 / 5)) (b Cs O M D0 : ℝ) (hD0 : 0 ≤ D0)
    (hE : N * (r + 11 / 5) * O + M * (N * (r + 6 / 5) - b) + 2 * N * (r + 1) ≤ -1) (nr : ℝ) (hnr0 : 0 ≤ nr)
    (hnr : nr ≤ D0 * s ^ (N * (2 * (r + 1)))) :
    Cs * (X * (3 * Y)) ^ O * (3 * Y * s ^ (-b)) ^ M * nr ≤ |Cs| * 3 ^ O * 3 ^ M * D0 * s ^ (-1 : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hY' : Y = s ^ (N * (r + 6 / 5)) := by rw [hY, hX, ← Real.rpow_mul hs0.le]
  have h1 : X * (3 * Y) = 3 * s ^ (N * (r + 11 / 5)) := by
    rw [hX, hY', mul_left_comm, ← Real.rpow_add hs0]; ring_nf
  have h2 : 3 * Y * s ^ (-b) = 3 * s ^ (N * (r + 6 / 5) - b) := by
    rw [hY', mul_assoc, ← Real.rpow_add hs0]; ring_nf
  rw [h1, h2, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le]
  set A := (3 : ℝ) ^ O * s ^ (N * (r + 11 / 5) * O) with hAdef
  set B := (3 : ℝ) ^ M * s ^ ((N * (r + 6 / 5) - b) * M) with hBdef
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  calc Cs * A * B * nr ≤ |Cs| * A * B * nr := by
        have h := le_abs_self Cs
        have : 0 ≤ A * B * nr := by positivity
        calc Cs * A * B * nr = Cs * (A * B * nr) := by ring
          _ ≤ |Cs| * (A * B * nr) := mul_le_mul_of_nonneg_right h this
          _ = |Cs| * A * B * nr := by ring
    _ ≤ |Cs| * A * B * (D0 * s ^ (N * (2 * (r + 1)))) := mul_le_mul_of_nonneg_left hnr (by positivity)
    _ = |Cs| * 3 ^ O * 3 ^ M * D0 *
          s ^ (N * (r + 11 / 5) * O + (N * (r + 6 / 5) - b) * M + N * (2 * (r + 1))) := by
        rw [Real.rpow_add hs0, Real.rpow_add hs0]; ring
    _ ≤ |Cs| * 3 ^ O * 3 ^ M * D0 * s ^ (-1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) (by positivity)

end ArtinGaloisProofs.a12_s12
