import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_l4n

theorem final_alg (T Xv N KP CS Cy Lv Op OP OPp p r R M CP e a q0 : ℝ)
    (hT : 1 ≤ T) (hX : Xv = T ^ N) (hN : 0 ≤ N) (hCy : 1 ≤ Cy) (hLv0 : 0 ≤ Lv) (hLv : Lv ≤ Cy * Xv ^ Op)
    (hOp : 0 ≤ Op) (hOPp : OP ≤ OPp) (hOPp0 : 0 ≤ OPp) (hp : 0 ≤ p) (hr : 0 ≤ r) (hrR : r ≤ R) (hM : 0 ≤ M)
    (he : e = r * (N - r)) (hrN : r ≤ N) (ha : a = M / 2 - OPp) (hq0 : q0 = (Cy * T ^ (-e))⁻¹) :
    max KP 0 * T ^ (CP * M) * Xv ^ OP * Cy ^ OPp * T ^ (-e * (M / 2)) *
        (2 * (max CS 0 * Lv ^ p * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a))) ≤
      (2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ a * Cy ^ OPp * Cy ^ p) *
        Xv ^ (OPp + Op * p + R * p + R * OPp - r * M) * T ^ ((CP + R ^ 2) * M) := by
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  set L := Real.log T
  have ex : ∀ x : ℝ, T ^ x = Real.exp (L * x) := fun x => by rw [Real.rpow_def_of_pos hT0]
  have exX : ∀ x : ℝ, Xv ^ x = Real.exp (L * (N * x)) := fun x => by
    rw [hX, ← Real.rpow_mul hT0.le, ex]
  have hCy0 : 0 < Cy := by linarith
  have he0 : 0 ≤ e := by rw [he]; exact mul_nonneg hr (by linarith)
  have heN : e ≤ R * N := by rw [he]; nlinarith
  have hq0' : q0 = Real.exp (L * e) / Cy := by
    rw [hq0, ex, mul_inv, ← Real.exp_neg, div_eq_inv_mul]; congr 2; ring
  have hqZeroPos : 0 < q0 := by rw [hq0']; positivity
  have b1 : Lv ^ p ≤ Cy ^ p * Real.exp (L * (N * (Op * p))) := by
    calc Lv ^ p ≤ (Cy * Xv ^ Op) ^ p := Real.rpow_le_rpow hLv0 hLv hp
      _ = Cy ^ p * (Xv ^ Op) ^ p := Real.mul_rpow hCy0.le (by rw [exX]; positivity)
      _ = Cy ^ p * Real.exp (L * (N * (Op * p))) := by
        rw [exX, ← Real.exp_mul]; ring_nf
  have b2 : max 1 q0 ^ p ≤ Real.exp (L * (e * p)) := by
    have h1 : max 1 q0 ≤ Real.exp (L * e) := by
      refine max_le ?_ ?_
      · exact Real.one_le_exp (mul_nonneg hL he0)
      · rw [hq0']; exact div_le_self (by positivity) hCy
    calc max 1 q0 ^ p ≤ Real.exp (L * e) ^ p :=
          Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) h1 hp
      _ = _ := by rw [← Real.exp_mul]; ring_nf
  have b3 : q0 ^ (-a) = Cy ^ a * Real.exp (L * (-e * a)) := by
    rw [hq0', Real.div_rpow (by positivity) hCy0.le, ← Real.exp_mul, Real.rpow_neg hCy0.le, div_inv_eq_mul]
    ring_nf
  have b4 : Xv ^ OP ≤ Xv ^ OPp := by
    rw [exX, exX]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOPp hN) hL)
  have pK : 0 ≤ max KP 0 := le_max_right _ _
  have pC : 0 ≤ max CS 0 := le_max_right _ _
  have p2 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
  have pCy1 : 0 ≤ Cy ^ OPp := Real.rpow_nonneg hCy0.le _
  have pCya : 0 ≤ Cy ^ a := Real.rpow_nonneg hCy0.le _
  have pCyp : 0 ≤ Cy ^ p := Real.rpow_nonneg hCy0.le _
  have pLv : 0 ≤ Lv ^ p := Real.rpow_nonneg hLv0 _
  have pm : 0 ≤ max 1 q0 ^ p := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have pq : 0 ≤ q0 ^ (-a) := Real.rpow_nonneg hqZeroPos.le _
  have pX : 0 ≤ Xv ^ OP := by rw [exX]; positivity
  calc max KP 0 * T ^ (CP * M) * Xv ^ OP * Cy ^ OPp * T ^ (-e * (M / 2)) *
        (2 * (max CS 0 * Lv ^ p * 2 ^ p * max 1 q0 ^ p * q0 ^ (-a)))
      = (2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ OPp) *
          (Lv ^ p * max 1 q0 ^ p * q0 ^ (-a) * Xv ^ OP * (T ^ (CP * M) * T ^ (-e * (M / 2)))) := by ring
    _ ≤ (2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ OPp) *
          ((Cy ^ p * Real.exp (L * (N * (Op * p)))) * Real.exp (L * (e * p)) * q0 ^ (-a) * Xv ^ OPp *
            (T ^ (CP * M) * T ^ (-e * (M / 2)))) := by
        gcongr
    _ = (2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ a * Cy ^ OPp * Cy ^ p) *
          Real.exp (L * (N * (Op * p) + e * p + -e * a + N * OPp + CP * M + -e * (M / 2))) := by
        rw [b3, exX, ex, ex]
        simp only [mul_add, Real.exp_add]
        ring
    _ ≤ (2 * max KP 0 * max CS 0 * 2 ^ p * Cy ^ a * Cy ^ OPp * Cy ^ p) *
          Real.exp (L * (N * (OPp + Op * p + R * p + R * OPp - r * M) + (CP + R ^ 2) * M)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL)) (by positivity)
        rw [ha, he]
        have h1 : r * (N - r) * p ≤ R * N * p := by rw [← he]; exact mul_le_mul_of_nonneg_right heN hp
        have h2 : r * (N - r) * OPp ≤ R * N * OPp := by rw [← he]; exact mul_le_mul_of_nonneg_right heN hOPp0
        have h3 : r ^ 2 * M ≤ R ^ 2 * M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrR 2) hM
        nlinarith
    _ = _ := by
        rw [exX, ex, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
        congr 2; ring

end ArtinGaloisProofs.a12_l4n
