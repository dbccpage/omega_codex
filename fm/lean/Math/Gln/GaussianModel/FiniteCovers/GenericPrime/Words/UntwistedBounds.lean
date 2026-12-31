import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.TwistedWordShifts
import Gln.GaussianModel.FiniteCovers.IsolatedValues.TranslateSpace

noncomputable section
namespace FiniteCoverTheory.Generic.WordFamilyBounds
open GaussianFoundations Entropy Isolation Isolation.Basics Real Set Matrix
variable {Z : Flow} (F : Coef Z) {n t m : ℕ} {y z : Z}

theorem gap_plain (near : F.Near n y z) (s : Sized n (F.form z)) (s' : Sized n (F.form y)) (big : 6 ≤ n) (dim : F.D * F.D * ‖F.ev‖ ≤ n) (p : 0 < m)
    (l : (2 ^ t : ℕ) * m ≤ (2 : ℝ) ^ (n / 4 : ℝ)) : Entropy.gap (markVar (n := n) t m (F.form z)) (markVar t 1 (F.form y)) ≤ 2 * logb 2 m + 49 := by
  have short := (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 p)).trans l
  have close (x : Box F.D n) : |(F.form z - F.form y) ⬝ᵥ x.vec| ≤ ((2 ^ t : ℕ) : ℝ)⁻¹ := by
    have a (j) : |(F.form z - F.form y) j| ≤ F.D * (‖F.ev‖ * (2 ^ (15 * n))⁻¹) := by
      rw [Coef.form, Coef.form, ← vecMul_sub]
      exact abs_dot_le (norm_le_pi_norm F.ev) fun i => (abs_sub_comm ..).trans_le (near i j).2
    have b (j) : |x.vec j| ≤ 2 ^ n := by
      grw [Box.vec, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), ZMod.val_le, ← mul_pow]; norm_num
    have c : (2 : ℝ) ^ (n / 4 : ℝ) ≤ 2 ^ n := (rpow_le_rpow_of_exponent_le one_le_two (by linarith [n.cast_nonneg (α := ℝ)])).trans (rpow_natCast ..).le
    grw [abs_dot_le a b, short, c, ← mul_assoc, ← mul_assoc, ← mul_assoc, dim, show (n : ℝ) ≤ 2 ^ n from mod_cast n.lt_two_pow_self.le, pow_mul']
    field_simp; exact one_le_pow₀ (one_le_pow₀ one_le_two)
  have a := Slight.given_digit (d := 1) (X := fun x : Box F.D n => F.form z ⬝ᵥ x.vec) (Y := fun x => F.form y ⬝ᵥ x.vec) (δ := ((2 ^ t : ℕ) : ℝ)⁻¹)
    (.of_near fun x => ⟨0, by simpa using close x⟩) (2 ^ t) (2 ^ t)
  rw [mul_add (Nat.cast _), mul_inv_cancel₀ (by positivity), mul_div_cancel₀ _ (by positivity)] at a
  have b := (given_triangle ..).trans (add_le_add (given_digit_mul (2 ^ t) p _) a)
  have c := (ent_digit s' big (B := 2 ^ t) one_pos (by simpa using short)).2
  simp only [markVar_eq, Nat.cast_one, one_mul] at b c ⊢
  rw [Entropy.gap, add_comm, given_swap]
  linarith [(ent_digit s big p l).1]

end FiniteCoverTheory.Generic.WordFamilyBounds
