import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.Notation
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

namespace FiniteCoverTheory.Converse
open Entropy Real

variable {s N : ℕ} {α : Type*}

theorem RampLaws.exists_interval {D : ℝ} (p : 0 ≤ D) : ∃ S : Finset ℤ, S.card ≤ 2 * D + 1 ∧ ∀ z : ℤ, |(z : ℝ)| ≤ D → z ∈ S := by
  refine ⟨.Icc (-⌊D⌋₊) ⌊D⌋₊, ?_, fun z l => ?_⟩
  · rw [show (Finset.Icc (-⌊D⌋₊ : ℤ) ⌊D⌋₊).card = 2 * ⌊D⌋₊ + 1 by rw [Int.card_Icc]; omega]
    push_cast; grw [Nat.floor_le p]
  · rw [Finset.mem_Icc, ← abs_le, Int.natCast_floor_eq_floor p, Int.le_floor]; simpa

theorem RampLaws.lead_cast (h : ℕ) (z : ℤ) : lead h (z : ZMod (2 ^ N)) = (⌊(z / 2 ^ (N - h) : ℝ)⌋ % 2 ^ (N - (N - h))).toNat := by
  obtain ⟨q, e⟩ := (ZMod.intCast_eq_iff _ z (z : ZMod (2 ^ N))).1 rfl
  have l := (z : ZMod (2 ^ N)).val_lt
  have F := Int.floor_div_natCast (z : ℝ) (2 ^ (N - h))
  push_cast at F e
  rw [lead, F, Int.floor_intCast]; generalize (z : ZMod (2 ^ N)).val = x at e l
  rw [← pow_mul_pow_sub 2 (N.sub_le h)] at e l
  rw [e, mul_assoc, Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]
  norm_cast; rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul l)]

open RampLaws in
theorem LiesAlong.given_le {k : Point s N → α} {a e₂ : Fin s → ℤ_[2]} {b e : Fin s → ℝ} {Λ A : ℝ} {g h : ℕ} {f : ℤ}
    (along : LiesAlong k e₂ e Λ) (int : g * (a ⬝ᵥ e₂) = f) (one : 1 ≤ A) (wraps : (Λ + 1) * ‖e‖ ≤ A * 2 ^ N)
    (drift : Λ * |f - g * (b ⬝ᵥ e)| + g * (‖b‖ * (1 + ‖e‖) + 1) ≤ A * 2 ^ (N - h)) :
    given (fun v => lead h ((g : ZMod (2 ^ N)) * number a b v)) k ≤ (s + 1) * (logb 2 A + 5) := by
  classical
  obtain ⟨W, cW, mW⟩ := exists_interval (D := 6 * A) (by positivity)
  obtain ⟨D, cD, mD⟩ := exists_interval (D := (4 * s + 1) * A + 1) (by positivity)
  refine (given_le_of_choices (N := (A * 2 ^ 5) ^ (s + 1)) (one_le_pow₀ (by linarith)) fun x => ?_).trans_eq (by
    rw [logb_pow, logb_mul (by positivity) (by simp), logb_pow]; simp)
  obtain ⟨X, hX⟩ := ZMod.intCast_surjective ((g : ZMod (2 ^ N)) * number a b x)
  let centre (w : Fin s → ℤ) : ℝ := X - g * ∑ j, b j * (w j * 2 ^ N)
  refine ⟨.image₂ (fun w d => ((⌊centre w / 2 ^ (N - h)⌋ + d) % 2 ^ (N - (N - h))).toNat) (Fintype.piFinset fun _ => W) D, ?_, fun y q => ?_⟩
  · have : (s + 1 : ℝ) ≤ 2 ^ s := mod_cast Nat.lt_two_pow_self
    grw [Finset.card_image₂_le, Fintype.card_piFinset_const]; push_cast
    calc _ ≤ (A * 16) ^ s * (2 ^ s * (A * 2 ^ 5)) := by gcongr <;> nlinarith [s.cast_nonneg (α := ℝ)]
      _ = _ := by rw [← mul_assoc, ← mul_pow, pow_succ _ s]; congr 2; ring
  obtain ⟨l, L, H⟩ := along y x q
  choose adic w near using H
  let Z : ℤ := X + l * f - g * (⌊∑ j, b j * (y.2 j).val⌋ - ⌊∑ j, b j * (x.2 j).val⌋)
  have hZ : g * number a b y = Z := by
    have i := congrArg (PadicInt.toZModPow N) int
    simp only [dotProduct, map_mul, map_sum, map_natCast, map_intCast] at i
    simp only [sub_eq_iff_eq_add] at adic
    simp only [Z, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hX, number, ← i, adic, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ (l : ZMod (2 ^ N)), ← Finset.mul_sum]
    ring
  have close : |Z - centre w| ≤ (4 * s + 1) * (A * 2 ^ (N - h)) := by
    have : Z - centre w = l * (f - g * (b ⬝ᵥ e)) + g * (Int.fract (∑ j, b j * (y.2 j).val) - Int.fract (∑ j, b j * (x.2 j).val) -
        ∑ j, b j * ((y.2 j).val - (x.2 j).val - l * e j - w j * 2 ^ N)) := by
      simp only [Z, centre, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.fract, dotProduct, mul_sub (b _),
        Finset.sum_sub_distrib, mul_left_comm (b _) (l : ℝ), ← Finset.mul_sum]
      ring
    have F (u v : ℝ) : |Int.fract u - Int.fract v| ≤ 1 :=
      abs_sub_le_of_nonneg_of_le (Int.fract_nonneg u) (Int.fract_lt_one u).le (Int.fract_nonneg v) (Int.fract_lt_one v).le
    have S : |∑ j, b j * ((y.2 j).val - (x.2 j).val - l * e j - w j * 2 ^ N)| ≤ ∑ _ : Fin s, ‖b‖ * (4 + ‖e‖) := by
      grw [Finset.abs_sum_le_sum_abs]; gcongr with j; rw [abs_mul]; gcongr; exacts [norm_le_pi_norm b j, near j]
    have := (abs_nonneg _).trans L
    grw [‹Z - centre w = _›, abs_add_le, abs_mul, abs_mul, Nat.abs_cast, abs_sub _ (∑ j, b j * _), F, S, L, ← drift]
    have : 0 ≤ s * (4 * Λ * |f - g * (b ⬝ᵥ e)| + g * (3 * ‖b‖ * ‖e‖ + 4)) + g * ‖b‖ * (1 + ‖e‖) := by positivity
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith
  refine Finset.mem_image₂.2 ⟨w, Fintype.mem_piFinset.2 fun j => mW _ ?_, ⌊(Z / 2 ^ (N - h) : ℝ)⌋ - ⌊centre w / 2 ^ (N - h)⌋, mD _ ?_, by
    rw [hZ, lead_cast, add_sub_cancel]⟩
  · have V (u : ZMod (2 ^ N)) : 0 ≤ (u.val : ℝ) ∧ (u.val : ℝ) < 2 ^ N := ⟨by positivity, mod_cast u.val_lt⟩
    have E : |l * e j| ≤ Λ * ‖e‖ := abs_mul (l : ℝ) _ ▸ mul_le_mul L (norm_le_pi_norm e j) (abs_nonneg _) ((abs_nonneg _).trans L)
    have o : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
    have n := near j
    rw [abs_le] at E n ⊢
    constructor <;> refine le_of_mul_le_mul_right ?_ (one_pos.trans_le o) <;>
      linarith [V (x.2 j), V (y.2 j), le_mul_of_one_le_left (zero_le_one.trans o) one]
  · rw [← mul_assoc, ← div_le_iff₀ (by positivity), ← abs_of_pos (a := (2 : ℝ) ^ (N - h)) (by positivity), ← abs_div, sub_div] at close
    generalize (Z / 2 ^ (N - h) : ℝ) = u, centre w / 2 ^ (N - h) = v at close
    rw [abs_le] at close ⊢; push_cast
    constructor <;> linarith [Int.floor_le u, Int.floor_le v, Int.lt_floor_add_one u, Int.lt_floor_add_one v]

end FiniteCoverTheory.Converse
