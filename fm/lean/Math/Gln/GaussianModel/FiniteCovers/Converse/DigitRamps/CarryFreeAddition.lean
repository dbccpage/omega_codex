import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

namespace FiniteCoverTheory.Converse.RampLaws
open Function

def shear (b : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n + 1, y, x => b * shear b f n (y / b) (x / b) + ((x + f (y / b)) % b).toNat

variable {b n r j x x' y y' : ℕ} {f : ℕ → ℤ} {θ : ℝ} (p : 0 < b)
include p

theorem shear_succ : (shear b f (n + 1) y x : ℤ) = b * shear b f n (y / b) (x / b) + (x + f (y / b)) % b := by
  rw [shear, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem shear_div : shear b f (n + 1) y x / b = shear b f n (y / b) (x / b) := by
  have := Int.emod_lt_of_pos (x + f (y / b)) (b := b) (by omega)
  rw [shear, Nat.mul_add_div p, Nat.div_eq_of_lt (a := Int.toNat _) (by omega), add_zero]

theorem shear_lt (l : x < r * b ^ n) : shear b f n y x < r * b ^ n := by
  induction n generalizing x y with
  | zero => exact l
  | succ n h => rw [pow_succ, ← mul_assoc, ← Nat.div_lt_iff_lt_mul p] at l ⊢; rw [shear_div p]; exact h l

theorem shear_inj (e : shear b f n y x = shear b f n y x') : x = x' := by
  induction n generalizing x x' y with
  | zero => exact e
  | succ n h =>
    have d : x / b = x' / b := h (y := y / b) (by rw [← shear_div p, e, shear_div p])
    rw [← Int.natCast_inj, shear_succ p, shear_succ p, d, add_right_inj, Int.emod_add_cancel_right] at e
    exact Nat.ext_div_mod d (mod_cast e)

theorem shear_congr (e : y / b ^ (j + 1) = y' / b ^ (j + 1)) (e' : x / b ^ j = x' / b ^ j) :
    shear b f n y x / b ^ j = shear b f n y' x' / b ^ j := by
  induction n generalizing j x x' y y' with
  | zero => exact e'
  | succ n h =>
    rcases j with _ | j
    · simp at e e'; simp only [shear, e, e']
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at e e' ⊢
    rw [shear_div p, shear_div p, h e e']

variable (small : |θ| * b ≤ 1)
include small

theorem abs_round_le (y : ℕ) : |θ * y - θ * b * (y / b : ℕ)| ≤ 1 := by
  have : (y : ℝ) = b * (y / b : ℕ) + (y % b : ℕ) := mod_cast (Nat.div_add_mod y b).symm
  grw [this, mul_add, mul_assoc, add_sub_cancel_left, abs_mul, Nat.abs_cast, (Nat.mod_lt y p).le, small]

theorem exists_carries (n) : ∃ S : Finset ℤ, S.card ≤ 8 ^ n ∧
    ∀ y < b ^ (n + 1), ∀ x : ℕ, shear b (fun z => ⌊θ * b * z⌋) n y x - x - ⌊θ * b * (y / b : ℕ)⌋ ∈ S := by
  induction n with
  | zero => exact ⟨{0}, by simp, fun y l x => by simp [shear, Nat.div_eq_of_lt (pow_one b ▸ l)]⟩
  | succ n h =>
    obtain ⟨S, card, h⟩ := h
    refine ⟨.image₂ (fun c d => b * (c + d)) S (.Icc (-3) 4), by grw [Finset.card_image₂_le, card]; simp [pow_succ], fun y l x => ?_⟩
    specialize h (y / b) ((Nat.div_lt_iff_lt_mul p).2 l) (x / b)
    rw [shear_succ p]; generalize y / b = z at h
    have q : (1 : ℝ) ≤ b := mod_cast p
    have near : |⌊θ * b * z⌋ - b * ⌊θ * b * (z / b : ℕ)⌋| ≤ 2 * b := by
      have := abs_le.1 (abs_round_le p small z)
      rw [← Int.cast_le (R := ℝ)]; simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, abs_le]
      constructor <;> nlinarith [Int.floor_le (θ * b * z), Int.lt_floor_add_one (θ * b * z), Int.floor_le (θ * b * (z / b : ℕ)),
        Int.lt_floor_add_one (θ * b * (z / b : ℕ))]
    generalize ⌊θ * b * z⌋ = u, ⌊θ * b * (z / b : ℕ)⌋ = u' at h near
    have q : (0 : ℤ) < b := mod_cast p
    have e := Int.emod_def (x + u) b
    refine Finset.mem_image₂.2 ⟨_, h, x / b + u' - (x + u) / b, ?_, by push_cast; linarith⟩
    rw [abs_le] at near; rw [Finset.mem_Icc]
    constructor <;> refine le_of_mul_le_mul_left ?_ q <;>
      linarith [Int.emod_def x b, Int.emod_nonneg x q.ne', Int.emod_nonneg (x + u) q.ne', Int.emod_lt_of_pos x q, Int.emod_lt_of_pos (x + u) q]

end FiniteCoverTheory.Converse.RampLaws
