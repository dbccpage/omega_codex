import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows

namespace FiniteCoverTheory.Diffusion
open GaussianFoundations Cells
open scoped Matrix.Norms.Frobenius

theorem norm_pow_sub_le {A : Type*} [NormedRing A] {a : A} {n : ℕ} (h : ∀ k < n, ‖a ^ k - 1‖ ≤ 2⁻¹) :
    ‖a ^ n - 1 - n • (a - 1)‖ ≤ n * ‖a - 1‖ / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - 1 - (n + 1) • (a - 1) = a ^ n - 1 - n • (a - 1) + (a ^ n - 1) * (a - 1) := by
      rw [succ_nsmul, pow_succ]; noncomm_ring
    grw [e, norm_add_le, norm_mul_le, ih fun k l => h k (by omega), h n (by omega)]
    push_cast; linarith

variable {Z : Flow} [l : Linear Z] {x : Z} {r : ℝ}

theorem le_dist_pow {k : ℕ} (h : k * dist x 1 ≤ 2⁻¹) : k * dist x 1 / 2 ≤ dist (x ^ k) 1 := by
  have e (j : ℕ) : dist (x ^ j) 1 = max (j * |Z.pos x|) ‖(l.π x).1 ^ j - 1‖ := by simp [Cells.dist_eq_norm, abs_mul]
  have b := norm_pow_sub_le (a := (l.π x).1) (n := k) fun j lt => by
    grw [le_max_right (j * |Z.pos x|) ‖_‖, ← e, dist_pow_le, lt, h]
  have c := norm_sub_norm_le (k • ((l.π x).1 - 1)) ((l.π x).1 ^ k - 1)
  rw [norm_sub_rev (k • _), RCLike.norm_nsmul ℝ, nsmul_eq_mul _ ‖_‖] at c
  have d := e 1
  simp only [pow_one, Nat.cast_one, one_mul] at d
  rw [e, d]
  obtain m | m := max_choice |Z.pos x| ‖(l.π x).1 - 1‖ <;> rw [m]
  · exact le_max_of_le_left (half_le_self (by positivity))
  · exact le_max_of_le_right (by linarith)

theorem exists_pow (n : x ≠ 1) (h : dist x 1 ≤ r) (s : r ≤ 2⁻¹) : ∃ k : ℕ, k * dist x 1 ≤ r ∧ r / 4 ≤ dist (x ^ k) 1 := by
  have p := dist_pos.2 n
  have a : ⌊r / dist x 1⌋₊ * dist x 1 ≤ r := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (p.le.trans h) p.le))
  have b := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (r / dist x 1))
  have c : (1 : ℝ) ≤ ⌊r / dist x 1⌋₊ := by simpa [one_le_div p]
  exact ⟨_, a, le_trans (by nlinarith) (le_dist_pow (a.trans s))⟩

end FiniteCoverTheory.Diffusion
