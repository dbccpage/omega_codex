import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Circle

namespace FiniteCoverTheory.Entropy.Offset
open GaussianFoundations.Motives Finset
open scoped BigOperators

variable (B N : ℕ) [NeZero N]

theorem sum_floor_le (a b : ℝ) : ∑ i ∈ range N, |(⌊B * (b + i / N)⌋ - ⌊B * (a + i / N)⌋ : ℝ)| ≤ B * (|b - a| * N + 1) := by
  wlog l : a ≤ b
  · simpa only [abs_sub_comm] using this B N b a (le_of_not_ge l)
  have p : (0 : ℝ) < N := mod_cast NeZero.pos N
  have shift (m : ℕ) : ∑ i ∈ range N, (⌊B * (a + (m + i) / N)⌋ - ⌊B * (a + i / N)⌋ : ℝ) = B * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := sum_range_sub (fun i => (⌊B * (a + (m + i) / N)⌋ : ℝ)) N
      rw [show B * (a + (m + N) / N) = B * (a + m / N) + B by field_simp; ring, Int.floor_add_natCast] at this
      simp only [sum_sub_distrib, Nat.cast_succ, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast, ← add_assoc, add_right_comm _ (1 : ℝ)] at *
      linarith
  grw [abs_of_nonneg (sub_nonneg.2 l), ← Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.2 l) p.le), ← shift]; gcongr with i
  rw [abs_of_nonneg (sub_nonneg.2 (by gcongr))]; gcongr 4
  grw [← Nat.le_ceil]; apply le_of_eq; field_simp; ring

theorem exists_carry (u v : UnitAddCircle) : ∃ j : ZMod N → ℤ,
    (∀ i, Digit.lead B (v + i.toAddCircle) = Digit.lead B (u + i.toAddCircle) + j i) ∧ 𝔼 i, |(j i : ℝ)| ≤ B * (dist u v + (N : ℝ)⁻¹) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b, rfl, e⟩ : ∃ b : ℝ, b = v ∧ dist ↑a v = |b - a| := by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨b - round (b - a), by simp, by rw [dist_eq_norm', ← AddCircle.coe_sub, UnitAddCircle.norm_eq, sub_right_comm]⟩
  refine ⟨fun i => ⌊B * (b + i.val / N)⌋ - ⌊B * (a + i.val / N)⌋, fun i => ?_, ?_⟩
  · simp only [ZMod.toAddCircle_apply, ← AddCircle.coe_add, Digit.lead_coe]; simp
  have p : (0 : ℝ) < N := mod_cast NeZero.pos N
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ p, e, mul_assoc, add_mul, inv_mul_cancel₀ p.ne']
  refine le_trans ?_ (sum_floor_le B N a b)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [sum_range, Int.cast_sub]; rfl

theorem sqrt_gap_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (x x' : Ω → UnitAddCircle) (k : Ω × ZMod N → α) :
    √(2 * gap (fun p => (Digit.lead B (x p.1 + ZMod.toAddCircle p.2), k p)) fun p => (Digit.lead B (x' p.1 + ZMod.toAddCircle p.2), k p)) ≤
      6 * (B * (𝔼 ω, dist (x ω) (x' ω) + (N : ℝ)⁻¹)) ^ (3⁻¹ : ℝ) := by
  choose j e l using fun ω => exists_carry B N (x ω) (x' ω)
  have m : 𝔼 p : Ω × ZMod N, |(j p.1 p.2 : ℝ)| ≤ B * (𝔼 ω, dist (x ω) (x' ω) + (N : ℝ)⁻¹) := by
    rw [← univ_product_univ, expect_product]
    exact (expect_le_expect fun ω _ => l ω).trans (by rw [← mul_expect, expect_add_distrib, Fintype.expect_const])
  have p : 0 ≤ 𝔼 p : Ω × ZMod N, |(j p.1 p.2 : ℝ)| := expect_nonneg fun _ _ => abs_nonneg _
  grw [← m, gap_le_of_carry (fun p : Ω × ZMod N => j p.1 p.2) (by simp +contextual [e]), ent_le_rpow, Real.sqrt_le_left (by positivity), mul_pow,
    ← Real.rpow_mul_natCast p, show (3⁻¹ * (2 : ℕ) : ℝ) = 2 / 3 by norm_num]
  linarith [Real.rpow_nonneg p (2 / 3)]

end FiniteCoverTheory.Entropy.Offset
