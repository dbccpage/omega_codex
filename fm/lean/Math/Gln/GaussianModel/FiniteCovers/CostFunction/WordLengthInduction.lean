import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace FiniteCoverTheory.Cost
open Filter Set Topology

structure Climbs (Q : ℕ → ℕ → ℝ → ℝ → Prop) (ρ A : ℕ) : Prop where
  pos : 0 < ρ
  mono {t n c c' ε ε'} : Q t n c ε → c ≤ c' → ε ≤ ε' → Q t n c' ε'
  base : ∀ᶠ t : ℕ in atTop, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), δ⁻¹ ^ A ≤ t → Q t (ρ * t) (t ^ 2) δ
  step : ∀ᶠ t : ℕ in atTop, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), ∀ n : ℕ, ρ * (2 * t) ≤ n → δ⁻¹ ^ A * Real.log n ≤ t →
    ∀ c ∈ Icc (0 : ℝ) (n ^ 2), ∀ ε ∈ Icc (0 : ℝ) 1, Q t (ρ * t) c ε → Q (2 * t) n (c + δ) (ε + δ)

variable {Q : ℕ → ℕ → ℝ → ℝ → Prop} {ρ A : ℕ}

theorem two_le_inv {ε : ℝ} (h : ε ∈ Ioc (0 : ℝ) (1 / 2)) : 2 ≤ ε⁻¹ := (le_inv_comm₀ two_pos h.1).2 (by simpa using h.2)

theorem Climbs.rungs (h : Climbs Q ρ A) : ∃ K > 0, ∃ B : ℕ, ∀ᶠ t : ℕ in atTop, ∀ ε > (0 : ℝ), (K / ε) ^ B ≤ t →
    ∀ k, Q (2 ^ k * t) (ρ * (2 ^ k * t)) (t ^ 2 + 1) ε := by
  let κ : ℝ := ((2 * (A + 1) : ℕ) : ℝ)⁻¹
  have κp : 0 < κ := by positivity
  let δ (t : ℕ) : ℝ := t ^ (-κ)
  have δ0 (t) : 0 ≤ δ t := by positivity
  have q1 : (2 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let K : ℝ := (1 - 2 ^ (-κ))⁻¹
  have Kp : 0 < K := inv_pos.2 (by linarith)
  have half (t) : K * δ (2 * t) = K * δ t - δ t := by
    have : K * (1 - 2 ^ (-κ)) = 1 := inv_mul_cancel₀ (by linarith)
    simp only [δ]; push_cast; rw [Real.mul_rpow (by simp) (by simp)]; linear_combination -(t : ℝ) ^ (-κ) * this
  have lim : Tendsto δ atTop (𝓝 0) := (tendsto_rpow_neg_atTop κp).comp tendsto_natCast_atTop_atTop
  have ρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast h.pos
  have lg : ∀ᶠ t : ℝ in atTop, Real.log (ρ * (2 * t)) ≤ √t := by
    filter_upwards [(isLittleO_log_rpow_atTop (half_pos one_pos)).bound (half_pos one_pos), eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * Real.log (ρ * 2))] with t a b c
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.log_nonneg b)] at a
    rw [← mul_assoc, Real.log_mul (by positivity) (by positivity)]; linarith
  have good : ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ (K + 1) * δ t ≤ 1 ∧ δ t ∈ Ioc (0 : ℝ) (1 / 2) ∧ (δ t)⁻¹ ^ A ≤ t ∧
      (δ t)⁻¹ ^ A * Real.log (ρ * (2 * t) : ℕ) ≤ t := by
    filter_upwards [eventually_ge_atTop 1, lim.eventually (eventually_le_nhds (half_pos one_pos)), tendsto_natCast_atTop_atTop.eventually lg,
      (lim.const_mul (K + 1)).eventually (eventually_le_nhds (b := 1) (by simp))] with t a b c d
    have a' : (1 : ℝ) ≤ t := by exact_mod_cast a
    have m : δ t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by positivity, b⟩
    have s : (δ t)⁻¹ ^ A ≤ √t := (pow_le_pow_right₀ (one_le_two.trans (two_le_inv m)) A.le_succ).trans_eq (by
      simp only [δ]; rw [Real.rpow_neg (by simp), inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by simp), Real.sqrt_eq_rpow]
      congr 1; simp only [κ]; push_cast; field_simp)
    refine ⟨a, d, m, s.trans (Real.sqrt_le_iff.2 ⟨by simp, by nlinarith⟩), ?_⟩
    push_cast
    exact (mul_le_mul s c (Real.log_nonneg (by nlinarith)) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by simp))
  refine ⟨K + 1, by linarith, 2 * (A + 1), ?_⟩
  filter_upwards [good, h.base, eventually_forall_ge_atTop.2 (good.and h.step)] with t ⟨t1, one, m, l, _⟩ base step ε εp le
  have t1' : (1 : ℝ) ≤ t := by exact_mod_cast t1
  have main (k : ℕ) : Q (2 ^ k * t) (ρ * (2 ^ k * t)) (t ^ 2 + 1 - K * δ (2 ^ k * t)) ((K + 1) * δ t - K * δ (2 ^ k * t)) := by
    induction k with
    | zero => simpa using h.mono (base _ m l) (c' := t ^ 2 + 1 - K * δ t) (ε' := (K + 1) * δ t - K * δ t) (by linarith [δ0 t]) (by linarith)
    | succ k ih =>
      have ge : t ≤ 2 ^ k * t := Nat.le_mul_of_pos_left _ (by positivity)
      rw [show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by ring]
      generalize 2 ^ k * t = s at *
      obtain ⟨⟨_, _, m', _, l'⟩, step⟩ := step s ge
      have ge' : (t : ℝ) ≤ s := by exact_mod_cast ge
      have a : K * δ s ≤ K * δ t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) ge' (by linarith)) Kp.le
      have b := mul_nonneg Kp.le (δ0 s)
      have c : 2 * (t : ℝ) ≤ (ρ * (2 * s) : ℕ) := by push_cast; nlinarith
      exact h.mono (step _ m' _ le_rfl l' _ ⟨by nlinarith [δ0 t], by nlinarith⟩ _ ⟨by linarith [δ0 t], by linarith⟩ ih)
        (by linarith [half s]) (by linarith [half s])
  have : (K + 1) * δ t ≤ ε := by
    have := Real.rpow_le_rpow (by positivity) le κp.le
    rw [Real.pow_rpow_inv_natCast (by positivity) (by simp), div_le_iff₀' εp] at this
    simp only [δ]; rwa [Real.rpow_neg (by simp), mul_inv_le_iff₀ (by positivity)]
  exact fun k => have := mul_nonneg Kp.le (δ0 (2 ^ k * t)); h.mono (main k) (by linarith) (by linarith)

theorem Climbs.top (h : Climbs Q ρ A) : ∃ C : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ n t : ℕ, 2 ≤ n → ε⁻¹ ^ C * Real.log n ≤ t → ρ * t ≤ n →
    ∃ t' ≤ t, (1 - ε) * t ≤ t' ∧ Q t' n (ε⁻¹ ^ C) ε := by
  obtain ⟨K, Kp, B, r⟩ := h.rungs
  obtain ⟨t₀, r⟩ := eventually_atTop.1 (r.and h.step)
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * K + t₀) one_lt_two
  let E := (C + 1) * (B + 1)
  refine ⟨2 * E + 2 * A + 5, fun ε m n t n2 l ln => ?_⟩
  have u2 := two_le_inv m
  have εp := m.1
  have up {i j : ℕ} (l : i ≤ j) : ε⁻¹ ^ i ≤ ε⁻¹ ^ j := pow_le_pow_right₀ (by linarith) l
  have two (i j : ℕ) : 2 ^ i * ε⁻¹ ^ j ≤ ε⁻¹ ^ (i + j) := by rw [pow_add]; gcongr
  have lg : 1 / 2 ≤ Real.log n := le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast n2))
  have uC : 2 * K + t₀ ≤ ε⁻¹ ^ C := hC.le.trans (by gcongr)
  obtain ⟨τ, τ1, τ2⟩ : ∃ τ : ℕ, ε⁻¹ ^ E ≤ τ ∧ τ ≤ 2 * ε⁻¹ ^ E :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [up E.zero_le])⟩
  have τp : 0 < τ := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < _) τ1
  have τt : 2 * τ ≤ t := by
    have a := (two 3 E).trans (up (j := 2 * E + 2 * A + 5) (by omega))
    have b := (mul_le_mul_of_nonneg_left lg (by positivity)).trans l
    exact_mod_cast (by linarith : 2 * (τ : ℝ) ≤ t)
  obtain ⟨k, k1, k2⟩ : ∃ k, 2 * 2 ^ k * τ ≤ t ∧ t < 2 * 2 ^ k * (2 * τ) := by
    refine ⟨Nat.log 2 (t / (2 * τ)), ?_, ?_⟩
    · linarith [(Nat.le_div_iff_mul_le (by positivity)).1 (Nat.pow_log_le_self 2 (Nat.div_pos τt (by positivity)).ne')]
    · have := (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_pow_succ_log_self one_lt_two (t / (2 * τ)))
      rw [pow_succ] at this; linarith
  obtain ⟨s, s1, s2⟩ : ∃ s, 2 * 2 ^ k * s ≤ t ∧ t < 2 * 2 ^ k * (s + 1) := ⟨_, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by positivity)⟩
  have τs : τ ≤ s := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (k1.trans_lt s2))
  have sτ : (s : ℝ) ≤ 2 * τ := by exact_mod_cast (Nat.lt_of_mul_lt_mul_left (s1.trans_lt k2)).le
  have us {i} (l : i ≤ E) : ε⁻¹ ^ i ≤ s := (up l).trans (τ1.trans (by exact_mod_cast τs))
  have s0 : t₀ ≤ s := by exact_mod_cast (by linarith [us (i := C) (by simp only [E]; nlinarith)] : (t₀ : ℝ) ≤ s)
  have ge : s ≤ 2 ^ k * s := Nat.le_mul_of_pos_left _ (by positivity)
  have s1' : 2 * (2 ^ k * s) ≤ t := by linarith
  have t4 : (t : ℝ) ≤ 4 * (2 ^ k * s : ℕ) := by exact_mod_cast (by nlinarith [Nat.mul_le_mul_left (2 ^ k) (τp.trans_le τs)] : t ≤ 4 * (2 ^ k * s))
  have low := (r s s0).1 (ε / 2) (by positivity) (le_trans (by
    rw [pow_mul, pow_succ, show K / (ε / 2) = 2 * K * ε⁻¹ by field_simp]; gcongr; linarith [t₀.cast_nonneg (α := ℝ)])
    (us (i := (C + 1) * B) (Nat.mul_le_mul_left _ B.le_succ))) k
  refine ⟨_, s1', ?_, h.mono ((r _ (s0.trans ge)).2 (ε / 2) ⟨by positivity, by linarith [m.2]⟩ n ((Nat.mul_le_mul_left _ s1').trans ln) ?_ _
    ⟨by positivity, ?_⟩ _ ⟨by positivity, by linarith [m.2]⟩ low) ?_ (by simp)⟩
  · have a : (t : ℝ) < 2 * 2 ^ k * (s + 1) := by exact_mod_cast s2
    have b : (2 * 2 ^ k * s : ℝ) ≤ t := by exact_mod_cast s1
    have c : 1 ≤ ε * s := (inv_le_iff_one_le_mul₀' εp).1 (by simpa using us (i := 1) (Nat.succ_le_of_lt (by positivity)))
    push_cast; nlinarith [mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 2 ^ k)]
  · have a : (ε / 2)⁻¹ ^ A ≤ ε⁻¹ ^ (A + A) := by rw [inv_div, div_eq_mul_inv, mul_pow]; exact two ..
    have b := (two 2 (A + A)).trans (up (j := 2 * E + 2 * A + 5) (by omega))
    nlinarith
  · have : 2 * s ≤ n := by nlinarith [h.pos]
    exact_mod_cast (by nlinarith : s ^ 2 + 1 ≤ n ^ 2)
  · have b := (two 5 (E + E)).trans (up (j := 2 * E + 2 * A + 5) (by omega))
    rw [pow_add] at b; nlinarith [up E.zero_le, m.2, s.cast_nonneg (α := ℝ)]

end FiniteCoverTheory.Cost
