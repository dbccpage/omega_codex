import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.CrossingWords

noncomputable section
namespace FiniteCoverTheory.Generic.WordFamilyBounds
open GaussianFoundations Isolation Isolation.Basics Real Set Filter Matrix

theorem eventually_log_pow (C : ℝ) (A : ℕ) : ∀ᶠ n : ℕ in atTop, C * log n ^ A ≤ n :=
  (tendsto_natCast_atTop_atTop.eventually (((isLittleO_pow_log_id_atTop (n := A)).const_mul_left C).bound one_pos)).mono fun _ h =>
    (le_abs_self _).trans (by simpa using h)

theorem eventually_le_log (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ log n := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_log (a b : ℝ) : ∀ᶠ n : ℕ in atTop, a * log n + b ≤ n := by
  filter_upwards [eventually_log_pow (a + 1) 1, eventually_le_log b] with n a b; linarith

theorem eventually_exp (C : ℝ) : ∀ᶠ p : ℕ in atTop, exp (C * p) ≤ 2 ^ ((p ^ 2 : ℕ) / 16 : ℝ) := by
  filter_upwards [eventually_log 0 (32 * C)] with p h
  grw [rpow_def_of_pos two_pos, exp_le_exp, ← log_two_gt_d9.le]
  push_cast; nlinarith [p.cast_nonneg (α := ℝ)]

variable {d : ℕ} {q : Nat.Primes}

theorem pow_wordLen_le (p : 0 < d) (k) : 2 ^ wordLen d k ≤ d ^ k := Nat.pow_log_le_self 2 (by positivity)

theorem le_pow_wordLen (d k) : d ^ k ≤ 2 * 2 ^ wordLen d k := (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (pow_succ' ..).le

theorem wordLen_mem (d k : ℕ) : (wordLen d k : ℝ) ∈ Icc (k * logb 2 d - 1) (k * logb 2 d) := by
  have := natFloor_logb_natCast 2 (d ^ k)
  push_cast at this
  rw [wordLen, ← this, logb_pow]
  exact ⟨(Nat.sub_one_lt_floor _).le, Nat.floor_le (by unfold logb; positivity)⟩

theorem log_le_logb (d : ℕ) : log d ≤ logb 2 d := le_div_self (by positivity) (by positivity) (by linarith [log_two_lt_d9])

theorem logb_le_log (d : ℕ) : logb 2 d ≤ 2 * log d := div_log_le (by positivity)

theorem eventually_pow (A k : ℕ) : ∀ᶠ p : ℕ in atTop, ∀ d : ℕ, log d ≤ log p ^ A → ∀ i ≤ k, (d : ℝ) ^ i ≤ exp (p / 10) :=
  (eventually_log_pow (10 * k) A).mono fun p h d l i m => le_exp_of_log_le (by grw [log_pow, m, l]; linarith)

theorem eventually_long (A : ℕ) (C : ℝ) : ∀ᶠ p : ℕ in atTop, ∀ d : ℕ, log p ≤ A * log d → 0 < d ∧ C ≤ log d := by
  filter_upwards [eventually_le_log (A * C + 1), eventually_le_log 1] with p a b d h
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, ?_⟩
  · simp only [e, Nat.cast_zero, log_zero] at h; linarith
  · by_contra! l; nlinarith [A.cast_nonneg (α := ℝ)]

theorem window_near {ξ : ℝ} (h : q ∈ window ξ) : |log q - ξ| ≤ 1 := by linarith [(mem_window.1 h).2]

theorem log_twist_le {ξ : ℝ} (h : q ∈ window ξ) (a : ℕ) : log (q ^ a : ℕ) ≤ a * (ξ + 1) := by
  rw [Nat.cast_pow, log_pow]; gcongr; linarith [(abs_le.1 (window_near h)).2]

theorem extra_le (a κ n) : extra a κ n ≤ a * κ * logb 2 n + 1 := (Nat.ceil_lt_add_one (by unfold logb; positivity)).le

theorem abs_extra_sub {κ n : ℕ} (h : q ∈ window (κ * log n)) (a t : ℕ) :
    |logb 2 (2 ^ (t + extra a κ n) : ℕ) - logb 2 (q ^ a : ℕ) - t| ≤ 2 * a + 1 := by
  have b : |a * ((log q - κ * log n) / log 2)| ≤ a * (2 * 1) := by
    grw [abs_mul, Nat.abs_cast, abs_div, window_near h, abs_of_pos (by positivity), div_log_le zero_le_one]
  have u := extra_le a κ n
  have l : _ ≤ (extra a κ n : ℝ) := Nat.le_ceil _
  rw [sub_div, mul_div_assoc, log_div_log, log_div_log] at b
  simp only [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two, Nat.cast_add, abs_le] at b ⊢
  constructor <;> linarith

theorem eventually_twist (a κ : ℕ) :
    ∀ᶠ p : ℕ in atTop, 2 ^ extra a κ (p ^ 2) ≤ exp (p / 10) ∧ ∀ q ∈ window (κ * log (p ^ 2 : ℕ)), (q ^ a : ℕ) ≤ exp (p / 10) := by
  filter_upwards [eventually_log (40 * a * κ) 10, eventually_log (20 * a * κ) (10 * a)] with p x y
  refine ⟨le_exp_of_log_le ?_, fun q m => le_exp_of_log_le ?_⟩
  · grw [log_pow, log_le_sub_one_of_pos two_pos, extra_le, logb_le_log, Nat.cast_pow, log_pow] <;> push_cast <;> linarith
  · grw [log_twist_le m, Nat.cast_pow, log_pow]; push_cast; linarith

theorem eventually_crosses {Z : Flow} (F : Coef Z) (r : ℝ) : ∀ᶠ p : ℕ in atTop, ∀ z θ y : Z, |Z.pos z| ≤ r → |Z.pos θ| ≤ log p + r →
    F.Near (p ^ 2) y z → Crosses (p ^ 2) (F.form y) (F.dir (z * θ)) (F.f θ) := by
  obtain ⟨C, h⟩ := F.exists_crosses
  filter_upwards [eventually_ge_atTop C, eventually_log (C * F.a) (C * F.a * (2 * r))] with p a b z θ y u v near
  have sq := Nat.le_self_pow two_ne_zero p
  have l {x} (l : x ≤ log p + 2 * r) : C * F.a * x ≤ (p ^ 2 : ℕ) := by grw [l, ← sq]; linarith
  exact h _ (a.trans sq) (l (by linarith [abs_nonneg (Z.pos θ)])) (l (by grw [Z.pos_mul, abs_add_le]; linarith)) near (by simp [Coef.Near])

theorem eventually_form {Z : Flow} (F : Coef Z) (r : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ z : Z, |Z.pos z| ≤ log p + r → ‖F.form z‖ ∈ Icc (exp p)⁻¹ (exp p) ∧ ‖F.dir z‖ ≤ exp p := by
  obtain ⟨K, K0, hK⟩ := F.exists_bound
  have ev := norm_pos_iff.2 F.ev_ne
  have big (c : ℝ) : ∀ᶠ p : ℕ in atTop, c * (F.D * (K * exp (F.a * (log p + r) / 2))) ≤ exp p := by
    filter_upwards [eventually_log (F.a / 2) (c * F.D * K + F.a * r / 2)] with p h
    grw [← mul_assoc, ← mul_assoc, (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (c * F.D * K)), ← exp_add, exp_le_exp]; linarith
  filter_upwards [big ‖F.ev‖⁻¹, big ‖F.ev‖, big ‖F.v‖] with p a b c z h
  have m {z} (h : |Z.pos z| ≤ log p + r) (i j) : |F.M z i j| ≤ K * exp (F.a * (log p + r) / 2) := by grw [hK, (le_abs_self _).trans h]
  have row (c : Fin F.D → ℝ) {z} (h : |Z.pos z| ≤ log p + r) : ‖c ᵥ* F.M z‖ ≤ ‖c‖ * (F.D * (K * exp (F.a * (log p + r) / 2))) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (abs_dot_le (norm_le_pi_norm c) (m h · j)).trans_eq (by ring)
  refine ⟨⟨?_, (row _ (by simpa using h)).trans b⟩, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (abs_dot_le (m h i) (norm_le_pi_norm F.v)).trans (by linarith)⟩
  have e : F.form z ᵥ* F.M z = F.ev := by rw [Coef.form, vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, vecMul_one]
  have := row (F.form z) h
  grw [e, (inv_mul_le_iff₀ ev).1 a] at this
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]; nlinarith

end FiniteCoverTheory.Generic.WordFamilyBounds
