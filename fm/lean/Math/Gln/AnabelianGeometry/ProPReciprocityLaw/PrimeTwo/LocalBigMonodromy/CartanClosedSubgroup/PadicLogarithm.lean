import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Cartan
open Filter Topology Finset IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime]

theorem tendsto_prime_pow : Tendsto (fun j => (p : ℚ_[p]) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem padic_cast_prime_pow_ne_zero (j : ℕ) : (p : ℚ_[p]) ^ j ≠ 0 := pow_ne_zero _ (mod_cast hp.out.ne_zero)

theorem norm_div_succ_le {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) (k : ℕ) : ‖c / (k + 1)‖ ≤ k + 1 := by
  rw [norm_div, ← Nat.cast_succ, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.succ_ne_zero),
    Padic.valuation_natCast, zpow_neg, div_inv_eq_mul, zpow_natCast]
  exact (mul_le_of_le_one_left (by positivity) hc).trans (mod_cast Nat.le_of_dvd k.succ_pos pow_padicValNat_dvd)

theorem choose_prime_pow (j k : ℕ) :
    ((p ^ j).choose (k + 1) : ℚ_[p]) = p ^ j * (((p ^ j - 1).choose k : ℕ) / (k + 1)) := by
  have := Nat.add_one_mul_choose_eq (p ^ j - 1) k
  rw [Nat.sub_add_cancel (pow_pos hp.out.pos j)] at this
  rw [← mul_div_assoc, eq_div_iff k.cast_add_one_ne_zero]
  exact_mod_cast this.symm

theorem tendsto_choose (k : ℕ) : Tendsto (fun j => ((p ^ j - 1).choose k : ℚ_[p])) atTop (𝓝 ((-1) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    convert (tendsto_prime_pow.mul (ih.div_const (k + 1))).sub ih using 2 with j
    · rw [← choose_prime_pow, eq_sub_iff_add_eq', ← Nat.cast_add, ← Nat.choose_succ_succ',
        Nat.sub_add_cancel (pow_pos hp.out.pos j)]
    · ring

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [CompleteSpace V] {v : ℕ → V}
  (hv : Summable fun k : ℕ => (k + 1) * ‖v k‖)
include hv

theorem summable_series : Summable fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[p]) • v k :=
  hv.of_norm_bounded fun k => by grw [norm_smul, norm_div_succ_le (by simp)]

theorem tendsto_sum_choose :
    Tendsto (fun j => ((p : ℚ_[p]) ^ j)⁻¹ • ∑ k ∈ range (p ^ j), (p ^ j).choose (k + 1) • v k) atTop
      (𝓝 (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[p]) • v k)) := by
  refine (tendsto_tsum_of_dominated_convergence hv
    (fun k => ((tendsto_choose (p := p) k).div_const (k + 1)).smul_const (v k))
    (.of_forall fun j k => ?_)).congr fun j => ?_
  · grw [norm_smul, norm_div_succ_le (norm_natCast_le_one _ _)]
  simp only [smul_sum, ← Nat.cast_smul_eq_nsmul ℚ_[p], choose_prime_pow, mul_smul,
    inv_smul_smul₀ (padic_cast_prime_pow_ne_zero j)]
  refine tsum_eq_sum fun k hk => ?_
  have := pow_pos hp.out.pos j
  simp [Nat.choose_eq_zero_of_lt (show p ^ j - 1 < k by rw [mem_range] at hk; omega)]

end

variable {A : Type} [NormedRing A] {a b x y : A}

theorem summable_norm_pow (h : ‖a‖ < 1) : Summable fun k : ℕ => (k + 1) * ‖a ^ (k + 1)‖ :=
  ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖a‖) (by simpa))).of_nonneg_of_le
    (fun _ => by positivity) fun k => by grw [norm_pow_le' a k.succ_pos]; simp

section
variable [IsUltrametricDist A] {ε : ℝ}

theorem norm_sub_le_trans (h : ‖a - b‖ ≤ ε) (h' : ‖b - x‖ ≤ ε) : ‖a - x‖ ≤ ε := by
  simpa using (norm_add_le_max _ _).trans (max_le h h')

theorem norm_eq_of_norm_sub_le (hε : ε < 1) (h : ‖x - y‖ ≤ ε * ‖y‖) : ‖x‖ = ‖y‖ := by
  obtain rfl | hy := eq_or_ne y 0
  · simpa using h
  have := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hy) hε)
  simpa [this.le] using norm_add_eq_max_of_norm_ne_norm this.ne

theorem norm_mul_left (ha : ‖a - 1‖ ≤ 4⁻¹) (x : A) : ‖a * x‖ = ‖x‖ :=
  norm_eq_of_norm_sub_le (ε := 4⁻¹) (by norm_num) (by grw [← sub_one_mul, norm_mul_le, ha])

theorem norm_mul_right (ha : ‖a - 1‖ ≤ 4⁻¹) (x : A) : ‖x * a‖ = ‖x‖ :=
  norm_eq_of_norm_sub_le (ε := 4⁻¹) (by norm_num) (by grw [← mul_sub_one, norm_mul_le, ha, mul_comm])

theorem norm_mul_sub_one_le (ha : ‖a - 1‖ ≤ 4⁻¹) (hb : ‖b - 1‖ ≤ 4⁻¹) : ‖a * b - 1‖ ≤ 4⁻¹ :=
  norm_sub_le_trans (by rwa [← mul_sub_one, norm_mul_left ha]) ha

theorem norm_pow_sub_one_le (ha : ‖a - 1‖ ≤ 4⁻¹) : ∀ n : ℕ, ‖a ^ n - 1‖ ≤ 4⁻¹
  | 0 => by simp
  | n + 1 => pow_succ a n ▸ norm_mul_sub_one_le (norm_pow_sub_one_le ha n) ha

theorem norm_pow_sub_pow_le (ha : ‖a‖ ≤ 4⁻¹) (hb : ‖b‖ ≤ 4⁻¹) (k : ℕ) :
    ‖a ^ (k + 1) - b ^ (k + 1)‖ ≤ 4⁻¹ ^ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a, pow_succ b]
    refine norm_sub_le_trans (b := a ^ (k + 1) * b) ?_ ?_
    · grw [← mul_sub, norm_mul_le, norm_pow_le' a k.succ_pos, ha]
    · grw [← sub_mul, norm_mul_le, ih, hb, pow_succ, mul_right_comm]

end

variable [NormedAlgebra ℚ_[p] A] {f g : ℕ → A}

variable (p) in
def HasTangent (f : ℕ → A) (x : A) : Prop := Tendsto (fun j => ((p : ℚ_[p]) ^ j)⁻¹ • (f j - 1)) atTop (𝓝 x)

theorem hasTangent_one : HasTangent p (fun _ => (1 : A)) 0 := by simp [HasTangent]

theorem HasTangent.tendsto_one (h : HasTangent p f x) : Tendsto f atTop (𝓝 1) := by
  simpa [smul_inv_smul₀ (padic_cast_prime_pow_ne_zero _)] using ((tendsto_prime_pow (p := p)).smul h).add_const 1

theorem HasTangent.mul (h : HasTangent p f x) (h' : HasTangent p g y) :
    HasTangent p (fun j => f j * g j) (x + y) := by
  simpa only [HasTangent, mul_one, smul_mul_assoc, ← smul_add, sub_one_mul, sub_add_sub_cancel] using
    (Tendsto.mul h h'.tendsto_one).add h'

theorem HasTangent.pow (h : HasTangent p (a ^ p ^ ·) x) (n : ℕ) : HasTangent p ((a ^ n) ^ p ^ ·) (n • x) := by
  induction n with
  | zero => simpa using hasTangent_one
  | succ n ih => simpa only [← pow_mul, ← pow_add, add_one_mul, succ_nsmul] using ih.mul h

theorem HasTangent.of_pow {e : ℕ} (h : HasTangent p ((a ^ p ^ e) ^ p ^ ·) x) :
    HasTangent p (a ^ p ^ ·) (((p : ℚ_[p]) ^ e)⁻¹ • x) :=
  (tendsto_add_atTop_iff_nat e).1 <| (Tendsto.const_smul h _).congr fun j => by
    simp only [add_comm j, pow_add, pow_mul, mul_inv, mul_smul]

theorem HasTangent.mem {S : Subalgebra ℚ_[p] A} (h : HasTangent p (a ^ p ^ ·) x) (hS : IsClosed (S : Set A))
    (ha : a ∈ S) : x ∈ S :=
  hS.mem_of_tendsto h (.of_forall fun _ => S.smul_mem (sub_mem (pow_mem ha _) S.one_mem) _)

variable (p) in
def log (a : A) : A := ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[p]) • (a - 1) ^ (k + 1)

@[simp] theorem log_one : log p (1 : A) = 0 := by simp [log]

variable [CompleteSpace A]

variable (p) in
theorem hasSum_log (h : ‖a - 1‖ < 1) :
    HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[p]) • (a - 1) ^ (k + 1)) (log p a) :=
  (summable_series (v := fun k => (a - 1) ^ (k + 1)) (summable_norm_pow h)).hasSum

variable (p) in
theorem hasTangent_log (h : ‖a - 1‖ < 1) : HasTangent p (a ^ p ^ ·) (log p a) :=
  (tendsto_sum_choose (v := fun k => (a - 1) ^ (k + 1)) (summable_norm_pow h)).congr fun j => by
    refine congrArg _ (eq_sub_of_add_eq ?_)
    simpa [sum_range_succ', Nat.cast_comm] using ((Commute.one_right (a - 1)).add_pow (p ^ j)).symm

theorem exists_hasTangent (h : Tendsto (a ^ p ^ ·) atTop (𝓝 1)) : ∃ x, HasTangent p (a ^ p ^ ·) x :=
  have ⟨_, he⟩ := (h.eventually (eventually_norm_sub_lt 1 one_pos)).exists
  ⟨_, (hasTangent_log p he).of_pow⟩

variable [IsUltrametricDist A] (p) (ha : ‖a - 1‖ ≤ 4⁻¹) (hb : ‖b - 1‖ ≤ 4⁻¹)
include ha

theorem log_pow (n : ℕ) : log p (a ^ n) = (n : ℚ_[p]) • log p a := by
  rw [Nat.cast_smul_eq_nsmul]
  exact tendsto_nhds_unique (hasTangent_log p (by linarith [norm_pow_sub_one_le ha n]))
    ((hasTangent_log p (by linarith)).pow n)

include hb in
theorem norm_log_sub_log_sub_le_half_mul : ‖log p a - log p b - (a - b)‖ ≤ 2⁻¹ * ‖a - b‖ := by
  have := (hasSum_nat_add_iff' 1).2 ((hasSum_log p (a := a) (by linarith)).sub (hasSum_log p (a := b) (by linarith)))
  refine le_of_eq_of_le (congrArg _ (this.tsum_eq.trans (by simp)).symm) (norm_tsum_le_of_forall_le fun k => ?_)
  grw [← smul_sub, norm_smul, norm_div_succ_le (by simp), norm_pow_sub_pow_le ha hb, sub_sub_sub_cancel_right,
    ← mul_assoc]
  gcongr
  have : (k + 1 : ℝ) ≤ 4 ^ k := mod_cast Nat.lt_pow_self (by norm_num)
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), pow_succ, Nat.cast_succ]
  linarith [k.cast_nonneg (α := ℝ)]

include hb in
theorem norm_log_sub_log : ‖log p a - log p b‖ = ‖a - b‖ :=
  norm_eq_of_norm_sub_le (by norm_num) (norm_log_sub_log_sub_le_half_mul p ha hb)

theorem norm_log : ‖log p a‖ = ‖a - 1‖ := by simpa using norm_log_sub_log p ha (b := 1) (by simp)

theorem mem_of_log_mem {S : Subalgebra ℚ_[p] A} (hS : IsClosed (S : Set A)) (h : log p a ∈ S) : a ∈ S := by
  have approx (n : ℕ) : ∃ s ∈ S, ‖s - a‖ ≤ 2⁻¹ ^ n * 4⁻¹ := by
    induction n with
    | zero => exact ⟨1, S.one_mem, by simpa [norm_sub_rev] using ha⟩
    | succ n ih =>
      obtain ⟨s, hs, le⟩ := ih
      have near := norm_sub_le_trans
        (le.trans (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))) ha
      refine ⟨log p a - log p s + s, add_mem (sub_mem h ((hasTangent_log p (by linarith)).mem hS hs)) hs, ?_⟩
      grw [← sub_sub_eq_add_sub, norm_log_sub_log_sub_le_half_mul p ha near, norm_sub_rev, le, pow_succ', mul_assoc]
  choose s hs le using approx
  refine hS.mem_of_tendsto (b := atTop)
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) le ?_)) (.of_forall hs)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_const 4⁻¹

end MainClauses.AnabelianReciprocity.ProP.Two.Cartan
