import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicInt_prime_ne_zero : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem padicInt_norm_le_iff_pow_dvd (x : ℤ_[p]) (n : ℕ) :
    ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ) ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem pow_mul_oneSubDivPow (k : ℕ) (a : ℤ_[p]) (h : (p : ℤ_[p]) ^ k ∣ 1 - a) :
    (p : ℤ_[p]) ^ k * oneSubDivPow p k a = 1 - a := by
  unfold oneSubDivPow
  rw [dif_pos h]
  exact h.choose_spec.symm

theorem oneSubDivPow_eq_of_pow_mul_eq (k : ℕ) (a c : ℤ_[p]) (h : (p : ℤ_[p]) ^ k * c = 1 - a) :
    oneSubDivPow p k a = c := by
  have hd : (p : ℤ_[p]) ^ k ∣ 1 - a := ⟨c, h.symm⟩
  exact mul_left_cancel₀ (pow_ne_zero k padicInt_prime_ne_zero) ((pow_mul_oneSubDivPow k a hd).trans h.symm)

theorem oneSubDivPow_one (k : ℕ) : oneSubDivPow p k 1 = 0 := oneSubDivPow_eq_of_pow_mul_eq k 1 0 (by simp)

theorem oneSubDivPow_mul (k : ℕ) (a b : ℤ_[p]) (ha : (p : ℤ_[p]) ^ k ∣ 1 - a)
    (hb : (p : ℤ_[p]) ^ k ∣ 1 - b) :
    oneSubDivPow p k (a * b) = oneSubDivPow p k a + a * oneSubDivPow p k b := by
  apply oneSubDivPow_eq_of_pow_mul_eq
  rw [mul_add, pow_mul_oneSubDivPow k a ha, mul_left_comm, pow_mul_oneSubDivPow k b hb]
  ring

theorem norm_oneSubDivPow (k : ℕ) (a : ℤ_[p]) (ha : (p : ℤ_[p]) ^ k ∣ 1 - a) :
    ‖oneSubDivPow p k a‖ = (p : ℝ) ^ k * ‖a - 1‖ := by
  have h := congrArg norm (pow_mul_oneSubDivPow k a ha)
  rw [norm_mul, norm_pow, PadicInt.norm_p, ← norm_neg (1 - a), neg_sub] at h
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]

theorem eventually_pow_dvd_one_sub (k : ℕ) : ∀ᶠ a in 𝓝 (1 : ℤ_[p]), (p : ℤ_[p]) ^ k ∣ 1 - a := by
  have hc : Tendsto (fun a : ℤ_[p] => ‖1 - a‖) (𝓝 1) (𝓝 0) := by
    have := ((continuous_const (y := (1 : ℤ_[p]))).sub continuous_id).norm.tendsto (1 : ℤ_[p])
    simpa using this
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  exact (hc.eventually (eventually_lt_nhds hpos)).mono fun a ha => (padicInt_norm_le_iff_pow_dvd _ k).1 ha.le

theorem tendsto_oneSubDivPow_nhds_one (k : ℕ) : Tendsto (oneSubDivPow p k) (𝓝 1) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_pow_dvd_one_sub k).mono fun a ha => (norm_oneSubDivPow k a ha).le) ?_
  have h1 : Tendsto (fun a : ℤ_[p] => ‖a - 1‖) (𝓝 1) (𝓝 0) := by
    have := (continuous_id.sub (continuous_const (y := (1 : ℤ_[p])))).norm.tendsto (1 : ℤ_[p])
    simpa using this
  simpa using (tendsto_const_nhds (x := (p : ℝ) ^ k)).mul h1

theorem padicInt_nhdsNE_one_neBot : (𝓝[≠] (1 : ℤ_[p])).NeBot := by
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h0 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => (1 : ℤ_[p]) + (p : ℤ_[p]) ^ (n + 1)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℤ_[p]))).add h0
    · simp [(Fact.out : p.Prime).ne_zero]
  exact ht.neBot

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
