import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.TiltCocycles

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem p_one_le : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le

theorem zpow_mono {a b : ℤ} (hab : a ≤ b) : (p : ℝ) ^ a ≤ (p : ℝ) ^ b :=
  zpow_le_zpow_right₀ p_one_le hab

theorem natCast_prime_zpow_nonneg (a : ℤ) : (0 : ℝ) ≤ (p : ℝ) ^ a := zpow_nonneg (by positivity) a

theorem deg_le_of_mem {L L1 L2 : Fin h →₀ ℕ} (hq : L1 + L2 = L) :
    L1.degree ≤ L.degree ∧ L2.degree ≤ L.degree := by
  rw [← hq, map_add]
  omega

variable (p) in
def smallSeriesIdeal (K m : ℕ) : Ideal (padicIntMvPowerSeries p h) where
  carrier := {f | ∀ L : Fin h →₀ ℕ, (L.degree < m → coeff L f = 0) ∧
    ‖coeff L f‖ ≤ (p : ℝ) ^ ((L.degree : ℤ) - m - K)}
  add_mem' := by
    intro f g hf hg L
    refine ⟨fun hL => by rw [map_add, (hf L).1 hL, (hg L).1 hL, add_zero], ?_⟩
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf L).2 (hg L).2)
  zero_mem' := by
    intro L
    refine ⟨fun _ => by simp, ?_⟩
    rw [map_zero, norm_zero]
    exact natCast_prime_zpow_nonneg _
  smul_mem' := by
    intro c f hf L
    rw [smul_eq_mul, coeff_mul]
    refine ⟨fun hL => Finset.sum_eq_zero fun q hq => ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [(hf q.2).1 (lt_of_le_of_lt (deg_le_of_mem hq).2 hL), mul_zero]
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (natCast_prime_zpow_nonneg _) fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
        ((hf q.2).2.trans (zpow_mono ?_))
      have := (deg_le_of_mem hq).2
      omega

theorem smallSeriesIdeal_mem {K m : ℕ} {f : padicIntMvPowerSeries p h} :
    f ∈ smallSeriesIdeal p K m ↔ ∀ L : Fin h →₀ ℕ, (L.degree < m → coeff L f = 0) ∧
      ‖coeff L f‖ ≤ (p : ℝ) ^ ((L.degree : ℤ) - m - K) := Iff.rfl

theorem smallSeriesIdeal_mul {K1 m1 K2 m2 : ℕ} {f g : padicIntMvPowerSeries p h} (hf : f ∈ smallSeriesIdeal p K1 m1)
    (hg : g ∈ smallSeriesIdeal p K2 m2) : f * g ∈ smallSeriesIdeal p (K1 + K2) (m1 + m2) := by
  intro L
  rw [coeff_mul]
  refine ⟨fun hL => Finset.sum_eq_zero fun q hq => ?_, ?_⟩
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hd : q.1.degree + q.2.degree = L.degree := by rw [← hq, map_add]
    rcases lt_or_ge q.1.degree m1 with h1 | h1
    · rw [(hf q.1).1 h1, zero_mul]
    · rw [(hg q.2).1 (by omega), mul_zero]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (natCast_prime_zpow_nonneg _) fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hd : q.1.degree + q.2.degree = L.degree := by rw [← hq, map_add]
    rw [norm_mul]
    refine (mul_le_mul (hf q.1).2 (hg q.2).2 (norm_nonneg _) (natCast_prime_zpow_nonneg _)).trans
      (le_of_eq ?_)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [← zpow_add₀ hp0]
    congr 1
    rw [← hd]
    push_cast
    ring

theorem smallSeriesIdeal_mono {K m K' m' : ℕ} (hK : K' ≤ K) (hm : m' ≤ m) :
    smallSeriesIdeal p (h := h) K m ≤ smallSeriesIdeal p K' m' := by
  intro f hf L
  refine ⟨fun hL => (hf L).1 (lt_of_lt_of_le hL hm), (hf L).2.trans (zpow_mono ?_)⟩
  push_cast
  omega

theorem smallSeriesIdeal_shift {K m : ℕ} : smallSeriesIdeal p (h := h) K (m + 1) ≤ smallSeriesIdeal p (K + 1) m := by
  intro f hf L
  refine ⟨fun hL => (hf L).1 (by omega), (hf L).2.trans (le_of_eq ?_)⟩
  congr 1
  push_cast
  ring

theorem smallSeriesIdeal_unshift {K m : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ smallSeriesIdeal p (K + 1) m)
    (h0 : ∀ L : Fin h →₀ ℕ, L.degree < m + 1 → coeff L f = 0) : f ∈ smallSeriesIdeal p K (m + 1) := by
  intro L
  refine ⟨h0 L, (hf L).2.trans (le_of_eq ?_)⟩
  congr 1
  push_cast
  ring

theorem smallSeriesIdeal_top (f : padicIntMvPowerSeries p h) : f ∈ smallSeriesIdeal p 0 0 := by
  intro L
  refine ⟨fun hL => absurd hL (Nat.not_lt_zero _), ?_⟩
  refine (PadicInt.norm_le_one _).trans ?_
  apply one_le_zpow₀ p_one_le
  simp

theorem smallSeriesIdeal_const0 {f : padicIntMvPowerSeries p h} (hf : constantCoeff f = 0) : f ∈ smallSeriesIdeal p 0 1 := by
  intro L
  refine ⟨fun hL => ?_, ?_⟩
  · have : L = 0 := by
      have h0 : L.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff L).1 h0
    rw [this, coeff_zero_eq_constantCoeff_apply, hf]
  · rcases Nat.eq_zero_or_pos L.degree with h0 | h0
    · have : L = 0 := (Finsupp.degree_eq_zero_iff L).1 h0
      rw [this, coeff_zero_eq_constantCoeff_apply, hf, norm_zero]
      exact natCast_prime_zpow_nonneg _
    · refine (PadicInt.norm_le_one _).trans ?_
      apply one_le_zpow₀ p_one_le
      push_cast
      omega

theorem smallSeriesIdeal_X (i : Fin h) : (X i : padicIntMvPowerSeries p h) ∈ smallSeriesIdeal p 0 1 :=
  smallSeriesIdeal_const0 (by simp)

theorem smallSeriesIdeal_p : (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) ∈ smallSeriesIdeal p 1 0 := by
  intro L
  refine ⟨fun hL => absurd hL (Nat.not_lt_zero _), ?_⟩
  rw [coeff_C]
  split_ifs with hL
  · rw [hL, PadicInt.norm_p]
    simp
  · rw [norm_zero]; exact natCast_prime_zpow_nonneg _

theorem smallSeriesIdeal_pow {K m : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ smallSeriesIdeal p K m) (n : ℕ) :
    f ^ n ∈ smallSeriesIdeal p (n * K) (n * m) := by
  induction n with
  | zero => simpa using smallSeriesIdeal_top (p := p) (1 : padicIntMvPowerSeries p h)
  | succ n ih =>
    rw [pow_succ]
    have := smallSeriesIdeal_mul ih hf
    rwa [show n * K + K = (n + 1) * K by ring, show n * m + m = (n + 1) * m by ring] at this

theorem maxIdeal_pow_le_smallSeriesIdeal (K : ℕ) : padicSeriesMaximalIdeal p h ^ K ≤ smallSeriesIdeal p K 0 := by
  induction K with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    intro f _
    exact smallSeriesIdeal_top f
  | succ K ih =>
    rw [pow_succ, Ideal.mul_le]
    have hmm : padicSeriesMaximalIdeal p h ≤ smallSeriesIdeal p 1 0 := by
      unfold padicSeriesMaximalIdeal
      rw [Ideal.span_le]
      rintro f (rfl | ⟨i, rfl⟩)
      · exact smallSeriesIdeal_p
      · exact smallSeriesIdeal_shift (smallSeriesIdeal_X i)
    intro f hf g hg
    exact smallSeriesIdeal_mul (ih hf) (hmm hg)

theorem smallSeriesIdeal_pow_sub {K : ℕ} {a b : padicIntMvPowerSeries p h} (hab : a - b ∈ smallSeriesIdeal p K 1)
    (ha : a ∈ smallSeriesIdeal p 0 1) (hb : b ∈ smallSeriesIdeal p 0 1) (n : ℕ) :
    a ^ n - b ^ n ∈ smallSeriesIdeal p K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine add_mem ?_ ?_
    · have := smallSeriesIdeal_mul ha ih
      rwa [zero_add, add_comm] at this
    · have := smallSeriesIdeal_mul hab (smallSeriesIdeal_pow hb n)
      rwa [mul_zero, add_zero, mul_one, add_comm 1 n] at this

theorem smallSeriesIdeal_prod_pow (b : Fin h → padicIntMvPowerSeries p h) (hb : ∀ k, b k ∈ smallSeriesIdeal p 0 1)
    (M : Fin h →₀ ℕ) (s : Finset (Fin h)) : ∏ l ∈ s, b l ^ M l ∈ smallSeriesIdeal p 0 (∑ l ∈ s, M l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smallSeriesIdeal_top (p := p) (1 : padicIntMvPowerSeries p h)
  | insert l s hl ih2 =>
    rw [Finset.prod_insert hl, Finset.sum_insert hl]
    have := smallSeriesIdeal_mul (smallSeriesIdeal_pow (hb l) (M l)) ih2
    rwa [mul_zero, zero_add, mul_one] at this

theorem smallSeriesIdeal_prod_sub {K : ℕ} (a b : Fin h → padicIntMvPowerSeries p h) (hab : ∀ k, a k - b k ∈ smallSeriesIdeal p K 1)
    (ha : ∀ k, a k ∈ smallSeriesIdeal p 0 1) (hb : ∀ k, b k ∈ smallSeriesIdeal p 0 1) (M : Fin h →₀ ℕ)
    (s : Finset (Fin h)) :
    (∏ k ∈ s, a k ^ M k) - ∏ k ∈ s, b k ^ M k ∈ smallSeriesIdeal p K (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    have e : a k ^ M k * ∏ l ∈ s, a l ^ M l - b k ^ M k * ∏ l ∈ s, b l ^ M l =
        a k ^ M k * ((∏ l ∈ s, a l ^ M l) - ∏ l ∈ s, b l ^ M l) +
          (a k ^ M k - b k ^ M k) * ∏ l ∈ s, b l ^ M l := by ring
    rw [e]
    refine add_mem ?_ ?_
    · have := smallSeriesIdeal_mul (smallSeriesIdeal_pow (ha k) (M k)) ih
      rwa [mul_zero, zero_add, mul_one] at this
    · have hB := smallSeriesIdeal_prod_pow b hb M s
      have := smallSeriesIdeal_mul (smallSeriesIdeal_pow_sub (hab k) (ha k) (hb k) (M k)) hB
      rwa [add_zero] at this

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
