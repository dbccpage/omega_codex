import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem two_le_prime_cast_real : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem norm_p_padicComplex₂ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem prime_mul_le_half_and_lt_one {t : ℝ} (h : t ≤ (p : ℝ) ^ (-2 : ℤ)) : p * t ≤ 1 / 2 ∧ t < 1 := by
  have h2 := two_le_prime_cast_real (p := p)
  have h0 : (0 : ℝ) < p := by linarith
  have e : (p : ℝ) ^ (-2 : ℤ) = 1 / p ^ 2 := by simp [zpow_neg, zpow_ofNat]
  rw [e, le_div_iff₀ (by positivity)] at h
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

theorem norm_eq_one_of_norm_sub_one_lt_one₂ {u : ℂ_[p]} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact this

theorem padicComplex_norm_add_le_of_le₆ {x y : ℂ_[p]} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_pow_sub_one_sub_mul_le_sq {u : ℂ_[p]} (h : ‖u‖ = 1) (n : ℕ) : ‖u ^ n - 1 - n * (u - 1)‖ ≤ ‖u - 1‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : u ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℂ_[p]) * (u - 1) = u * (u ^ n - 1 - n * (u - 1)) + n * (u - 1) ^ 2 := by
      push_cast; ring
    rw [e]
    refine padicComplex_norm_add_le_of_le₆ (by rw [norm_mul, h, one_mul]; exact ih) ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ n)

theorem norm_pow_sub_pow_le_norm_sub {u v : ℂ_[p]} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) : ‖u ^ n - v ^ n‖ ≤ ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + v ^ n * (u - v) := by ring
    rw [e]
    refine padicComplex_norm_add_le_of_le₆ (by rw [norm_mul, hu, one_mul]; exact ih) ?_
    rw [norm_mul, norm_pow, hv, one_pow, one_mul]

theorem norm_pow_sub_one_le_zpow_neg_two {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (n : ℕ) : ‖u ^ n - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have := norm_pow_sub_pow_le_norm_sub (norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one h).2) norm_one n
  rw [one_pow] at this
  exact this.trans h

theorem norm_mul_sub_one_le_zpow_neg_two {u v : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (h' : ‖v - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ‖u * v - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  rw [e]
  exact padicComplex_norm_add_le_of_le₆ (by rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one h).2, one_mul]; exact h') h

theorem norm_pow_pow_sub_one_le {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (k : ℕ) : ‖u ^ p ^ k - 1‖ ≤ ‖u - 1‖ * ((p : ℝ)⁻¹) ^ k := by
  have h0 : (0 : ℝ) < p := by linarith [two_le_prime_cast_real (p := p)]
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := prime_mul_le_half_and_lt_one (norm_pow_sub_one_le_zpow_neg_two h (p ^ k))
    rw [pow_succ, pow_mul]
    set v := u ^ p ^ k
    have e : v ^ p - 1 = (v ^ p - 1 - p * (v - 1)) + p * (v - 1) := by ring
    have : ‖v ^ p - 1‖ ≤ ‖v - 1‖ * (p : ℝ)⁻¹ := by
      rw [e]
      refine padicComplex_norm_add_le_of_le₆ ((norm_pow_sub_one_sub_mul_le_sq (norm_eq_one_of_norm_sub_one_lt_one₂ hb.2) p).trans ?_) (by rw [norm_mul, norm_p_padicComplex₂, mul_comm])
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [inv_eq_one_div, le_div_iff₀ h0]
      linarith [hb.1]
    refine this.trans ?_
    rw [pow_succ, ← mul_assoc]
    gcongr

theorem exists_norm_pow_sub_one_le_of_isIntegral {x : ℂ_[p]} (hi : IsIntegral ℚ_[p] x) (hx : ‖x‖ = 1) {ε : ℝ} (he : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖x ^ N - 1‖ ≤ ε := by
  let S : Submodule ℚ_[p] ℂ_[p] := Subalgebra.toSubmodule (Algebra.adjoin ℚ_[p] {x})
  haveI : FiniteDimensional ℚ_[p] S := Module.Finite.iff_fg.2 hi.fg_adjoin_singleton
  haveI : ProperSpace S := FiniteDimensional.proper ℚ_[p] S
  let f : ℕ → S := fun n => ⟨x ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℚ_[p] x) n⟩
  have hf : ∀ n, f n ∈ Metric.closedBall (0 : S) 1 := fun n => by
    rw [mem_closedBall_zero_iff]
    show ‖x ^ n‖ ≤ 1
    rw [norm_pow, hx, one_pow]
  obtain ⟨a, -, φ, hφ, hl⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hf
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.1 hl.cauchySeq ε he
  have h1 := hM (M + 1) (Nat.le_succ M)
  have h2 : φ M < φ (M + 1) := hφ (Nat.lt_succ_self M)
  refine ⟨φ (M + 1) - φ M, by omega, ?_⟩
  rw [dist_eq_norm] at h1
  have h3 : ‖x ^ φ (M + 1) - x ^ φ M‖ < ε := h1
  have e : x ^ φ (M + 1) - x ^ φ M = x ^ φ M * (x ^ (φ (M + 1) - φ M) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h2.le, mul_one]
  rw [e, norm_mul, norm_pow, hx, one_pow, one_mul] at h3
  exact h3.le

theorem exists_norm_pow_sub_one_le_zpow_neg_two {u : ℂ_[p]} (hu : ‖u‖ = 1) : ∃ N : ℕ, 0 < N ∧ ‖u ^ N - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
  have h0 : (0 : ℝ) < p := by linarith [two_le_prime_cast_real (p := p)]
  have he : (0 : ℝ) < (p : ℝ) ^ (-2 : ℤ) := by positivity
  have hd : DenseRange ((↑) : PadicAlgCl p → ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 hd u _ he
  rw [dist_eq_norm] at hy
  have hi : IsIntegral ℚ_[p] (y : ℂ_[p]) := by
    rw [PadicComplex.coe_eq]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) y).isIntegral.algebraMap
  have hx : ‖(y : ℂ_[p])‖ = 1 := by
    have h1 := (prime_mul_le_half_and_lt_one hy.le).2
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (y : ℂ_[p]) - u) (y := u)
      (by rw [hu, norm_sub_rev]; exact h1.ne)
    rw [sub_add_cancel, hu, norm_sub_rev, max_eq_right h1.le] at this
    exact this
  obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_le_of_isIntegral hi hx he
  refine ⟨N, hN, ?_⟩
  rw [← sub_add_sub_cancel _ ((y : ℂ_[p]) ^ N)]
  exact padicComplex_norm_add_le_of_le₆ ((norm_pow_sub_pow_le_norm_sub hu hx N).trans hy.le) h

def padicLogQuotient (u : ℂ_[p]) (k : ℕ) : ℂ_[p] := (u ^ p ^ k - 1) / p ^ k

theorem tendsto_mul_inv_p_pow_zero (c : ℝ) : Tendsto (fun k : ℕ => c * ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
  have h2 := two_le_prime_cast_real (p := p)
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).const_mul c
  rwa [mul_zero] at this

theorem norm_div_prime_pow_le₂ {x : ℂ_[p]} {c : ℝ} {k : ℕ} (h : ‖x‖ ≤ c * (((p : ℝ)⁻¹) ^ k) ^ 2) : ‖x / p ^ k‖ ≤ c * ((p : ℝ)⁻¹) ^ k := by
  have h0 : (0 : ℝ) < p := by linarith [two_le_prime_cast_real (p := p)]
  rw [norm_div, norm_pow, norm_p_padicComplex₂, div_le_iff₀ (by positivity), mul_assoc, ← sq]
  exact h

theorem norm_padicLogQuotient_succ_sub_le {u : ℂ_[p]} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)) (k : ℕ) :
    ‖padicLogQuotient u (k + 1) - padicLogQuotient u k‖ ≤ p * ‖u - 1‖ ^ 2 * ((p : ℝ)⁻¹) ^ k := by
  have h0 : (0 : ℝ) < p := by linarith [two_le_prime_cast_real (p := p)]
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : padicLogQuotient u (k + 1) - padicLogQuotient u k = (((u ^ p ^ k) ^ p - 1 - p * (u ^ p ^ k - 1)) / p) / p ^ k := by
    simp only [padicLogQuotient]
    rw [pow_succ p k, pow_mul]
    field_simp
    try ring
  rw [e]
  apply norm_div_prime_pow_le₂
  rw [norm_div, norm_p_padicComplex₂, div_inv_eq_mul, mul_comm, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ((norm_pow_sub_one_sub_mul_le_sq (norm_eq_one_of_norm_sub_one_lt_one₂ (prime_mul_le_half_and_lt_one (norm_pow_sub_one_le_zpow_neg_two h _)).2) p).trans ?_) h0.le
  gcongr
  exact norm_pow_pow_sub_one_le h k
end ProPGrothendieck.MeasureValuedCocycles
