import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscSubgroup

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_one_pow_le_inv_p_of_root_of_unity {ξ : ℂ_[p]} {m : ℕ} (h : ξ ^ (p ^ m) = 1) :
    ‖ξ - 1‖ ≤ 1 ∧ ‖ξ - 1‖ ^ (p ^ m) ≤ (p : ℝ)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hN : 0 < p ^ m := pow_pos hp.pos m
  have hξ : ‖ξ‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  set t := ξ - 1 with ht
  have ht1 : ‖t‖ ≤ 1 := by
    calc ‖t‖ = ‖ξ + -1‖ := by rw [ht, sub_eq_add_neg]
      _ ≤ max ‖ξ‖ ‖(-1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max ξ (-1)
      _ = 1 := by rw [hξ, norm_neg, norm_one, max_self]
  refine ⟨ht1, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, p ^ m = M + 1 := ⟨p ^ m - 1, by omega⟩
  have hexp := add_pow t (1 : ℂ_[p]) (p ^ m)
  rw [show t + 1 = ξ by rw [ht]; ring, h, hM, Finset.sum_range_succ, Finset.sum_range_succ'] at hexp
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.choose_self] at hexp
  have hmid : ‖∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p])‖ ≤
      (p : ℝ)⁻¹ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [Finset.mem_range] at hk
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_pow hp (k := k + 1) (n := m) (by omega) (by omega)
    rw [← hM, hq, Nat.cast_mul, norm_mul, norm_mul, norm_pow, norm_prime_padicComplex₅]
    have h1 : ‖t‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1
    have h2 : ‖((q : ℕ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] q
    have h3 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    calc ‖t‖ ^ (k + 1) * ((p : ℝ)⁻¹ * ‖((q : ℕ) : ℂ_[p])‖) ≤ 1 * ((p : ℝ)⁻¹ * 1) := by
          gcongr
      _ = (p : ℝ)⁻¹ := by ring
  have htN : t ^ (M + 1) =
      -∑ k ∈ Finset.range M, t ^ (k + 1) * ((M + 1).choose (k + 1) : ℂ_[p]) := by
    linear_combination (-1 : ℂ_[p]) * hexp
  rw [hM, ← norm_pow, htN, norm_neg]
  exact hmid

theorem norm_pow_p_sub_one_le_max {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ 1) :
    ‖x ^ p - 1‖ ≤ max (‖x - 1‖ * (p : ℝ)⁻¹) (‖x - 1‖ ^ p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set u := x - 1 with hu
  have hx' : x = 1 + u := by rw [hu]; ring
  have key := one_add_pow_sub_linear_eq_sum_choose (p := p) u q
  rw [← hq] at key
  have e : x ^ p - 1 = (p : ℂ_[p]) * u + ((1 + u) ^ p - 1 - (p : ℂ_[p]) * u) := by
    rw [hx']; ring
  rw [e, key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_prime_padicComplex₅, mul_comm]; exact le_max_left _ _
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    rcases Nat.lt_or_ge i q with hiq | hiq
    · have hdvd : p ∣ p.choose (i + 2) :=
        (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
      have hc := padicComplex_norm_natCast_le_of_dvd (p := p) _ hdvd
      have hpow : ‖u‖ ^ (i + 2) ≤ ‖u‖ := pow_le_of_le_one (norm_nonneg _) hx (by omega)
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul hpow hc (norm_nonneg _) (norm_nonneg _)
    · have hi' : i = q := by omega
      rw [hi', ← hq, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
      exact le_max_right _ _

theorem pow_disc (j : ℕ) : ∀ {x : ℂ_[p]}, ‖x - 1‖ ≤ 1 →
    ‖x - 1‖ ^ (p ^ j) ≤ (p : ℝ)⁻¹ → ‖x ^ (p ^ j) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  induction j with
  | zero => intro x _ h; simpa using h
  | succ j ih =>
    intro x hx h
    have hs := norm_pow_p_sub_one_le_max hx
    have hn0 := norm_nonneg (x - 1)
    have hmax1 : max (‖x - 1‖ * (p : ℝ)⁻¹) (‖x - 1‖ ^ p) ≤ 1 :=
      max_le (by nlinarith) (pow_le_one₀ hn0 hx)
    have ht1 : ‖x ^ p - 1‖ ≤ 1 := hs.trans hmax1
    have e : x ^ (p ^ (j + 1)) = (x ^ p) ^ (p ^ j) := by rw [pow_succ', pow_mul]
    rw [e]
    refine ih ht1 ?_
    have hpj : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rcases le_total (‖x - 1‖ * (p : ℝ)⁻¹) (‖x - 1‖ ^ p) with hle | hle
    · rw [max_eq_right hle] at hs
      calc ‖x ^ p - 1‖ ^ (p ^ j) ≤ (‖x - 1‖ ^ p) ^ (p ^ j) :=
            pow_le_pow_left₀ (norm_nonneg _) hs _
        _ = ‖x - 1‖ ^ (p ^ (j + 1)) := by rw [← pow_mul, ← pow_succ']
        _ ≤ _ := h
    · rw [max_eq_left hle] at hs
      calc ‖x ^ p - 1‖ ^ (p ^ j) ≤ ‖x ^ p - 1‖ := pow_le_of_le_one (norm_nonneg _) ht1 hpj
        _ ≤ ‖x - 1‖ * (p : ℝ)⁻¹ := hs
        _ ≤ (p : ℝ)⁻¹ := by nlinarith

theorem root_disc (hp : p ≠ 2) {ω : ℂ_[p]} {n : ℕ} (hω : ω ^ (p ^ n) = 1)
    (hd : ‖ω - 1‖ ≤ (p : ℝ)⁻¹) : ω = 1 := by
  refine padicLogLimit_eq_zero hp hd ?_
  refine tendsto_nhds_unique (tendsto_padicLogSeq hp ω hd) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  show (0 : ℂ_[p]) = ((p : ℂ_[p]) ^ (n + j))⁻¹ * (ω ^ (p ^ (n + j)) - 1)
  rw [show p ^ (n + j) = p ^ n * p ^ j from pow_add p n j, pow_mul, hω, one_pow, sub_self,
    mul_zero]

theorem padicLogLimit_eq_sign_mul_key (hp : p ≠ 2) {ω g t : ℂ_[p]} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hω : ∃ n : ℕ, ω ^ (p ^ n) = 1) (hg : ‖g - 1‖ ≤ (p : ℝ)⁻¹) (ht : ‖t - 1‖ ≤ (p : ℝ)⁻¹)
    (h : ω * g ^ e = t) : padicLogLimit p g = (e : ℂ_[p]) * padicLogLimit p t := by
  obtain ⟨n, hn⟩ := hω
  have hge : ‖g ^ e - 1‖ ≤ (p : ℝ)⁻¹ := by
    rcases he with rfl | rfl
    · simpa using hg
    · rw [zpow_neg_one]; exact norm_inv_sub_one_le_inv_prime hg
  have hge0 : g ^ e ≠ 0 := ne_zero_of_mem_principal_disc hge
  have hωe : ω = t / g ^ e := by rw [← h, mul_div_assoc, div_self hge0, mul_one]
  have hωd : ‖ω - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hωe, norm_div_sub_one_eq_norm_sub ht hge]
    have e2 : t - g ^ e = (t - 1) + -(g ^ e - 1) := by ring
    rw [e2]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht (by rw [norm_neg]; exact hge))
  rw [root_disc hp hn hωd, one_mul] at h
  rcases he with rfl | rfl
  · rw [zpow_one] at h; rw [h]; simp
  · rw [zpow_neg_one] at h
    have hg0 : g ≠ 0 := ne_zero_of_mem_principal_disc hg
    have hm := padicLogLimit_mul hp g g⁻¹ hg (norm_inv_sub_one_le_inv_prime hg)
    rw [mul_inv_cancel₀ hg0, padicLogLimit_one hp, h] at hm
    push_cast
    linear_combination (-1 : ℂ_[p]) * hm

theorem padicLogLimit_smul_div (hp : p ≠ 2) (σ : padicInertiaSubgroup p) {u : ℂ_[p]} (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖σ • u / u - 1‖ ≤ (p : ℝ)⁻¹ ∧
      padicLogLimit p (σ • u / u) = σ • padicLogLimit p u - padicLogLimit p u := by
  have hσu : ‖σ • u - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [← inertia_smul_one_padicComplex σ, ← inertia_smul_sub_padicComplex, norm_inertia_smul_padicComplex]; exact hu
  have hd : ‖σ • u / u - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_div_sub_one_eq_norm_sub hσu hu]
    have e2 : σ • u - u = (σ • u - 1) + -(u - 1) := by ring
    rw [e2]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hσu (by rw [norm_neg]; exact hu))
  refine ⟨hd, ?_⟩
  have hu0 : u ≠ 0 := ne_zero_of_mem_principal_disc hu
  have hm := padicLogLimit_mul hp (σ • u / u) u hd hu
  rw [div_mul_cancel₀ _ hu0, ← padicLogLimit_smul hp σ hu] at hm
  linear_combination -hm

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
