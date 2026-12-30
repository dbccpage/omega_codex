import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_padicComplex₅ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa using h

theorem norm_natCast_padicComplex_le_one (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one ℂ_[p] n

theorem padicComplex_norm_natCast_le_of_dvd (n : ℕ) (h : p ∣ n) : ‖(n : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, norm_prime_padicComplex₅]
  have h1 := norm_natCast_padicComplex_le_one (p := p) m
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  nlinarith

theorem one_add_pow_sub_linear_eq_sum_choose (u : ℂ_[p]) (q : ℕ) :
    (1 + u) ^ (q + 2) - 1 - ((q + 2 : ℕ) : ℂ_[p]) * u =
      ∑ i ∈ Finset.range (q + 1), u ^ (i + 2) * ((q + 2).choose (i + 2) : ℂ_[p]) := by
  rw [add_comm 1 u, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_one_right,
    zero_add, pow_one, Nat.cast_one]
  ring

theorem norm_one_add_pow_prime_sub_le (hp : p ≠ 2) (u : ℂ_[p]) (hu : ‖u‖ ≤ (p : ℝ)⁻¹) :
    ‖(1 + u) ^ p - 1 - (p : ℂ_[p]) * u‖ ≤ ‖u‖ ^ 2 * (p : ℝ)⁻¹ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hu1 : ‖u‖ ≤ 1 := hu.trans hr1
  have key := one_add_pow_sub_linear_eq_sum_choose (p := p) u q
  rw [← hq] at key
  rw [key]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_pow]
  rcases Nat.lt_or_ge i q with hiq | hiq
  · have hdvd : p ∣ p.choose (i + 2) :=
      (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have hc := padicComplex_norm_natCast_le_of_dvd (p := p) _ hdvd
    have hpow : ‖u‖ ^ (i + 2) ≤ ‖u‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) hu1 (by omega)
    exact mul_le_mul hpow hc (norm_nonneg _) (by positivity)
  · have hi' : i = q := by omega
    subst hi'
    rw [← hq, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    have e : ‖u‖ ^ p = ‖u‖ ^ 2 * ‖u‖ ^ i := by rw [← pow_add]; congr 1; omega
    have hq' : ‖u‖ ^ i ≤ ‖u‖ := by
      calc ‖u‖ ^ i ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hu1 hq1
        _ = ‖u‖ := pow_one _
    rw [e]
    exact mul_le_mul_of_nonneg_left (hq'.trans hu) (by positivity)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
