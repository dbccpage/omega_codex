import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FourierInversion

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem two_le_prime_real : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem rho_radius_pos (k : ℕ) : 0 < torsionPointRadius p k := by
  unfold torsionPointRadius
  have := two_le_prime_real p
  positivity

theorem rho_radius_le_one (k : ℕ) : torsionPointRadius p k ≤ 1 := by
  unfold torsionPointRadius
  have h2 := two_le_prime_real p
  refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
  have : 0 < (p : ℝ) ^ (k + 1) * ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le

theorem inv_le_torsionPointRadius_pow_key (k : ℕ) : (p : ℝ)⁻¹ ≤ torsionPointRadius p k ^ (p ^ k) := by
  unfold torsionPointRadius
  have h2 := two_le_prime_real p
  have hp0 : (0 : ℝ) ≤ p := by linarith
  rw [← Real.rpow_mul_natCast hp0, ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have ha : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have hb : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  push_cast
  rw [pow_succ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have h3 : (p : ℝ) ^ k ≤ (p : ℝ) ^ k * ((p : ℝ) * ((p : ℝ) - 1)) :=
    le_mul_of_one_le_right ha.le h1
  nlinarith

theorem norm_choose_prime_pow_le_inv {k m : ℕ} (hm0 : 0 < m) (hm : m < p ^ k) :
    ‖(((p ^ k).choose m : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_pow hm0.ne' hm.ne
  rw [hc, Nat.cast_mul, norm_mul, norm_prime_padicComplex₆]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem norm_torsion_point_le_rho {k : ℕ} {t : ℂ_[p]} (ht : (1 + t) ^ (p ^ k) = 1) :
    ‖t‖ ≤ torsionPointRadius p k := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have h1 : ‖1 + t‖ = 1 := norm_rootOfUnity_padicComplex p hN ht
  have ht1 : ‖t‖ ≤ 1 := by
    have : t = (1 + t) + (-1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h1, norm_neg, norm_one, max_self]
  have hsum := ht
  rw [add_comm, add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hN] at hsum
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.choose_self, tsub_self] at hsum
  have htN : t ^ (p ^ k) = -∑ m ∈ Finset.Ico 1 (p ^ k), t ^ m * ((p ^ k).choose m : ℂ_[p]) := by
    linear_combination hsum
  have hle : ‖t‖ ^ (p ^ k) ≤ (p : ℝ)⁻¹ := by
    rw [← norm_pow, htN, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
    rw [norm_mul, norm_pow]
    calc ‖t‖ ^ m * ‖((p ^ k).choose m : ℂ_[p])‖ ≤ 1 * (p : ℝ)⁻¹ :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) ht1) (norm_choose_prime_pow_le_inv p hm1 hm2)
            (norm_nonneg _) zero_le_one
      _ = (p : ℝ)⁻¹ := one_mul _
  exact le_of_pow_le_pow_left₀ hN.ne' (rho_radius_pos p k).le ((hle.trans (inv_le_torsionPointRadius_pow_key p k)))

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
