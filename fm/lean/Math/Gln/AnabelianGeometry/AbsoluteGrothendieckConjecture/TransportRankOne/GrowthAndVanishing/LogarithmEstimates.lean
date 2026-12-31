import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.WeightedBounds

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem prime_real_cast_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem levelRadius_mono {n k : ℕ} (hnk : n ≤ k) : torsionPointRadius p n ≤ torsionPointRadius p k := by
  unfold torsionPointRadius
  have h2 := two_le_prime_real p
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have hb : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hb.le)
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem levelRadius_pow_eq_inv (n : ℕ) : torsionPointRadius p n ^ (p ^ (n + 1) * (p - 1)) = (p : ℝ)⁻¹ := by
  unfold torsionPointRadius
  have h2 := two_le_prime_real p
  have hb : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← Real.rpow_mul_natCast (by linarith), ← Real.rpow_neg_one]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub (Fact.out : p.Prime).one_le]
  push_cast
  field_simp

theorem torsionPointRadius_pow_le_key (n : ℕ) {l : ℕ} (hl : l ≠ 0) : torsionPointRadius p n ^ l ≤ (p : ℝ) ^ (n + 1) * ‖(l : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have h2 := two_le_prime_real p
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hl p hp.ne_one
  have hm1 : ‖(m : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hm0 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero p)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, hm1, mul_one, norm_pow, norm_prime_padicComplex₆]
  rcases le_total v (n + 1) with hv | hv
  · refine (pow_le_one₀ (rho_radius_pos p n).le (rho_radius_le_one p n)).trans ?_
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by linarith) hv
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hv
    have h1 : p ^ (n + 1) * (p - 1) * t ≤ p ^ (n + 1 + t) * m := by
      rw [pow_add p (n + 1) t, mul_assoc, mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      calc (p - 1) * t ≤ p * t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ p ^ t := Nat.mul_le_pow hp.ne_one t
        _ ≤ p ^ t * m := Nat.le_mul_of_pos_right _ hm0
    refine (pow_le_pow_of_le_one (rho_radius_pos p n).le (rho_radius_le_one p n) h1).trans ?_
    rw [pow_mul, levelRadius_pow_eq_inv, pow_add ((p : ℝ)⁻¹), ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by positivity), one_pow, one_mul]

theorem prod_radius_pow_single (r : ℝ) (i : Fin h) (l : ℕ) : ∏ m, r ^ (Finsupp.single i l : Fin h →₀ ℕ) m = r ^ l := by
  rw [← finsupp_prod_const_pow_eq_prod]
  exact Finsupp.prod_single_index (h := fun (_ : Fin h) (e : ℕ) => r ^ e) (pow_zero _)

theorem W_log (n : ℕ) (i : Fin h) : hasWeightedCoeffBound₂ (torsionPointRadius p n) ((p : ℝ) ^ (n + 1)) (logOneAddX₂ p i) := by
  intro I
  change ‖logOneAddX₂ p i I‖ * _ ≤ _
  unfold logOneAddX₂
  split_ifs with hI
  · have hl : I i ≠ 0 := hI.2.ne'
    have hn : 0 < ‖((I i : ℕ) : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hl)
    have e : ∏ m, torsionPointRadius p n ^ I m = torsionPointRadius p n ^ I i := by
      rw [← prod_radius_pow_single (torsionPointRadius p n) i (I i), ← hI.1]
    rw [e, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div_mul_eq_div, div_le_iff₀ hn]
    exact torsionPointRadius_pow_le_key n hl
  · rw [norm_zero, zero_mul]; positivity

theorem hasWeightedCoeffBound_monomial (r : ℝ) (hr : 0 < r) (i : Fin h) (l : ℕ) (a : ℂ_[p]) :
    hasWeightedCoeffBound₂ r (‖a‖ * r ^ l) (C a * X i ^ l : padicComplexPowerSeries p h) := by
  classical
  intro I
  rw [C_mul_X_pow_eq_monomial_single, coeff_monomial]
  split_ifs with hI
  · rw [hI, prod_radius_pow_single]
  · rw [norm_zero, zero_mul]; positivity

theorem weightedBound_torsionIdealGen (n k : ℕ) (i : Fin h) :
    hasWeightedCoeffBound₂ (torsionPointRadius p n) ((p : ℝ) ^ (n + 1) * (p : ℝ)⁻¹ ^ k) (torsionIdealGen p k i) := by
  have hρ := rho_radius_pos p n
  have e : torsionIdealGen p k i = ∑ l ∈ Finset.range (p ^ k),
      (C (((p ^ k).choose (l + 1) : ℕ) : ℂ_[p]) * X i ^ (l + 1) : padicComplexPowerSeries p h) := by
    rw [torsionIdealGen, add_comm, add_pow, Finset.sum_range_succ']
    simp [mul_comm]
  rw [e]
  refine hasWeightedCoeffBound_sum hρ (by positivity) _ fun l => hasWeightedCoeffBound_of_le (hasWeightedCoeffBound_monomial _ hρ i _ _) ?_
  obtain ⟨N, hN⟩ : ∃ N, p ^ k = N + 1 := ⟨p ^ k - 1, by
    have := pow_pos (Fact.out : p.Prime).pos k; omega⟩
  have e2 : ((p ^ k).choose (l + 1)) * (l + 1) = p ^ k * N.choose l := by
    rw [hN]; exact (Nat.add_one_mul_choose_eq N l).symm
  have e3 : ‖(((p ^ k).choose (l + 1) : ℕ) : ℂ_[p])‖ * ‖((l + 1 : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ k := by
    rw [← norm_mul, ← Nat.cast_mul, e2, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, norm_prime_padicComplex₆]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)
  calc _ ≤ ‖(((p ^ k).choose (l + 1) : ℕ) : ℂ_[p])‖ * ((p : ℝ) ^ (n + 1) * ‖((l + 1 : ℕ) : ℂ_[p])‖) :=
        mul_le_mul_of_nonneg_left (torsionPointRadius_pow_le_key n (Nat.succ_ne_zero l)) (norm_nonneg _)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left e3 (by positivity)

theorem hasWeightedCoeffBound_of_vanishesToOrderAtTorsion {n k j : ℕ} (hnk : n ≤ k) {c : ℝ} {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) (hv : vanishesToOrderAtTorsion p k j f)
    (hc : hasWeightedCoeffBound₂ (torsionPointRadius p k) c f) :
    hasWeightedCoeffBound₂ (torsionPointRadius p n) (((p : ℝ) ^ (n + 1) * (p : ℝ)⁻¹ ^ k) ^ j * ((p : ℝ) ^ j * c)) f := by
  have hρ := rho_radius_pos p n
  have hc0 := hasWeightedCoeffBound_nonneg (rho_radius_pos p k) hc
  obtain ⟨ι, _, β, g, hβ, hg, e⟩ := Ideal_thm p h k j f (hf _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ k)) hv
  rw [e]
  refine hasWeightedCoeffBound_sum hρ (by positivity) _ fun t => hasWeightedCoeffBound_mul hρ ?_ ?_
  · have := hasWeightedCoeffBound_prod hρ Finset.univ fun m : Fin h => hasWeightedCoeffBound_pow hρ (weightedBound_torsionIdealGen n k m) (β t m)
    rwa [Finset.prod_pow_eq_pow_sum, hβ t] at this
  · refine W_rad hρ (levelRadius_mono hnk) fun I => (norm_coeff_mul_prod_le_gaussNorm p (hg t).1 I).trans ((hg t).2.trans ?_)
    exact mul_le_mul_of_nonneg_left (polyradiusGaussNorm_le_of_coeff_le p hc0 hc) (by positivity)

end
end AbsoluteGrothendieck.TransportRankOne.Div
