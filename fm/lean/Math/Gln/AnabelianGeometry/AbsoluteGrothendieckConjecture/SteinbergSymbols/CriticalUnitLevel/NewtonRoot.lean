import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.BinomialEstimate
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

theorem exists_pow_prime_eq_one_sub_near_one {ρ : ℝ} {e : ℕ} {ζ : K} (B : Base p K ρ e ζ) (n : ℕ) (x : K) (hn : 1 ≤ n)
    (hx : ‖x‖ ≤ ρ ^ (p * e + n)) : ∃ s : K, s ^ p = 1 - x ∧ ‖s - 1‖ ≤ ρ ^ (e + n) := by
  have hp1 : 1 < p := hp.out.one_lt
  obtain ⟨π, hπ⟩ := B.unif
  set R := ρ ^ (e + n) with hRdef
  have hR0 : 0 < R := pow_pos B.pos _
  have hR1 : R < 1 := pow_lt_one₀ B.pos.le B.lt (by omega)
  set μ : K := (ζ - 1) * π ^ n
  have hμ : ‖μ‖ = R := by rw [norm_mul, norm_pow, B.zeta, hπ, ← pow_add]
  have hμ0 : μ ≠ 0 := by intro h; rw [h, norm_zero] at hμ; exact hR0.ne' hμ.symm
  have hpn := norm_natCast_prime_eq_pow_mul_pred B
  have hp0 := natCast_prime_ne_zero_of_base B
  have hpos : 0 < ‖(p : K)‖ := norm_pos_iff.2 hp0
  have hsplit : ρ ^ (p * e + n) = ‖(p : K)‖ * R := by
    rw [hpn, hRdef, ← pow_add]; congr 1
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  set g : K → ℝ := fun t => ‖(1 + μ * t) ^ p - (1 - x)‖
  have hg : Continuous g := by fun_prop
  obtain ⟨t0, ht0, hmin⟩ := B.cpt.exists_isMinOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hg.continuousOn
  have hmin' := isMinOn_iff.1 hmin
  have ha0 : ‖μ * t0‖ ≤ R := by
    rw [norm_mul, hμ]
    have : ‖t0‖ ≤ 1 := by simpa using ht0
    calc R * ‖t0‖ ≤ R * 1 := mul_le_mul_of_nonneg_left this hR0.le
      _ = R := mul_one _
  by_cases hG : (1 + μ * t0) ^ p - (1 - x) = 0
  · exact ⟨1 + μ * t0, sub_eq_zero.1 hG, by rw [add_sub_cancel_left]; exact ha0⟩
  exfalso
  set a0 := μ * t0
  set G := (1 + a0) ^ p - (1 - x)
  have hG0 : 0 < ‖G‖ := norm_pos_iff.2 hG
  have hG1 : ‖G‖ ≤ ‖x‖ := by
    have := hmin' 0 (Metric.mem_closedBall_self zero_le_one)
    simpa [g] using this
  set a1 := a0 - G / p
  have hGp : ‖G / p‖ ≤ R := by
    rw [norm_div, div_le_iff₀ hpos, mul_comm, ← hsplit]; exact hG1.trans hx
  have ha1 : ‖a1‖ ≤ R := (SteinbergSymbolBasics.norm_sub_le _ _).trans (max_le ha0 hGp)
  have hd : a1 - a0 = -(G / p) := by simp only [a1]; ring
  have hpa : (p : K) * (a1 - a0) = -G := by rw [hd, mul_neg, mul_div_cancel₀ _ hp0]
  have hval : (1 + a1) ^ p - (1 - x) = (1 + a1) ^ p - (1 + a0) ^ p - p * (a1 - a0) := by
    rw [hpa]; simp only [G]; ring
  have hb := norm_one_add_pow_sub_sub_linear_le (p := p) hR1.le ha1 ha0
  rw [← hval] at hb
  have hmax : max (‖(p : K)‖ * R) (R ^ (p - 1)) < ‖(p : K)‖ := by
    refine max_lt ?_ ?_
    · calc ‖(p : K)‖ * R < ‖(p : K)‖ * 1 := mul_lt_mul_of_pos_left hR1 hpos
        _ = _ := mul_one _
    · rw [hpn, hRdef, ← pow_mul]
      exact pow_lt_pow_right_of_lt_one₀ B.pos B.lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hlt : ‖(1 + a1) ^ p - (1 - x)‖ < ‖G‖ := by
    calc _ ≤ ‖a1 - a0‖ * max (‖(p : K)‖ * R) (R ^ (p - 1)) := hb
      _ < ‖a1 - a0‖ * ‖(p : K)‖ := by
          refine mul_lt_mul_of_pos_left hmax ?_
          rw [hd, norm_neg, norm_div]; exact div_pos hG0 hpos
      _ = ‖G‖ := by rw [hd, norm_neg, norm_div, div_mul_cancel₀ _ hpos.ne']
  have ht1 : a1 / μ ∈ Metric.closedBall (0 : K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, hμ, div_le_one hR0]; exact ha1
  have := hmin' _ ht1
  simp only [g, mul_div_cancel₀ _ hμ0] at this
  linarith

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
