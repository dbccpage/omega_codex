import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Iso
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]
  {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

theorem lin_map_add₂ (hL : Lin io β) (a b : Fin h → ℤ_[p]) : β (a + b) = β a + β b := by
  rw [hL (a + b), hL a, hL b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

theorem lin_map_zero (hL : Lin io β) : β 0 = 0 := by
  rw [hL 0]; simp

theorem lin_map_sub₂ (hL : Lin io β) (a b : Fin h → ℤ_[p]) : β (a - b) = β a - β b := by
  have e := lin_map_add₂ hL (a - b) b
  rw [sub_add_cancel] at e
  linear_combination -e

theorem linearBounds_constantCoeff_es (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  simp [es, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]

theorem addChar_eq_one_of_cong_zero {k : ℕ} (ψ : AddChar (Fin h → ℤ_[p]) CC) (hψ : ∀ a, ψ a ^ p ^ k = 1)
    {a : Fin h → ℤ_[p]} (ha : Cong k a 0) : ψ a = 1 := by
  have hb : ∀ i, ∃ c : ℤ_[p], a i - 0 = (p : ℤ_[p]) ^ k * c := fun i => ha i
  choose b hb using hb
  have e : a = (p ^ k) • b := by
    funext i
    have := hb i
    rw [sub_zero] at this
    simp [this, nsmul_eq_mul]
  rw [e, AddChar.map_nsmul_eq_pow]
  exact hψ b

theorem cong_zero_sub {k : ℕ} {a b : Fin h → ℤ_[p]} (ha : Cong k a 0) (hb : Cong k b 0) : Cong k (a - b) 0 := by
  intro i
  have := dvd_sub (ha i) (hb i)
  simpa using this

theorem cong_zero_of_sub {k : ℕ} {a b : Fin h → ℤ_[p]} (hab : Cong k (a - b) 0) (hb : Cong k b 0) : Cong k a 0 := by
  intro i
  have := dvd_add (hab i) (hb i)
  simpa using this

theorem mul_norm_ne_expConvergenceRadius (hL : Lin io β) {r : ℝ} (hr : 0 < r) {n : ℕ} {ζ : Fin n → Fin h → ℤ_[p]}
    (hS : Sys β r ζ) (a : Fin h → ℤ_[p]) : r * ‖β a‖ ≠ expConvergenceRadius p := by
  intro he
  obtain ⟨i, hi⟩ := hS.1 a
  obtain ⟨j, hj⟩ := hS.1 0
  rw [lin_map_zero hL, zero_sub, norm_neg] at hj
  by_cases hij : i = j
  · subst hij
    have h1 : ‖β a‖ ≤ max ‖β a - β (ζ i)‖ ‖β (ζ i)‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (β a - β (ζ i)) (β (ζ i))
    have h2 : r * ‖β a‖ ≤ max (r * ‖β a - β (ζ i)‖) (r * ‖β (ζ i)‖) := by
      rw [← mul_max_of_nonneg _ _ hr.le]; exact mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : max (r * ‖β a - β (ζ i)‖) (r * ‖β (ζ i)‖) < expConvergenceRadius p := max_lt hi hj
    linarith
  · have h0 := hS.2 i j hij
    have h1 : ‖β (ζ i) - β (ζ j)‖ ≤ max ‖β a - β (ζ i)‖ (max ‖β a‖ ‖β (ζ j)‖) := by
      have e : β (ζ i) - β (ζ j) = -(β a - β (ζ i)) + (β a + -β (ζ j)) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      refine max_le_max le_rfl ?_
      simpa using IsUltrametricDist.norm_add_le_max (β a) (-β (ζ j))
    have h2 : r * ‖β (ζ i) - β (ζ j)‖ ≤
        max (r * ‖β a - β (ζ i)‖) (max (r * ‖β a‖) (r * ‖β (ζ j)‖)) := by
      rw [← mul_max_of_nonneg _ _ hr.le, ← mul_max_of_nonneg _ _ hr.le]
      exact mul_le_mul_of_nonneg_left h1 hr.le
    have h3 : max (r * ‖β a - β (ζ i)‖) (max (r * ‖β a‖) (r * ‖β (ζ j)‖)) ≤ expConvergenceRadius p :=
      max_le hi.le (max_le he.le hj.le)
    linarith

theorem cong_zero_of_norm_lt_expConvergenceRadius {k : ℕ} {c r : ℝ} (hc : 0 < c) (hcb : ∀ a, c * ‖a‖ ≤ ‖β a‖) (hr : 0 < r)
    (hR : expConvergenceRadius p ≤ r * c * (p : ℝ) ^ (-(k : ℤ))) (a : Fin h → ℤ_[p])
    (ha : r * ‖β a‖ < expConvergenceRadius p) : Cong k a 0 := by
  intro i
  rw [Pi.zero_apply, sub_zero, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have h1 : ‖a i‖ ≤ ‖a‖ := norm_le_pi_norm a i
  have h2 : r * (c * ‖a‖) ≤ r * ‖β a‖ := mul_le_mul_of_nonneg_left (hcb a) hr.le
  have h4 : r * (c * ‖a‖) < r * (c * (p : ℝ) ^ (-(k : ℤ))) := by linarith
  have h5 : ‖a‖ < (p : ℝ) ^ (-(k : ℤ)) :=
    lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h4 hr.le) hc.le
  linarith

end
end AbsoluteGrothendieck.W72.Iso
