import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.CocycleExtension

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem zpow_ne_expConvergenceRadius_mul_zpow (hp3 : 3 ≤ p) (m k : ℤ) : (p : ℝ) ^ m ≠ expConvergenceRadius p * (p : ℝ) ^ k := by
  intro h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  unfold expConvergenceRadius at h
  simp only [← Real.rpow_intCast] at h
  rw [← Real.rpow_add hp0, Real.rpow_right_inj hp0 hp1.ne'] at h
  have hq : ((k : ℝ) - m) * ((p : ℝ) - 1) = 1 := by
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp at h
    linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - m := by nlinarith
  have hk2 : (k : ℝ) - m < 1 := by nlinarith
  have a1 : (0 : ℤ) < k - m := by exact_mod_cast hk1
  have a2 : k - m < 1 := by exact_mod_cast hk2
  omega

theorem norm_algebraMap_padic_eq_zpow (q : ℚ_[p]) (hq : q ≠ 0) :
    ∃ m : ℤ, ‖algebraMap ℚ_[p] ℂ_[p] q‖ = (p : ℝ) ^ m :=
  ⟨-q.valuation, by rw [padicComplex_norm_algebraMap, Padic.norm_eq_zpow_neg_valuation hq]⟩

theorem avoids_omega_of_norm_ne (hp3 : 3 ≤ p) (δ : ℂ_[p]) (hδ1 : ∀ k : ℤ, ‖δ‖ ≠ (p : ℝ) ^ k)
    (hδ2 : ∀ k : ℤ, ‖δ‖ ≠ expConvergenceRadius p * (p : ℝ) ^ k) : AvoidsExpRadiusMulPrimePowers p 1 (cocycleExtLinearForm δ) := by
  intro a k h
  have h' : ‖algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1)‖ =
      expConvergenceRadius p * (p : ℝ) ^ k := h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hom : 0 < expConvergenceRadius p * (p : ℝ) ^ k := by unfold expConvergenceRadius; positivity
  by_cases h1 : a 1 = 0
  · rw [h1, map_zero, mul_zero, add_zero] at h'
    by_cases h0 : a 0 = 0
    · rw [h0, map_zero, norm_zero] at h'
      linarith
    · obtain ⟨m, hm⟩ := norm_algebraMap_padic_eq_zpow (a 0) h0
      exact zpow_ne_expConvergenceRadius_mul_zpow hp3 m k (hm ▸ h')
  · obtain ⟨m1, hm1⟩ := norm_algebraMap_padic_eq_zpow (a 1) h1
    have hne1 : algebraMap ℚ_[p] ℂ_[p] (a 1) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).2 h1
    have e : algebraMap ℚ_[p] ℂ_[p] (a 0) + δ * algebraMap ℚ_[p] ℂ_[p] (a 1) =
        algebraMap ℚ_[p] ℂ_[p] (a 1) * (δ + algebraMap ℚ_[p] ℂ_[p] (a 0 / a 1)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [e, norm_mul, hm1] at h'
    have hpk : (0 : ℝ) < (p : ℝ) ^ m1 := by positivity
    have hδk : ∀ x : ℝ, (p : ℝ) ^ m1 * ‖δ‖ = x → ‖δ‖ = x / (p : ℝ) ^ m1 := fun x hx => by
      rw [← hx]; field_simp
    have hfin : (p : ℝ) ^ m1 * ‖δ‖ = expConvergenceRadius p * (p : ℝ) ^ k → False := fun hx => by
      apply hδ2 (k - m1)
      rw [hδk _ hx, zpow_sub₀ hp0.ne']
      field_simp
    by_cases h0 : a 0 = 0
    · rw [h0, zero_div, map_zero, add_zero] at h'
      exact hfin h'
    · obtain ⟨m2, hm2⟩ := norm_algebraMap_padic_eq_zpow (a 0 / a 1) (div_ne_zero h0 h1)
      have hne : ‖δ‖ ≠ ‖algebraMap ℚ_[p] ℂ_[p] (a 0 / a 1)‖ := by rw [hm2]; exact hδ1 m2
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne] at h'
      rcases max_choice ‖δ‖ ‖algebraMap ℚ_[p] ℂ_[p] (a 0 / a 1)‖ with hmx | hmx <;>
        rw [hmx] at h'
      · exact hfin h'
      · rw [hm2, ← zpow_add₀ hp0.ne'] at h'
        exact zpow_ne_expConvergenceRadius_mul_zpow hp3 _ k h'

theorem norm_ne_of_avoidsOmegaPowers (δ : ℂ_[p]) (h : AvoidsExpRadiusMulPrimePowers p 1 (cocycleExtLinearForm δ)) (k : ℤ) :
    ‖δ‖ ≠ expConvergenceRadius p * (p : ℝ) ^ k := by
  intro hk
  apply h (![0, 1] : Fin 2 → ℚ_[p]) k
  show ‖algebraMap ℚ_[p] ℂ_[p] ((![0, 1] : Fin 2 → ℚ_[p]) 0) +
    δ * algebraMap ℚ_[p] ℂ_[p] ((![0, 1] : Fin 2 → ℚ_[p]) 1)‖ = _
  simpa using hk

theorem avoidsOmegaPowers_iff_norm_ne (hp3 : 3 ≤ p) (δ : ℂ_[p]) (hδ1 : ∀ k : ℤ, ‖δ‖ ≠ (p : ℝ) ^ k) :
    AvoidsExpRadiusMulPrimePowers p 1 (cocycleExtLinearForm δ) ↔ ∀ k : ℤ, ‖δ‖ ≠ expConvergenceRadius p * (p : ℝ) ^ k :=
  ⟨norm_ne_of_avoidsOmegaPowers δ, avoids_omega_of_norm_ne hp3 δ hδ1⟩

theorem avoidsOmegaPowers_iff_ne_three (hp3 : 3 ≤ p) (δ : ℂ_[p])
    (hδ : ‖δ‖ = (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1))) :
    AvoidsExpRadiusMulPrimePowers p 1 (cocycleExtLinearForm δ) ↔ p ≠ 3 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · intro h hp3'
    apply norm_ne_of_avoidsOmegaPowers δ h 2
    rw [hδ]
    unfold expConvergenceRadius
    rw [← Real.rpow_intCast, ← Real.rpow_add hp0, hp3']
    norm_num
  · intro h3'
    have h4 : (4 : ℝ) ≤ p := by
      have : 4 ≤ p := by omega
      exact_mod_cast this
    refine avoids_omega_of_norm_ne hp3 δ ?_ ?_
    · intro k hk
      rw [hδ, ← Real.rpow_intCast, Real.rpow_right_inj hp0 hp1.ne'] at hk
      have hq : (k : ℝ) * ((p : ℝ) - 1) = p := by
        field_simp at hk
        linarith
      have hk1 : (1 : ℝ) < k := by nlinarith
      have hk2 : (k : ℝ) < 2 := by nlinarith
      have a1 : (1 : ℤ) < k := by exact_mod_cast hk1
      have a2 : k < 2 := by exact_mod_cast hk2
      omega
    · intro k hk
      rw [hδ] at hk
      unfold expConvergenceRadius at hk
      rw [← Real.rpow_intCast, ← Real.rpow_add hp0, Real.rpow_right_inj hp0 hp1.ne'] at hk
      have hq : (k : ℝ) * ((p : ℝ) - 1) = p + 1 := by
        field_simp at hk
        linarith
      have hk1 : (1 : ℝ) < k := by nlinarith
      have hk2 : (k : ℝ) < 2 := by nlinarith
      have a1 : (1 : ℤ) < k := by exact_mod_cast hk1
      have a2 : k < 2 := by exact_mod_cast hk2
      omega

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
