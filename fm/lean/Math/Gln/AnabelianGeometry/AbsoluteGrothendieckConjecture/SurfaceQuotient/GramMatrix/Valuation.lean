import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gr_val {h : ℕ} (x : padicIntMvPowerSeries p h) (hx : x ≠ 0) :
    ∃ (e : ℕ) (u : padicIntMvPowerSeries p h), x = (p : padicIntMvPowerSeries p h) ^ e * u ∧ ¬ (p : padicIntMvPowerSeries p h) ∣ u := by
  classical
  have hex : ∃ n : ℕ, ∃ m, MvPowerSeries.coeff m x ≠ 0 ∧ (MvPowerSeries.coeff m x).valuation = n := by
    by_contra hc
    push_neg at hc
    exact hx (MvPowerSeries.ext fun m => by
      by_contra hm
      exact hc _ m hm rfl)
  obtain ⟨m1, hm1, hv1⟩ := Nat.find_spec hex
  have hdvd : ∀ m, ((p : ℤ_[p]) ^ Nat.find hex) ∣ MvPowerSeries.coeff m x := by
    intro m
    by_cases hm : MvPowerSeries.coeff m x = 0
    · rw [hm]; exact dvd_zero _
    · exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation _ hm _).2
        (Nat.find_min' hex ⟨m, hm, rfl⟩))
  choose c hc using hdvd
  let u : padicIntMvPowerSeries p h := c
  refine ⟨Nat.find hex, u, ?_, ?_⟩
  · ext m
    rw [← map_natCast (MvPowerSeries.C (σ := Fin h) (R := ℤ_[p])) p, ← map_pow, MvPowerSeries.coeff_C_mul]
    exact hc m
  · rintro ⟨w, hw⟩
    have h1 := congrArg (MvPowerSeries.coeff m1) hw
    rw [← map_natCast (MvPowerSeries.C (σ := Fin h) (R := ℤ_[p])) p, MvPowerSeries.coeff_C_mul] at h1
    have h2 : (p : ℤ_[p]) ^ (Nat.find hex + 1) ∣ MvPowerSeries.coeff m1 x :=
      ⟨MvPowerSeries.coeff m1 w, by rw [hc m1, pow_succ, mul_assoc]; exact congrArg _ h1⟩
    have h3 := (PadicInt.mem_span_pow_iff_le_valuation _ hm1 _).1 (Ideal.mem_span_singleton.2 h2)
    rw [hv1] at h3
    omega

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
