import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Monomials

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem radii_above [IsAlgClosed Cp] {p : ℕ} [Fact p.Prime] (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹)
    {M : ℝ} (hM : M < 1) : ∃ ρ ∈ admissibleNormRadii Cp p, M ≤ ρ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, max M 0 ^ m0 < (p : ℝ)⁻¹ :=
    exists_pow_lt_of_lt_one hq0 (max_lt hM zero_lt_one)
  set m := m0 + 2 with hm
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : Cp) (by omega : 0 < m)
  have hna : ‖a‖ ^ m = (p : ℝ)⁻¹ := by rw [← norm_pow, ha, hp]
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := m) hc
    linarith
  refine ⟨‖a‖, ⟨?_, ha1, a, rfl⟩, ?_⟩
  · have h2 : ‖a‖ ^ m ≤ ‖a‖ ^ 2 := pow_le_pow_of_le_one ha0 ha1.le (by omega)
    have e : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    have hpos : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    exact (pow_le_pow_iff_left₀ hpos ha0 (by norm_num : (2 : ℕ) ≠ 0)).1 (by rw [e, ← hna]; exact h2)
  · have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hle : max M 0 ^ m ≤ max M 0 ^ m0 := pow_le_pow_of_le_one hM0 (max_le hM.le zero_le_one)
      (by omega)
    have : max M 0 ≤ ‖a‖ :=
      (pow_le_pow_iff_left₀ hM0 ha0 (by omega : m ≠ 0)).1 (by rw [hna]; linarith)
    exact (le_max_left _ _).trans this

theorem radPow_one {g : ℕ} (t : Fin g →₀ ℕ) : t.prod (fun (_ : Fin g) (k : ℕ) => (1 : ℝ) ^ k) = 1 := by
  simp

theorem radPow_le {g : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : Fin g →₀ ℕ} (ht : t ≠ 0) :
    t.prod (fun (_ : Fin g) (k : ℕ) => ρ ^ k) ≤ ρ := by
  rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum]
  refine pow_le_of_le_one h0 h1 ?_
  intro hs
  apply ht
  ext i
  have := (Finset.sum_eq_zero_iff.1 hs) i (Finset.mem_univ i)
  simpa using this

theorem isRestricted_and_gaussNorm_le_of_intS {g : ℕ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z : MvPowerSeries (Fin g) Cp}
    (hz : HasIntegralCoeffs₃ z) (hc : constantCoeff z = 0) :
    IsRestricted (fun _ : Fin g => ρ) z ∧ polyradiusGaussNorm (fun _ : Fin g => ρ) z ≤ ρ := by
  refine ⟨(bounded_mem (fun _ => ⟨h0, h1⟩) hz).1, polyradiusGaussNorm_le_of_forall_le h0.le fun t => ?_⟩
  by_cases ht : t = 0
  · subst ht
    rw [coeff_zero_eq_constantCoeff_apply, hc, norm_zero, zero_mul]
    exact h0.le
  · calc ‖coeff t z‖ * t.prod (fun (_ : Fin g) (k : ℕ) => ρ ^ k) ≤ 1 * ρ :=
          mul_le_mul (hz t) (radPow_le h0.le h1.le ht) (polyradius_prod_pow_pos₂ (fun _ => h0) t).le zero_le_one
      _ = ρ := one_mul ρ

theorem integralSeries_of_unitGaussNorm_le_one {σ : Type} [Fintype σ] {f : MvPowerSeries σ Cp} (hf : IsInUnitTateAlgebra f) (h : gn f ≤ 1) :
    HasIntegralCoeffs₃ f := by
  intro t
  have := MvPowerSeries.le_gaussNorm (fun a : Cp => ‖a‖) (fun _ : σ => (1 : ℝ)) f
    (Filter.Tendsto.bddAbove_range_of_cofinite hf) t
  simp only [one_pow] at this
  rw [Finsupp.prod, Finset.prod_const_one, mul_one] at this
  exact this.trans h

theorem restrictedSeries_X_fin {g : ℕ} (i : Fin g) : IsInUnitTateAlgebra (X i : MvPowerSeries (Fin g) Cp) := by
  rw [IsInUnitTateAlgebra, X_def]
  exact isRestricted_monomial _ _ _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
