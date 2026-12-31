import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem kill_pderiv_of_not {S : Fin (m + 1) → Prop} {i : Fin (m + 1)} (hi : ¬ S i) (f : PS m CC) :
    kill S (MvPowerSeries.pderiv (R := CC) i f) = MvPowerSeries.pderiv (R := CC) i (kill S f) := by
  classical
  ext I
  have h : (∀ j, S j → (I + Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) j = 0) ↔ ∀ j, S j → I j = 0 :=
    forall_congr' fun j => imp_congr_right fun hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by rintro rfl; exact hi hj), add_zero]
  rw [kill_coeff, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, kill_coeff]
  by_cases h1 : ∀ j, S j → I j = 0
  · rw [if_pos h1, if_pos (h.2 h1)]
  · rw [if_neg h1, if_neg (h.not.2 h1), zero_mul]

theorem kill_map₂ (S : Fin (m + 1) → Prop) (σ : CC →+* CC) (f : PS m CC) :
    kill S (MvPowerSeries.map σ f) = MvPowerSeries.map σ (kill S f) := by
  classical
  ext I
  rw [kill_coeff, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, kill_coeff]
  split_ifs <;> simp

theorem isRestricted_map_and_gaussNorm_map (ρ : Fin (m + 1) → ℝ) (σ : CC →+* CC) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (f : PS m CC) :
    (MvPowerSeries.IsRestricted ρ f → MvPowerSeries.IsRestricted ρ (MvPowerSeries.map σ f)) ∧
      polyradiusGaussNorm ρ (MvPowerSeries.map σ f) = polyradiusGaussNorm ρ f := by
  unfold MvPowerSeries.IsRestricted polyradiusGaussNorm MvPowerSeries.gaussNorm
  simp only [MvPowerSeries.coeff_map, hσ]
  exact ⟨id, trivial⟩

theorem Le1_and_norm_coeff_mul_pow_lt_of_Int1 {u : PowerSeries CC} (hu : IsIntegralNoConstantTerm u) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    BoundedOnClosedDisc t u t ∧ ∀ n, 2 ≤ n → ‖PowerSeries.coeff n u‖ * t ^ n < t := by
  have hb : ∀ n, ‖PowerSeries.coeff n u‖ * t ^ n ≤ t ^ n := fun n =>
    mul_le_of_le_one_left (pow_pos h0 n).le (hu.2 n)
  refine ⟨⟨squeeze_zero (fun n => by positivity) hb (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1), fun n => ?_⟩,
    fun n hn => (hb n).trans_lt (pow_lt_self_of_lt_one₀ h0 h1 (by omega))⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu.1, norm_zero, zero_mul]
    exact h0.le
  · exact (hb n).trans (pow_le_of_le_one h0.le h1.le hn.ne')

variable [IsUltrametricDist CC]

theorem Cv_sum_inV_mul_pderiv (hIn : OneVariableSeriesInclusion CC m) (S : Fin (m + 1) → Prop) {ρ : Fin (m + 1) → ℝ} (hpos : ∀ i, 0 < ρ i)
    (hh : Fin (m + 1) → PowerSeries CC) (h0 : ∀ i, PowerSeries.constantCoeff (hh i) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ i, BoundedOnClosedDisc (ρ i) (hh i) (B * ρ i)) {f : PS m CC} (hf : Cv S ρ f) :
    Cv S ρ (∑ i, inV i (hh i) * MvPowerSeries.pderiv (R := CC) i f) ∧
      polyradiusGaussNorm ρ (kill S (∑ i, inV i (hh i) * MvPowerSeries.pderiv (R := CC) i f)) ≤ B * polyradiusGaussNorm ρ (kill S f) := by
  have hb : 0 ≤ B * polyradiusGaussNorm ρ (kill S f) := mul_nonneg hB (polyradiusGaussNorm_nonneg _ _)
  have hz : MvPowerSeries.IsRestricted ρ (0 : PS m CC) ∧ polyradiusGaussNorm ρ (0 : PS m CC) ≤ B * polyradiusGaussNorm ρ (kill S f) :=
    ⟨MvPowerSeries.isRestricted_zero ρ, by simpa [polyradiusGaussNorm] using hb⟩
  unfold Cv
  rw [map_sum]
  refine Finset.sum_induction _ (fun g : PS m CC => MvPowerSeries.IsRestricted ρ g ∧
    polyradiusGaussNorm ρ g ≤ B * polyradiusGaussNorm ρ (kill S f)) (fun a b ha hb => ⟨MvPowerSeries.isRestricted.add ρ ha.1 hb.1,
      (polyradiusGaussNorm_add_le_max hpos ha.1 hb.1).trans (max_le ha.2 hb.2)⟩) hz fun i _ => ?_
  rw [map_mul]
  by_cases hi : S i
  · rw [((hIn i (hh i)).2.1 S).2 hi, h0, map_zero, zero_mul]
    exact hz
  · rw [((hIn i (hh i)).2.1 S).1 hi, kill_pderiv_of_not hi]
    obtain ⟨r1, r2⟩ := ((hIn i (hh i)).2.2 ρ _ hpos).1 (hle i)
    have d1 : MvPowerSeries.IsRestricted ρ (MvPowerSeries.pderiv (R := CC) i (kill S f)) := isRestricted_powerSeriesPartialDeriv hpos i hf
    have d2 : polyradiusGaussNorm ρ (MvPowerSeries.pderiv (R := CC) i (kill S f)) ≤ polyradiusGaussNorm ρ (kill S f) / ρ i :=
      polyradiusGaussNorm_powerSeriesPartialDeriv_le hpos i hf
    refine ⟨MvPowerSeries.isRestricted.mul ρ r1 d1, ?_⟩
    rw [polyradiusGaussNorm_mul hpos r1 d1]
    refine (mul_le_mul r2 d2 (polyradiusGaussNorm_nonneg _ _) (mul_nonneg hB (hpos i).le)).trans (le_of_eq ?_)
    have := (hpos i).ne'
    field_simp

end
end AbsoluteGrothendieck.DifferentialModuleFamily
