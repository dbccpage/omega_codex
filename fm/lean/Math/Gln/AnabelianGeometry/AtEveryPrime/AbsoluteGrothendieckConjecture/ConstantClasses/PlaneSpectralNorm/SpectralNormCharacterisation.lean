import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.SpectralNormCharacterisation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h)

theorem map_pow_succ_of_map_mul_on_subring_atEveryPrime {S : Subring (IteratedPowerSeries D.K)} {nu : IteratedPowerSeries D.K → ℝ}
    (hmul : ∀ f ∈ S, ∀ g ∈ S, nu (f * g) = nu f * nu g) {f : IteratedPowerSeries D.K} (hf : f ∈ S) :
    ∀ k : ℕ, nu (f ^ (k + 1)) = nu f ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hmul _ (S.pow_mem hf _) _ hf, ih, ← pow_succ]

theorem spectralNorm_eq_of_multiplicative_bounds_atEveryPrime {n : ℕ} {S : Subring (IteratedPowerSeries D.K)} {nu : IteratedPowerSeries D.K → ℝ} {C : ℝ} (hC : 0 < C)
    (hnu0 : ∀ f ∈ S, 0 ≤ nu f) (hmul : ∀ f ∈ S, ∀ g ∈ S, nu (f * g) = nu f * nu g)
    (hlo : ∀ f ∈ S, D.gn n f ≤ C * nu f) (hhi : ∀ f ∈ S, nu f ≤ D.gn n f) :
    ∀ f ∈ S, D.sp n f = nu f := by
  intro f hf
  have hp := map_pow_succ_of_map_mul_on_subring_atEveryPrime D hmul hf
  have hn0 := hnu0 f hf
  have hbdd : BddBelow (Set.range fun k : ℕ => D.gn n (f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Real.rpow_nonneg (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 _
  have hk : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  apply le_antisymm
  ·
    have hle : ∀ k : ℕ, D.sp n f ≤ C ^ (1 / ((k : ℝ) + 1)) * nu f := by
      intro k
      refine (ciInf_le hbdd k).trans ?_
      have h1 : D.gn n (f ^ (k + 1)) ≤ C * nu f ^ (k + 1) := by
        rw [← hp k]; exact hlo _ (S.pow_mem hf _)
      calc D.gn n (f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))
          ≤ (C * nu f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 h1 (by positivity)
        _ = C ^ (1 / ((k : ℝ) + 1)) * nu f := by
            rw [Real.mul_rpow hC.le (pow_nonneg hn0 _)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
            have : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by
              push_cast; field_simp
            rw [this, Real.rpow_one]
    have ht : Tendsto (fun k : ℕ => C ^ (1 / ((k : ℝ) + 1)) * nu f) atTop (𝓝 (1 * nu f)) := by
      refine Tendsto.mul_const _ ?_
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((Real.continuousAt_const_rpow hC.ne').tendsto).comp h0
      simpa [Real.rpow_zero, Function.comp_def] using this
    rw [one_mul] at ht
    exact ge_of_tendsto ht (Eventually.of_forall hle)
  · refine le_ciInf fun k => ?_
    have h1 : nu f ^ (k + 1) ≤ D.gn n (f ^ (k + 1)) := by
      rw [← hp k]; exact hhi _ (S.pow_mem hf _)
    calc nu f = (nu f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
          have : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by
            push_cast; field_simp
          rw [this, Real.rpow_one]
      _ ≤ D.gn n (f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (pow_nonneg hn0 _) h1 (by positivity)

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
