import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.SeriesEvaluation
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegCutIntegral
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.FormalExponentialFacts

variable {B : Base}

theorem cut_eq (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hCI : ArtinGalois.LabelledConfigurationBounds.CutInt) {X : Type}
    (Φ : MvPowerSeries B.P (X → ℂ)) (a : B.P → ℂ) {Y σ : ℝ} (hY : 0 < Y) (hσ : 0 < σ) (z : X) (P : ℂ → ℂ)
    (hEv : ∀ t : ℝ, HasAbsConvergentEval (sh a ((σ : ℂ) + t * I)) (ev z Φ) (P ((σ : ℂ) + t * I))) :
    cut Φ a Y z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t : ℝ, (Y : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) * P ((σ : ℂ) + t * I) := by
  obtain ⟨-, hfin, -, hlen, hsh, -⟩ := hM B.toPlaces hP
  have := ArtinGaloisProofs.MeanCoefficientwiseIntegral.countable hM hP
  set w : (B.P →₀ ℕ) → ℂ := fun μ => mono a μ * MvPowerSeries.coeff μ Φ z with hw
  have hlp : ∀ μ : B.P →₀ ℕ, (0 : ℝ) < len μ := fun μ => Nat.cast_pos.mpr (hlen μ 0).2.1
  set r : (B.P →₀ ℕ) → ℝ := fun μ => Y / len μ with hr_def
  have hr : ∀ μ, 0 < r μ := fun μ => div_pos hY (hlp μ)
  have hterm : ∀ (μ : B.P →₀ ℕ) (u : ℂ),
      mono (sh a u) μ * MvPowerSeries.coeff μ (ev z Φ) * (Y : ℂ) ^ u = w μ * ((r μ : ℝ) : ℂ) ^ u := by
    intro μ u
    have e1 : ((r μ : ℝ) : ℂ) ^ u = (Y : ℂ) ^ u / (len μ : ℂ) ^ u := by
      rw [show ((r μ : ℝ) : ℂ) = (Y : ℂ) / ((len μ : ℝ) : ℂ) by simp [r],
        div_cpow_ofReal_nonneg hY.le (hlp μ).le]
      simp
    rw [hsh, coeff_ev, e1, cpow_neg, hw]
    ring
  set Ik : ℝ := ∫ t : ℝ, ‖kk ((σ : ℂ) + t * I)‖
  let F : (B.P →₀ ℕ) → ℝ → ℂ := fun μ t => w μ * (((r μ : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I))
  have hF_int : ∀ μ, Integrable (F μ) := fun μ => (mk_int hCI hσ (hr μ)).1.const_mul (w μ)
  have hF_norm : ∀ μ, ∫ t, ‖F μ t‖ = ‖w μ‖ * (r μ ^ σ * Ik) := fun μ => by
    simp only [F, norm_mul]
    rw [integral_const_mul]
    congr 1
    simpa [norm_mul] using (mk_int hCI hσ (hr μ)).2
  have hsum : Summable fun μ => ∫ t, ‖F μ t‖ := by
    simp only [hF_norm]
    have h0 := ((hEv 0).2.mul_right (Y ^ σ)).mul_right Ik
    refine h0.congr fun μ => ?_
    have := congrArg norm (hterm μ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I))
    rw [norm_mul, norm_mul (w μ), norm_cpow_eq_rpow_re_of_pos hY, norm_cpow_eq_rpow_re_of_pos (hr μ)] at this
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_re] at this
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [this, mul_assoc]
  have hswap := integral_tsum_of_summable_integral_norm hF_int hsum
  have hS : ∀ t : ℝ, ∑' μ, F μ t = (Y : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) * P ((σ : ℂ) + t * I) := by
    intro t
    refine (((hEv t).1.mul_left ((Y : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I))).congr_fun ?_).tsum_eq
    intro μ
    simp only [F]
    rw [show w μ * (((r μ : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I)) =
      (w μ * ((r μ : ℝ) : ℂ) ^ ((σ : ℂ) + t * I)) * kk ((σ : ℂ) + t * I) by ring, ← hterm]
    ring
  have hI : ∀ μ, (2 * Real.pi : ℂ)⁻¹ * ∫ t, F μ t = (η₀ (Real.log (len μ / Y)) : ℂ) * w μ := by
    intro μ
    simp only [F]
    rw [integral_const_mul, mul_left_comm, ← (hCI.1 (r μ) σ (hr μ) hσ), mul_comm]
    congr 3
    rw [← Real.log_inv, hr_def, inv_div]
  set S := (hfin (Real.exp 1 * Y)).2.toFinset
  have hz : ∀ μ ∉ S, (η₀ (Real.log (len μ / Y)) : ℂ) = 0 := by
    intro μ hμ
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
    rw [eta_zero, ofReal_zero]
    rw [Real.le_log_iff_exp_le (div_pos (hlp μ) hY), le_div_iff₀ hY]
    exact hμ.le
  have hcut : cut Φ a Y z = ∑' μ, (η₀ (Real.log (len μ / Y)) : ℂ) * w μ := by
    unfold cut
    rw [finsum_eq_sum_of_support_subset (s := S), Finset.sum_apply, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp [hw, mul_assoc]
    · intro μ hμ; rw [hz μ hμ, zero_mul]
    · intro μ hμ
      by_contra h
      exact hμ (by rw [Function.mem_support, hz μ h, zero_mul, zero_smul] at *; exact absurd rfl hμ)
  rw [hcut, ← tsum_congr hI, tsum_mul_left, hswap]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t => hS t)

theorem cut_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hCI : ArtinGalois.LabelledConfigurationBounds.CutInt) {X : Type}
    (Φ : MvPowerSeries B.P (X → ℂ)) (a : B.P → ℂ) {Y σ : ℝ} (hY : 0 < Y) (hσ : 0 < σ) (z : X) (P : ℂ → ℂ)
    (hEv : ∀ t : ℝ, HasAbsConvergentEval (sh a ((σ : ℂ) + t * I)) (ev z Φ) (P ((σ : ℂ) + t * I))) {Bd : ℝ}
    (hB : ∀ t : ℝ, ‖P ((σ : ℂ) + t * I)‖ ≤ Bd) :
    ‖cut Φ a Y z‖ ≤ Y ^ σ * (∫ t : ℝ, ‖kk ((σ : ℂ) + t * I)‖) * Bd := by
  rw [cut_eq hM hP hCI Φ a hY hσ z P hEv, norm_mul]
  have hB0 : 0 ≤ Bd := (norm_nonneg _).trans (hB 0)
  have h2 : ‖(2 * Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have hint : ‖∫ t : ℝ, (Y : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I) * P ((σ : ℂ) + t * I)‖ ≤
      ∫ t : ℝ, ‖(Y : ℂ) ^ ((σ : ℂ) + t * I) * kk ((σ : ℂ) + t * I)‖ * Bd :=
    norm_integral_le_of_norm_le ((mk_int hCI hσ hY).1.norm.mul_const Bd)
    (ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))
  rw [integral_mul_const, (mk_int hCI hσ hY).2] at hint
  refine (mul_le_mul h2 hint (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

end ArtinGaloisProofs.LegCutIntegral
