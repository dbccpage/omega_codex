import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.CommonShift
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4

def cut {m : ℕ} (R : ℝ) (t : Fin m → ℝ) : ℝ := max 0 (min 1 (R + 1 - ‖t‖))

theorem cut_cont {m : ℕ} (R : ℝ) : Continuous (cut (m := m) R) := by unfold cut; fun_prop
theorem cut_nonneg {m : ℕ} (R : ℝ) (t : Fin m → ℝ) : 0 ≤ cut R t := le_max_left _ _
theorem cut_le_one {m : ℕ} (R : ℝ) (t : Fin m → ℝ) : cut R t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cut_one {m : ℕ} (R : ℝ) (t : Fin m → ℝ) (h : ‖t‖ ≤ R) : cut R t = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem cut_supp {m : ℕ} (R : ℝ) : HasCompactSupport (fun t : Fin m → ℝ => ((cut R t : ℝ) : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin m → ℝ) (R + 1)) fun t ht => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at ht
  unfold cut
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]; simp

theorem cut_tendsto {m : ℕ} (t : Fin m → ℝ) : ∀ᶠ R : ℕ in atTop, cut (R : ℝ) t = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖t‖⌉₊] with R hR
  exact cut_one _ _ (le_trans (Nat.le_ceil _) (by exact_mod_cast hR))

theorem integral_mul_density_eq_of_bounded_continuous {m : ℕ} (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (d : (Fin m → ℝ) → ℂ) (hdm : Measurable d)
    (hd1 : ∀ t, ‖d t‖ ≤ 1) (ρ : (Fin m → ℝ) → ℂ) (κ : ℂ)
    (hPb : ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * d t ∂ν = κ * ∫ t, F t * ρ t)
    (F₀ : (Fin m → ℝ) → ℂ) (hF₀ : Continuous F₀) (CF : ℝ) (hF₀b : ∀ t, ‖F₀ t‖ ≤ CF)
    (hint : Integrable (fun t => F₀ t * ρ t)) :
    ∫ t, F₀ t * d t ∂ν = κ * ∫ t, F₀ t * ρ t := by
  set χ : ℕ → (Fin m → ℝ) → ℂ := fun R t => ((cut (R : ℝ) t : ℝ) : ℂ)
  have hχc : ∀ R, Continuous (χ R) := fun R => Complex.continuous_ofReal.comp (cut_cont _)
  have hχn : ∀ R t, ‖χ R t‖ ≤ 1 := fun R t => by
    simp only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _
  have hχ1 : ∀ t, ∀ᶠ R : ℕ in atTop, χ R t = 1 := fun t => (cut_tendsto t).mono fun R h => by simp [χ, h]
  have heq : ∀ R : ℕ, ∫ t, (F₀ t * χ R t) * d t ∂ν = κ * ∫ t, (F₀ t * χ R t) * ρ t :=
    fun R => hPb _ (hF₀.mul (hχc R)) ((cut_supp (R : ℝ)).mul_left)
  have hL : Tendsto (fun R : ℕ => ∫ t, (F₀ t * χ R t) * d t ∂ν) atTop (𝓝 (∫ t, F₀ t * d t ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => CF) (fun R => ?_) (integrable_const CF)
      (fun R => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · exact ((hF₀.mul (hχc R)).measurable.mul hdm).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      calc ‖F₀ t‖ * ‖χ R t‖ * ‖d t‖ ≤ CF * 1 * 1 :=
            mul_le_mul (mul_le_mul (hF₀b t) (hχn R t) (norm_nonneg _) (le_trans (norm_nonneg _) (hF₀b t)))
              (hd1 t) (norm_nonneg _) (by nlinarith [norm_nonneg (F₀ t), hF₀b t])
        _ = CF := by ring
    · exact tendsto_const_nhds.congr' ((hχ1 t).mono fun R h => by simp only [h, mul_one])
  have hR : Tendsto (fun R : ℕ => ∫ t, (F₀ t * χ R t) * ρ t) atTop (𝓝 (∫ t, F₀ t * ρ t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖F₀ t * ρ t‖) (fun R => ?_) hint.norm
      (fun R => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · have : (fun t => (F₀ t * χ R t) * ρ t) = fun t => χ R t * (F₀ t * ρ t) := by funext t; ring
      rw [this]; exact (hχc R).aestronglyMeasurable.mul hint.1
    · rw [show (F₀ t * χ R t) * ρ t = χ R t * (F₀ t * ρ t) by ring, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (hχn R t) (norm_nonneg _)) (by rw [one_mul])
    · exact tendsto_const_nhds.congr' ((hχ1 t).mono fun R h => by simp only [h, mul_one])
  exact tendsto_nhds_unique hL (by simp_rw [heq]; exact hR.const_mul κ)

theorem lim_gauss {α : Type} [MeasurableSpace α] (μ : Measure α) (G : α → ℂ) (hG : Integrable G μ) (q : α → ℂ)
    (hq : AEStronglyMeasurable q μ) (Bq : ℝ) (hB : ∀ t, (q t).re ≤ Bq) :
    Tendsto (fun k : ℕ => ∫ t, G t * exp ((((k : ℝ) + 1)⁻¹ : ℝ) * q t) ∂μ) atTop (𝓝 (∫ t, G t ∂μ)) := by
  have hδ : ∀ k : ℕ, 0 < (((k : ℝ) + 1)⁻¹ : ℝ) ∧ (((k : ℝ) + 1)⁻¹ : ℝ) ≤ 1 := fun k =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  refine tendsto_integral_of_dominated_convergence (fun t => ‖G t‖ * Real.exp |Bq|) (fun k => ?_)
    (hG.norm.mul_const _) (fun k => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · exact hG.1.mul (Complex.continuous_exp.comp_aestronglyMeasurable (hq.const_mul _))
  · rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : ((((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * q t)).re = (((k : ℝ) + 1)⁻¹ : ℝ) * (q t).re := Complex.re_ofReal_mul _ _
    rw [h1]
    obtain ⟨h0, h1'⟩ := hδ k
    rcases le_total 0 (q t).re with h | h
    · calc (((k : ℝ) + 1)⁻¹ : ℝ) * (q t).re ≤ 1 * (q t).re := mul_le_mul_of_nonneg_right h1' h
        _ ≤ |Bq| := by linarith [hB t, le_abs_self Bq]
    · nlinarith [abs_nonneg Bq]
  · have h0 : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
      (fun k => by simp [one_div])
    have h1 : Tendsto (fun k : ℕ => exp ((((k : ℝ) + 1)⁻¹ : ℝ) * q t)) atTop (𝓝 (exp (((0 : ℝ) : ℂ) * q t))) :=
      (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto 0).comp h0 |>.mul_const _)
    simpa using h1.const_mul (G t)

end ArtinGaloisProofs.a12_s4
