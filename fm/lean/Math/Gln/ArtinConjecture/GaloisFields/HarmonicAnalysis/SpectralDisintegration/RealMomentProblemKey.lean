import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.DensityDecompositionKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

theorem kjMom_real {X : Type} [MeasurableSpace X] (P : Measure ℂ) [IsFiniteMeasure P] (ρ : Measure X)
    [IsFiniteMeasure ρ] (d : X → ℂ) (G₀ : X → ℝ) (R : ℝ) (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1)
    (hG₀ : Measurable G₀) (hG₀R : ∀ x, |G₀ x| ≤ R) (hPR : ∀ᵐ z ∂P, ‖z‖ ≤ R)
    (hmom : ∀ n m : ℕ, ∫ z, z ^ n * (starRingEnd ℂ z) ^ m ∂P = ∫ x, (G₀ x : ℂ) ^ (n + m) * d x ∂ρ) :
    (∀ᵐ z ∂P, z = (z.re : ℂ)) ∧ ∀ h : BoundedContinuousFunction ℝ ℝ,
      ((∫ z, h z.re ∂P : ℝ) : ℂ) = ∫ x, (h (G₀ x) : ℂ) * d x ∂ρ := by
  have hPint : ∀ g : ℂ → ℂ, Continuous g → Integrable g P := by
    intro g hg
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [hPR] with z hz using hC z (mem_closedBall_zero_iff.2 hz)
  have hGd : ∀ n : ℕ, Integrable (fun x => (G₀ x : ℂ) ^ n * d x) ρ := by
    intro n
    refine Integrable.of_bound ((((Complex.measurable_ofReal.comp hG₀).pow_const n).mul hd).aestronglyMeasurable)
      (R ^ n) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ R := (abs_nonneg _).trans (hG₀R x)
    calc |G₀ x| ^ n * ‖d x‖ ≤ R ^ n * 1 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hG₀R x) n) (hd1 x) (norm_nonneg _) (by positivity)
      _ = R ^ n := mul_one _
  have him : ∀ z : ℂ, ((z.im : ℂ)) ^ 2 * (-4) =
      (z ^ 2 * (starRingEnd ℂ z) ^ 0 + z ^ 0 * (starRingEnd ℂ z) ^ 2) - 2 * (z ^ 1 * (starRingEnd ℂ z) ^ 1) := by
    intro z
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring
  have hc : ∀ n m : ℕ, Continuous fun z : ℂ => z ^ n * (starRingEnd ℂ z) ^ m := fun n m => by fun_prop
  have hm2 : ∫ z, ((z.im : ℂ)) ^ 2 * (-4) ∂P = 0 := by
    simp_rw [him]
    rw [integral_sub (f := fun z : ℂ => z ^ 2 * (starRingEnd ℂ z) ^ 0 + z ^ 0 * (starRingEnd ℂ z) ^ 2)
      (g := fun z : ℂ => 2 * (z ^ 1 * (starRingEnd ℂ z) ^ 1))
      ((hPint _ (hc 2 0)).add (hPint _ (hc 0 2))) ((hPint _ (hc 1 1)).const_mul 2),
      integral_add (f := fun z : ℂ => z ^ 2 * (starRingEnd ℂ z) ^ 0) (g := fun z : ℂ => z ^ 0 * (starRingEnd ℂ z) ^ 2)
        (hPint _ (hc 2 0)) (hPint _ (hc 0 2)), integral_const_mul, hmom 2 0, hmom 0 2, hmom 1 1]
    norm_num
    ring
  have hreal : ∀ᵐ z ∂P, z = (z.re : ℂ) := by
    have h1 : ∫ z, (z.im) ^ 2 ∂P = 0 := by
      have : ∫ z, ((z.im : ℂ)) ^ 2 ∂P = 0 := by
        rw [integral_mul_const] at hm2
        exact (mul_eq_zero.1 hm2).resolve_right (by norm_num)
      rw [show (fun z : ℂ => ((z.im : ℂ)) ^ 2) = fun z => (((z.im) ^ 2 : ℝ) : ℂ) from funext fun z => by push_cast; rfl,
        integral_complex_ofReal] at this
      exact_mod_cast this
    have hint : Integrable (fun z : ℂ => (z.im) ^ 2) P := by
      have := (hPint (fun z => ((z.im : ℂ)) ^ 2) (by fun_prop)).norm
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp [sq_abs]
    have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).1 h1
    filter_upwards [this] with z hz
    have : z.im = 0 := by simpa using hz
    apply Complex.ext <;> simp [this]
  refine ⟨hreal, fun h => ?_⟩
  have hpoly : ∀ p : Polynomial ℝ, ∫ z, ((p.eval z.re : ℝ) : ℂ) ∂P = ∫ x, ((p.eval (G₀ x) : ℝ) : ℂ) * d x ∂ρ := by
    intro p
    simp only [Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul]
    rw [integral_finset_sum _ (fun i _ => hPint _ (by fun_prop)),
      integral_finset_sum _ (fun i _ => by simp_rw [mul_assoc]; exact (hGd i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have := hmom i 0
    simp only [pow_zero, mul_one, add_zero] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [hreal] with z hz
    conv_rhs => rw [hz]
  set a : ℂ := ((∫ z, h z.re ∂P : ℝ) : ℂ)
  set b : ℂ := ∫ x, (h (G₀ x) : ℂ) * d x ∂ρ
  refine eq_of_forall_dist_le fun ε hε => ?_
  set M : ℝ := P.real Set.univ + ρ.real Set.univ + 1
  have hM : 0 < M := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R h h.continuous.continuousOn (ε / M) (div_pos hε hM)
  have hA : a = ∫ z, ((h z.re : ℝ) : ℂ) ∂P := integral_complex_ofReal.symm
  have hIcc : ∀ t : ℝ, |t| ≤ R → t ∈ Set.Icc (-R) R := fun t ht => abs_le.1 ht
  have e1 : ‖a - ∫ z, ((p.eval z.re : ℝ) : ℂ) ∂P‖ ≤ ε / M * P.real Set.univ := by
    rw [hA, ← integral_sub (hPint _ (by fun_prop)) (hPint _ (by fun_prop))]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hPR] with z hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (hp _ (hIcc _ ((Complex.abs_re_le_norm z).trans hz))).le
  have e2 : ‖∫ x, ((p.eval (G₀ x) : ℝ) : ℂ) * d x ∂ρ - b‖ ≤ ε / M * ρ.real Set.univ := by
    have hi1 : Integrable (fun x => ((p.eval (G₀ x) : ℝ) : ℂ) * d x) ρ := by
      have := hpoly p
      by_contra hn
      rw [integral_undef hn] at this
      exact hn (Integrable.of_bound ((Complex.measurable_ofReal.comp ((Polynomial.continuous p).measurable.comp hG₀)).mul
        hd).aestronglyMeasurable (((isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          (Polynomial.continuous p).continuousOn).choose) (Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_real]
          have hb := ((isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
            (Polynomial.continuous p).continuousOn).choose_spec _ (hIcc _ (hG₀R x))
          calc ‖p.eval (G₀ x)‖ * ‖d x‖ ≤ _ * 1 := mul_le_mul hb (hd1 x) (norm_nonneg _) ((norm_nonneg _).trans hb)
            _ = _ := mul_one _))
    have hi2 : Integrable (fun x => ((h (G₀ x) : ℝ) : ℂ) * d x) ρ := by
      refine Integrable.of_bound ((Complex.measurable_ofReal.comp (h.continuous.measurable.comp hG₀)).mul
        hd).aestronglyMeasurable ‖h‖ (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real]
      calc ‖h (G₀ x)‖ * ‖d x‖ ≤ ‖h‖ * 1 := mul_le_mul (h.norm_coe_le_norm _) (hd1 x) (norm_nonneg _) (norm_nonneg _)
        _ = ‖h‖ := mul_one _
    rw [← integral_sub hi1 hi2]
    apply norm_integral_le_of_norm_le_const
    refine Eventually.of_forall fun x => ?_
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |p.eval (G₀ x) - h (G₀ x)| * ‖d x‖ ≤ ε / M * 1 :=
          mul_le_mul (hp _ (hIcc _ (hG₀R x))).le (hd1 x) (norm_nonneg _) (div_pos hε hM).le
      _ = ε / M := mul_one _
  calc dist a b ≤ ‖a - ∫ z, ((p.eval z.re : ℝ) : ℂ) ∂P‖ + ‖∫ x, ((p.eval (G₀ x) : ℝ) : ℂ) * d x ∂ρ - b‖ := by
        rw [dist_eq_norm, hpoly p]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / M * P.real Set.univ + ε / M * ρ.real Set.univ := add_le_add e1 e2
    _ ≤ ε := by
        rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hM]
        nlinarith [measureReal_nonneg (μ := P) (s := Set.univ), measureReal_nonneg (μ := ρ) (s := Set.univ)]

end ArtinGaloisProofs.SpectralDisintegrationKey
