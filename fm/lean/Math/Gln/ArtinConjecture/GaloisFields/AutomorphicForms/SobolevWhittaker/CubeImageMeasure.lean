import Mathlib.MeasureTheory.Function.Jacobian
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem jac_core (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → E)
    (hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ⊆ Metric.closedBall (0 : E) 1,
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (δ ^ Module.finrank ℝ E) * μ T) ≤ μ ((fun t => f (δ • t)) '' T) := by
  have hm : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| := by
    have : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [this, abs_one, ENNReal.ofReal_one]
    exact_mod_cast (show (2⁻¹ : ℝ≥0) < 1 by norm_num)
  obtain ⟨ε, hε, hε0⟩ := ((mul_le_addHaar_image_of_lt_det μ _ hm).and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, hA⟩ := hf.approximates_deriv_on_nhds (c := ε) (Or.inr hε0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨ρ / 2, by positivity, fun T hT => ?_⟩
  have hsub : (ρ / 2) • T ⊆ s := by
    rintro _ ⟨t, ht, rfl⟩
    apply hball
    have h1 := hT ht
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg t]
  have h1 := hε ((ρ / 2) • T) f (hA.mono_set hsub)
  rw [Measure.addHaar_smul, abs_of_pos (by positivity)] at h1
  have himg : f '' ((ρ / 2) • T) = (fun t => f ((ρ / 2) • t)) '' T := by
    rw [← Set.image_smul, Set.image_image]
  rwa [himg] at h1

theorem jac_push (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure]
    (F : E → W) (A : E ≃L[ℝ] W) (hF : HasStrictFDerivAt F (A : E →L[ℝ] W) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ T ⊆ Metric.closedBall (0 : E) 1,
      μ T ≤ K * ν ((fun t => F (δ • t)) '' T) := by
  have hf : HasStrictFDerivAt (fun t => A.symm (F t)) (ContinuousLinearMap.id ℝ E) 0 := by
    have := (A.symm : W →L[ℝ] E).hasStrictFDerivAt.comp (0 : E) hF
    rwa [ContinuousLinearEquiv.coe_symm_comp_coe] at this
  obtain ⟨δ, hδ, H⟩ := jac_core μ _ hf
  have hAm : (μ.map A.toHomeomorph.toMeasurableEquiv).IsAddHaarMeasure := A.isAddHaarMeasure_map μ
  set c : ℝ≥0 := Measure.addHaarScalarFactor (μ.map A.toHomeomorph.toMeasurableEquiv) ν with hc
  have heq := Measure.isAddLeftInvariant_eq_smul (μ.map A.toHomeomorph.toMeasurableEquiv) ν
  set a : ℝ≥0∞ := ENNReal.ofReal (δ ^ Module.finrank ℝ E) with ha
  have ha0 : a ≠ 0 := by rw [ha]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨δ, hδ, 2 * a⁻¹ * c, ?_, fun T hT => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2 ha0))
      ENNReal.coe_ne_top
  have h1 := H T hT
  have h2 : (fun t => A.symm (F (δ • t))) '' T = A.toHomeomorph.toMeasurableEquiv ⁻¹' ((fun t => F (δ • t)) '' T) := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp⟩
    · rintro ⟨t, ht, hx⟩
      refine ⟨t, ht, ?_⟩
      have : A x = F (δ • t) := hx.symm
      show A.symm (F (δ • t)) = x
      rw [← this]; simp
  rw [h2, ← MeasurableEquiv.map_apply, heq, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
  have h3 : μ T = 2 * a⁻¹ * ((2⁻¹ : ℝ≥0) * (a * μ T)) := by
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_two]
    calc μ T = (2 * 2⁻¹) * (a⁻¹ * a) * μ T := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.inv_mul_cancel ha0 hat]; simp
      _ = _ := by ring
  rw [h3, mul_assoc (2 * a⁻¹) (c : ℝ≥0∞)]
  exact mul_le_mul_of_nonneg_left h1 (zero_le')

end ArtinGaloisProofs.WhittakerSobolevBound
