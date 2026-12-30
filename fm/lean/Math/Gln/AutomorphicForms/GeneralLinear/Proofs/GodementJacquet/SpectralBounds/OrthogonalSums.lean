import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OrthogonalCuspFamilyBound

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem int_pair (f g : X →ᵇ ℂ) : Integrable (fun x => f x * conj (g x)) μ := (f * star g).integrable μ

theorem int_sq (f : X →ᵇ ℂ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have h := (int_pair μ f f).re
  refine h.congr (Eventually.of_forall fun x => ?_)
  show (f x * conj (f x)).re = ‖f x‖ ^ 2
  rw [Complex.mul_conj']; norm_cast

theorem integral_mul_conj_self_eq_norm_sq (f : X →ᵇ ℂ) : ∫ x, f x * conj (f x) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1; funext x
  rw [Complex.mul_conj']; norm_cast

theorem sq_sum {ι : Type} (s : Finset ι) (Φ : ι → X →ᵇ ℂ) (c : ι → ℂ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, Φ i x * conj (Φ j x) ∂μ = 0) :
    ∫ x, ‖∑ i ∈ s, c i * Φ i x‖ ^ 2 ∂μ = ∑ i ∈ s, ‖c i‖ ^ 2 * ∫ x, ‖Φ i x‖ ^ 2 ∂μ := by
  have key : ∀ x, ((‖∑ i ∈ s, c i * Φ i x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * (Φ i x * conj (Φ j x)) := fun x => by
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [key]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (int_pair μ (Φ i) (Φ j)).const_mul _]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ fun j _ => (int_pair μ (Φ i) (Φ j)).const_mul _, Finset.sum_eq_single i]
  · rw [integral_const_mul, integral_mul_conj_self_eq_norm_sq, Complex.mul_conj']
  · intro j hj hji
    rw [integral_const_mul, ho i hi j hj (Ne.symm hji), mul_zero]
  · intro h; exact absurd hi h

theorem mean_sq (f : X →ᵇ ℂ) : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hn : Integrable (fun x => ‖f x‖) μ := (f.integrable μ).norm
  have h : ∀ t : ℝ, 0 ≤ μ.real Set.univ * (t * t) + (-2 * ∫ x, ‖f x‖ ∂μ) * t + ∫ x, ‖f x‖ ^ 2 ∂μ := fun t => by
    have h0 : 0 ≤ ∫ x, (‖f x‖ - t) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (‖f x‖ - t) ^ 2 ∂μ = ∫ x, (‖f x‖ ^ 2 - (2 * t) * ‖f x‖ + t * t) ∂μ := by
      congr 1; funext x; ring
    have e1 : ∫ x, (‖f x‖ ^ 2 - (2 * t) * ‖f x‖ + t * t) ∂μ = ∫ x, (‖f x‖ ^ 2 - (2 * t) * ‖f x‖) ∂μ + ∫ _x, t * t ∂μ :=
      integral_add ((int_sq μ f).sub (hn.const_mul _)) (integrable_const _)
    have e2 : ∫ x, (‖f x‖ ^ 2 - (2 * t) * ‖f x‖) ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ - ∫ x, (2 * t) * ‖f x‖ ∂μ :=
      integral_sub (int_sq μ f) (hn.const_mul _)
    rw [e, e1, e2, integral_const_mul, integral_const, smul_eq_mul] at h0
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

end GeneralLinearForms.GodementJacquet.OrthogonalCuspFamilyBound
