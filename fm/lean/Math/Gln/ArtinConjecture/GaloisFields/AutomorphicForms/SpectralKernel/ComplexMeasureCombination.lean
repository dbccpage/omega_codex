import Mathlib
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability

theorem dom {X ι : Type} [MeasurableSpace X] [Countable ι] (ν : ι → Measure X) [∀ i, IsFiniteMeasure (ν i)] :
    ∃ ν₀ : Measure X, IsFiniteMeasure ν₀ ∧ (∀ i, ν i ≪ ν₀) ∧
      ∀ P : X → Prop, (∀ i, ∀ᵐ x ∂ν i, P x) → ∀ᵐ x ∂ν₀, P x := by
  refine ⟨(Measure.sum ν).toFinite, inferInstance, fun i => ?_, fun P hP => ?_⟩
  · exact (Measure.absolutelyContinuous_of_le (Measure.le_sum ν i)).trans (absolutelyContinuous_toFinite _)
  · exact (toFinite_absolutelyContinuous _).ae_le (Measure.ae_sum_iff.2 hP)

theorem comb {X ι : Type} [MeasurableSpace X] (s : Finset ι) (c : ι → ℂ) (ν : ι → Measure X) (d : ι → X → ℂ)
    [hf : ∀ i, IsFiniteMeasure (ν i)] (hd : ∀ i, Measurable (d i)) (hd1 : ∀ i x, ‖d i x‖ ≤ 1) :
    ∃ (ν' : Measure X) (d' : X → ℂ), IsFiniteMeasure ν' ∧ Measurable d' ∧ (∀ x, ‖d' x‖ ≤ 1) ∧
      (∀ P : X → Prop, (∀ i ∈ s, ∀ᵐ x ∂ν i, P x) → ∀ᵐ x ∂ν', P x) ∧
      ∀ f : X → ℂ, (∀ i ∈ s, Integrable f (ν i)) →
        Integrable f ν' ∧ ∫ x, f x * d' x ∂ν' = ∑ i ∈ s, c i * ∫ x, f x * d i x ∂ν i := by
  set N : Measure X := ∑ i ∈ s, ν i with hN
  have hNfin : IsFiniteMeasure N := by
    constructor; rw [hN, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _
  have hle : ∀ i ∈ s, ν i ≤ N := fun i hi => by
    rw [Measure.le_iff']; intro A
    rw [hN, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => ν j A) (fun _ _ => bot_le) hi
  have hac : ∀ i ∈ s, ν i ≪ N := fun i hi => Measure.absolutelyContinuous_of_le (hle i hi)
  set M : ℝ := 1 + ∑ i ∈ s, ‖c i‖ with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [Finset.sum_nonneg fun i (_ : i ∈ s) => norm_nonneg (c i)]
  have hM0 : 0 < M := by linarith
  let ρ : ι → X → ℝ := fun i x => min 1 ((ν i).rnDeriv N x).toReal
  have hρ : ∀ i ∈ s, (fun x => ((ν i).rnDeriv N x).toReal) =ᵐ[N] ρ i := fun i hi => by
    filter_upwards [Measure.rnDeriv_le_one_of_le (hle i hi)] with x hx
    have : ((ν i).rnDeriv N x).toReal ≤ 1 := by
      have h1 : (ν i).rnDeriv N x ≤ 1 := hx
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    exact (min_eq_right this).symm
  have hρm : ∀ i, Measurable (ρ i) := fun i =>
    measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ1 : ∀ i x, ‖(ρ i x : ℂ)‖ ≤ 1 := fun i x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 : (0:ℝ) ≤ ρ i x := le_min zero_le_one ENNReal.toReal_nonneg
    exact ⟨by linarith, min_le_left _ _⟩
  have hfin' : IsFiniteMeasure (ENNReal.ofReal M • N) := by
    constructor; rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨ENNReal.ofReal M • N, fun x => (∑ i ∈ s, c i * (ρ i x : ℂ) * d i x) / M, hfin', ?_, ?_, ?_, ?_⟩
  · exact (Finset.measurable_sum _ fun i _ => (measurable_const.mul
      (Complex.measurable_ofReal.comp (hρm i))).mul (hd i)).div_const _
  · intro x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0, div_le_one hM0]
    calc ‖∑ i ∈ s, c i * (ρ i x : ℂ) * d i x‖ ≤ ∑ i ∈ s, ‖c i * (ρ i x : ℂ) * d i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖c i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_mul]
          have := hρ1 i x; have := hd1 i x
          calc ‖c i‖ * ‖(ρ i x : ℂ)‖ * ‖d i x‖ ≤ ‖c i‖ * 1 * 1 := by gcongr
            _ = ‖c i‖ := by ring
      _ ≤ M := by rw [hM]; linarith
  · intro P hP
    have hPN : ∀ᵐ x ∂N, P x := by
      rw [ae_iff, hN, Measure.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => ae_iff.1 (hP i hi)
    exact (Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _).ae_le hPN
  · intro f hfi
    have hfN : Integrable f N := (integrable_finsetSum_measure).2 hfi
    refine ⟨hfN.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal hM0.le]
    have key : ∀ i ∈ s, Integrable (fun x => c i * ((ρ i x : ℂ) * (f x * d i x))) N ∧
        ∫ x, c i * ((ρ i x : ℂ) * (f x * d i x)) ∂N = c i * ∫ x, f x * d i x ∂ν i := fun i hi => by
      have hfd : Integrable (fun x => f x * d i x) (ν i) :=
        (hfi i hi).mul_bdd ((hd i).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => hd1 i x)
      have e1 : (fun x => ((ν i).rnDeriv N x).toReal • (f x * d i x)) =ᵐ[N] fun x => (ρ i x : ℂ) * (f x * d i x) := by
        filter_upwards [hρ i hi] with x hx
        rw [Complex.real_smul, hx]
      refine ⟨(((integrable_rnDeriv_smul_iff (hac i hi)).2 hfd).congr e1).const_mul _, ?_⟩
      rw [integral_const_mul, ← integral_congr_ae e1, integral_rnDeriv_smul (hac i hi)]
    have : (fun x => f x * ((∑ i ∈ s, c i * (ρ i x : ℂ) * d i x) / M)) =
        fun x => (M : ℂ)⁻¹ * ∑ i ∈ s, c i * ((ρ i x : ℂ) * (f x * d i x)) := funext fun x => by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, integral_const_mul, integral_finsetSum _ fun i hi => (key i hi).1,
      Finset.sum_congr rfl fun i hi => (key i hi).2, Complex.real_smul, ← mul_assoc]
    rw [mul_inv_cancel₀ (by exact_mod_cast hM0.ne'), one_mul]

end ArtinGaloisProofs.SpectralMeasureMeasurability
