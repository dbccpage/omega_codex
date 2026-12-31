import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Convolution.Associativity

open MeasureTheory Measure Set Filter Complex
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitsConvolutionProperties
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

instance instSecondCountableTopologyUnits : SecondCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.secondCountableTopology
instance instMetrizableSpaceUnits : TopologicalSpace.MetrizableSpace 𝕜ˣ := Units.isEmbedding_val₀.metrizableSpace
example : LocallyCompactSpace 𝕜ˣ := inferInstance
example : IsTopologicalGroup 𝕜ˣ := inferInstance
example [MeasurableSpace 𝕜] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] : ν.IsInvInvariant := inferInstance
example [MeasurableSpace 𝕜] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] : SFinite ν := inferInstance

theorem meas_ext [MeasurableSpace 𝕜] [BorelSpace 𝕜] {k : 𝕜ˣ → ℂ} (hk : Continuous k) :
    Measurable (fun t : 𝕜 => if h : t = 0 then (0 : ℂ) else k (Units.mk0 t h)) := by
  refine Measurable.dite (s := {t : 𝕜 | t = 0}) (f := fun _ => (0 : ℂ)) (g := fun x => k (Units.mk0 x.1 x.2))
    measurable_const ?_ (measurableSet_singleton 0)
  refine (hk.comp ?_).measurable
  exact Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val

theorem integrable_units_of_kernel_decay [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) :
    IUc μ k := by
  obtain ⟨C1, h1⟩ := hk.2 1
  obtain ⟨C2, h2⟩ := hk.2 (-1)
  have hd : 0 < dd 𝕜 := Module.finrank_pos
  have hint : Integrable (fun x : 𝕜 => (1 + ‖x‖) ^ (-((2 * dd 𝕜 : ℕ) : ℝ))) μ := by
    refine integrable_one_add_norm ?_
    have : Module.finrank ℝ 𝕜 = dd 𝕜 := rfl
    rw [this]; exact_mod_cast (by omega : dd 𝕜 < 2 * dd 𝕜)
  unfold IUc
  refine Integrable.mono' (hint.const_mul ((|C1| + |C2|) * 2 ^ (2 * dd 𝕜))) ?_ (Eventually.of_forall fun t => ?_)
  · refine (Measurable.div (meas_ext hk.1) ?_).aestronglyMeasurable
    unfold md
    exact Complex.measurable_ofReal.comp (continuous_norm.pow _).measurable
  · have hP : 0 < (1 + ‖t‖) ^ (2 * dd 𝕜) := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    by_cases h : t = 0
    · simp only [h, dite_true, zero_div, norm_zero]; positivity
    · simp only [h, dite_false]
      have hx : 0 < ‖t‖ := norm_pos_iff.2 h
      have hM : 0 < md t := by unfold md; positivity
      have e1 := h1 (Units.mk0 t h)
      have e2 := h2 (Units.mk0 t h)
      simp only [Units.val_mk0, Real.rpow_one] at e1 e2
      rw [Real.rpow_neg hM.le, Real.rpow_one] at e2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ hM, mul_assoc, mul_comm _ (md t),
        ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hP]
      set N := ‖k (Units.mk0 t h)‖
      have hN : 0 ≤ N := norm_nonneg _
      have a1 := abs_nonneg C1
      have a2 := abs_nonneg C2
      have h2p : (0 : ℝ) < 2 ^ (2 * dd 𝕜) := by positivity
      rcases le_total ‖t‖ 1 with hl | hl
      · have p1 : (1 + ‖t‖) ^ (2 * dd 𝕜) ≤ 2 ^ (2 * dd 𝕜) := pow_le_pow_left₀ (by positivity) (by linarith) _
        have n1 : N ≤ |C1| * md t := e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hM.le)
        calc N * (1 + ‖t‖) ^ (2 * dd 𝕜) ≤ (|C1| * md t) * 2 ^ (2 * dd 𝕜) := mul_le_mul n1 p1 hP.le (by positivity)
          _ ≤ (|C1| + |C2|) * 2 ^ (2 * dd 𝕜) * md t := by
            have : 0 ≤ |C2| * 2 ^ (2 * dd 𝕜) * md t := by positivity
            nlinarith
      · have p1 : (1 + ‖t‖) ^ (2 * dd 𝕜) ≤ 2 ^ (2 * dd 𝕜) * (md t * md t) := by
          have : (1 + ‖t‖) ^ (2 * dd 𝕜) ≤ (2 * ‖t‖) ^ (2 * dd 𝕜) := pow_le_pow_left₀ (by positivity) (by linarith) _
          refine this.trans (le_of_eq ?_)
          unfold md; rw [mul_pow, two_mul (dd 𝕜), pow_add ‖t‖]
        have n1 : N ≤ |C2| * (md t)⁻¹ := e2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        calc N * (1 + ‖t‖) ^ (2 * dd 𝕜) ≤ (|C2| * (md t)⁻¹) * (2 ^ (2 * dd 𝕜) * (md t * md t)) :=
              mul_le_mul n1 p1 hP.le (by positivity)
          _ = |C2| * 2 ^ (2 * dd 𝕜) * md t := by field_simp
          _ ≤ (|C1| + |C2|) * 2 ^ (2 * dd 𝕜) * md t := by
            have : 0 ≤ |C1| * 2 ^ (2 * dd 𝕜) * md t := by positivity
            nlinarith

end GeneralLinearForms.Proofs₂.UnitsConvolutionProperties
