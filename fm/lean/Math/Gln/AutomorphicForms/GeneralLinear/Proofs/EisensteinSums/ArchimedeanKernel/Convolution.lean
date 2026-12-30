import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.Convolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelConvolution₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.DecayConvolution (c_nonneg norm_archConvolution_le continuous_archConvolution coefficient_archConvolution_comm tr sat)
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lip (hc : St_cmp) (ht : St_ht) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] {r : ℕ} {κ : GL (Fin (m + 1)) (EE k) → ℂ} (hκ : Measurable κ)
    (hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤) {F : G k (m + 1) → ℂ} {C : ℝ} (hF : Continuous F) (hb : ∀ g, ‖F g‖ ≤ C * hh g ^ r)
    (g : G k (m + 1)) (y : GL (Fin (m + 1)) (EE k)) (C1 : ℝ)
    (h1 : ∫⁻ x, ‖κ (y⁻¹ * x) - κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν ≤ ENNReal.ofReal (C1 * ‖y.val - 1‖)) :
    ‖cvE ν κ F (g * jE y) - cvE ν κ F g‖ ≤ 2 ^ r * |C1| * C * hh g ^ r * ‖y.val - 1‖ := by
  have hI1 := intg hc ht ν hF hb (g * jE y) hκ hfin
  have ef : (fun x => F (g * jE (y * x)) * κ (y⁻¹ * (y * x))) = fun x => F (g * jE y * jE x) * κ x := by
    funext x; rw [map_mul, mul_assoc, inv_mul_cancel_left]
  have hI2 : Integrable (fun x => F (g * jE x) * κ (y⁻¹ * x)) ν := by
    have h := hI1.comp_mul_left y⁻¹
    have e : (fun x => F (g * jE y * jE (y⁻¹ * x)) * κ (y⁻¹ * x)) = fun x => F (g * jE x) * κ (y⁻¹ * x) := by
      funext x; rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    rwa [e] at h
  have e1 : cvE ν κ F (g * jE y) = ∫ x, F (g * jE x) * κ (y⁻¹ * x) ∂ν := by
    rw [← integral_mul_left_eq_self (fun x => F (g * jE x) * κ (y⁻¹ * x)) y, ef]; rfl
  have e2 : cvE ν κ F (g * jE y) - cvE ν κ F g = ∫ x, F (g * jE x) * (κ (y⁻¹ * x) - κ x) ∂ν := by
    rw [e1]; unfold cvE
    rw [← integral_sub hI2 (intg hc ht ν hF hb g hκ hfin)]
    congr 1; funext x; ring
  have h0 := ((ht k (m + 1)).one g).1
  have hA : 0 ≤ |C| * (2 * hh g) ^ r := mul_nonneg (abs_nonneg C) (pow_nonneg (by linarith) r)
  have hB : 0 ≤ |C1| * ‖y.val - 1‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have b1 := ((enorm_integral_le_lintegral_enorm _).trans (lint ht ν hb g fun x => κ (y⁻¹ * x) - κ x)).trans
    (mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C1) (norm_nonneg _)))) _)
  rw [← ENNReal.ofReal_mul hA, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)] at b1
  rw [e2]
  refine b1.trans (le_of_eq ?_)
  rw [abs_of_nonneg (c_nonneg ht hb), mul_pow]; ring

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.St_cos → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → ArchimedeanHaarUnimodular → ArchimedeanKernelConvolution := by
  intro _ hs _ hbx hc hp ha _ _ ht hH k _ _ _ n r ν _ κ hn hK
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hκ, hN⟩ := hK
  obtain ⟨C0, h0⟩ := hN 0
  obtain ⟨C1, h1⟩ := hN 1
  have : SigmaFinite ν := ((hH k (m + 1)).2 ν inferInstance).2.2
  have hfin : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤ := by
    have h := h0 1 (by simp)
    have e : ∀ x, ∑ j ∈ Finset.range (0 + 1), (-1 : ℂ) ^ j * (Nat.choose 0 j) * κ (((1 : GL (Fin (m + 1)) (EE k)) ^ j)⁻¹ * x) = κ x := by intro x; simp
    simp only [e] at h
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨2 ^ r * (∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν).toReal, 2 ^ r * |C1|, fun F C hF hb => ?_⟩
  refine ⟨continuous_archConvolution hc ht ν hκ hfin hF hb, norm_archConvolution_le ht ν hfin hb, fun g y hy => ?_, fun j hj γ g hγ => ?_, fun M hM y g hy => ?_, fun v a h => sat hc hs ht ν hκ hfin hF hb v a h,
    fun t w h g => ?_, fun c p g => ?_⟩
  · refine lip hc ht ν hκ hfin hF hb g y C1 ?_
    have h := h1 y hy
    have e : ∀ x, ‖∑ j ∈ Finset.range (1 + 1), (-1 : ℂ) ^ j * (Nat.choose 1 j) * κ ((y ^ j)⁻¹ * x)‖ₑ = ‖κ (y⁻¹ * x) - κ x‖ₑ := by
      intro x
      rw [← enorm_neg]
      congr 1
      simp [Finset.sum_range_succ]
      ring
    simp only [e, pow_one] at h
    exact h
  · unfold cvE
    congr 1; funext x
    rw [mul_assoc, hj γ _ hγ]
  · exact tr hc ν κ (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))) (fun g => hM y g hy) g
  · unfold cvE
    rw [← integral_const_mul]
    congr 1; funext x
    rw [mul_assoc, h]; ring
  · have h := (coefficient_archConvolution_comm hc hp hbx ha ht ν c hκ hfin ⟨hF, C, hb⟩ (m + 1 - 1 - p)).2
    show coF c (cvE ν κ F) _ g = _
    rw [h]; rfl

end GeneralLinearForms.Proofs₂.ArchimedeanKernelConvolution₂
