import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.UnipotentEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

lemma exists_pbk_of_mem_II (hk1d : JacquetFunctionals.InducedSpaceStability) (hk2 : JacquetFunctionals.St_k2) (n : ℕ) (L : List CharacterEntry) (f : GL (Fin n) ℝ → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L) (N : ℕ) : ∃ B, PBk N f B := by
  have h : ∀ w : List (Fin n × Fin n × Bool), ∃ C, ∀ x ∈ {x : GL (Fin n) ℝ | IsUnitaryGL x}, ‖wordDerivative w f x‖ ≤ C := fun w =>
    (hk2 ℝ n).1.exists_bound_of_continuousOn (ModulusPowerProductNorm.f_cont _ ((hk1d ℝ n L f f hf hf).2.2.2.1 w).1).continuousOn
  choose C hC using h
  have fin := List.finite_length_le (Fin n × Fin n × Bool) N
  refine ⟨∑ w ∈ fin.toFinset, |C w|, fun w hw x hx => ?_⟩
  calc _ ≤ C w := hC w x hx
    _ ≤ |C w| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (fin.mem_toFinset.2 hw)

lemma norm_addChar_real (x : ℝ) : ‖ek x‖ = 1 := by
  unfold ek
  rw [Complex.norm_exp]
  simp

lemma addChar_add_real (x y : ℝ) : ek (x + y) = ek x * ek y := by
  unfold ek
  rw [← Complex.exp_add]; congr 1; simp; ring

lemma continuous_addChar_real : Continuous (ek : ℝ → ℂ) := by
  unfold ek
  simp only [RCLike.re_to_real]
  fun_prop

lemma continuous_corner₂ {i l : ℕ} : Continuous (lowerLeftEntry : (Fin l → Fin i → ℝ) → ℝ) := by
  unfold lowerLeftEntry
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs <;> fun_prop

lemma torusDiag_one_real (n : ℕ) : dg (fun _ : Fin n => (1 : ℝˣ)) = 1 := by
  ext1; simp [dg]

lemma jacquet_integral_integrable_and_norm_le (μ : Measure ℝ) {n₁ n₂ : ℕ} (e₁ e₂ : ℕ → ℝ) (C' : ℝ)
    (hj : ∀ Φ : GL (Fin (n₁ + n₂)) ℝ → ℝ≥0∞, Measurable Φ → (∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o →
      Φ (y * dg t * o) ≤ ENNReal.ofReal (∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val))) →
    ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o → ∫⁻ v, Φ (lo v * blockSwap₃ n₁ n₂ * (y * dg t * o)) ∂muM μ n₂ n₁ ≤
      ENNReal.ofReal (C' * ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₂ e₂ e₁ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val)))
    (Q : GL (Fin (n₁ + n₂)) ℝ → ℂ) (hQ : Continuous Q) (c : ℝ) (hc : 0 < c)
    (hb : ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ), Uni y → IsUnitaryGL o →
      ‖Q (y * dg t * o)‖ ≤ c * ∏ i : Fin (n₁ + n₂), md (t i).val ^ (ap n₁ e₁ e₂ i.val + (((n₁ + n₂ : ℕ) : ℝ) - 1) / 2 - i.val)) :
    Integrable (fun v => Q (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)) (muM μ n₂ n₁) ∧ ‖∫ v, Q (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v) ∂muM μ n₂ n₁‖ ≤ c * max C' 0 := by
  have u1 : Uni (1 : GL (Fin (n₁ + n₂)) ℝ) := fun a b _ => by simp [Matrix.one_apply]
  have k1 : IsUnitaryGL (1 : GL (Fin (n₁ + n₂)) ℝ) := by simp [IsUnitaryGL]
  have h1 := hj (fun g => ENNReal.ofReal (‖Q g‖ / c)) (ENNReal.measurable_ofReal.comp (hQ.norm.div_const c).measurable)
    (fun y t o hy ho => ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ hc, mul_comm]; exact hb y t o hy ho)) 1 (fun _ => 1) 1 u1 k1
  simp only [torusDiag_one_real, mul_one, Units.val_one, modulus_one_real, Real.one_rpow, Finset.prod_const_one] at h1
  have e : ∀ v : Fin n₂ → Fin n₁ → ℝ, ‖Q (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)‖ₑ = ENNReal.ofReal c * ENNReal.ofReal (‖Q (lo v * blockSwap₃ n₁ n₂)‖ / c) := fun v => by
    rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne', ← ofReal_norm, norm_mul, norm_addChar_real, mul_one]
  have h2 : ∫⁻ v, ‖Q (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)‖ₑ ∂muM μ n₂ n₁ ≤ ENNReal.ofReal (c * max C' 0) := by
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc.le]
    gcongr
    exact h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hm : Continuous fun v : Fin n₂ → Fin n₁ → ℝ => Q (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v) :=
    (hQ.comp (lo_cont.mul continuous_const)).mul (continuous_addChar_real.comp continuous_corner₂.neg)
  refine ⟨⟨hm.aestronglyMeasurable, lt_of_le_of_lt h2 ENNReal.ofReal_lt_top⟩, ?_⟩
  have h3 := (enorm_integral_le_lintegral_enorm _).trans h2
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

end GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
