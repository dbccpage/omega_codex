import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.Continuity

open MeasureTheory Complex
open scoped SchwartzMap FourierTransform ComplexConjugate

namespace GeneralLinearForms.Proofs₂.PartialFourierDecay
open GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanWhittaker
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

variable (𝕜 ι) in
noncomputable def LL : (ι → 𝕜) →L[ℝ] (ι → 𝕜) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.compL ℝ (ι → 𝕜) 𝕜 ℝ ((-(dd 𝕜 : ℝ)) • RCLike.reCLM)).comp
    ((ContinuousLinearMap.mul ℝ 𝕜).bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i))

lemma traceForm_apply₂ (z v : ι → 𝕜) : LL 𝕜 ι z v = -(dd 𝕜 : ℝ) * RCLike.re (∑ i, z i * v i) := by
  simp [LL]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

lemma addChar_eq_exp (x : 𝕜) : ek x = exp (((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I) := by
  unfold ek
  congr 1
  push_cast
  ring

lemma norm_addChar₄ (x : 𝕜) : ‖ek x‖ = 1 := by rw [addChar_eq_exp, norm_exp_ofReal_mul_I]

lemma continuous_addChar₃ : Continuous (ek : 𝕜 → ℂ) := by
  have : (ek : 𝕜 → ℂ) = fun x => exp (((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I) := funext addChar_eq_exp
  rw [this]
  have h : Continuous fun x : 𝕜 => (RCLike.re x : ℝ) := RCLike.continuous_re
  fun_prop

lemma fe [MeasurableSpace 𝕜] (ν : Measure (ι → 𝕜)) (f : (ι → 𝕜) → ℂ) (v : ι → 𝕜) :
    VectorFourier.fourierIntegral 𝐞 ν (LL 𝕜 ι).toLinearMap₁₂ f v = ∫ z, f z * ek (∑ i, z i * v i) ∂ν := by
  unfold VectorFourier.fourierIntegral
  congr 1
  funext z
  rw [addChar_eq_exp, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
  congr 3
  have h : ((LL 𝕜 ι).toLinearMap₁₂ z) v = LL 𝕜 ι z v := rfl
  rw [h, traceForm_apply₂]
  ring

lemma one_le_realDegree_cast : (1 : ℝ) ≤ dd 𝕜 := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this

lemma abs_traceForm_single_conj [DecidableEq ι] (v : ι → 𝕜) (i : ι) : |LL 𝕜 ι (Pi.single i (conj (v i))) v| = dd 𝕜 * ‖v i‖ ^ 2 := by
  have : ∑ j, (Pi.single i (conj (v i)) : ι → 𝕜) j * v j = conj (v i) * v i := by
    simp [Pi.single_apply]
  rw [traceForm_apply₂, this, RCLike.conj_mul]
  have h2 : RCLike.re (((‖v i‖ : 𝕜)) ^ 2) = ‖v i‖ ^ 2 := by
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h2, neg_mul, abs_neg, abs_of_nonneg (by positivity)]

theorem main : St_rc → PiSchwartzFourierInversion → PartialFourierRapidDecay₂ := by
  intro _ _ 𝕜 _ _ _ μ hSD ι F _ _ _ Ψ
  classical
  have := hSD.1
  constructor
  · apply cont (Measure.pi fun _ : ι => μ) (fun z v : ι → 𝕜 => ek (∑ i, z i * v i)) _ (fun z v => (norm_addChar₄ _).le) Ψ
    exact continuous_addChar₃.comp (by fun_prop)
  intro N
  obtain ⟨C0, h0⟩ := four (Measure.pi fun _ : ι => μ) (LL 𝕜 ι) Ψ 0 N
  obtain ⟨CN, hN⟩ := four (Measure.pi fun _ : ι => μ) (LL 𝕜 ι) Ψ N N
  refine ⟨2 ^ N * max C0 CN, fun v w => ?_⟩
  have a0 := h0 0 v w
  rw [fe] at a0
  simp only [pow_zero, one_mul] at a0
  set X := ‖∫ z, Ψ (z, w) * ek (∑ i, z i * v i) ∂Measure.pi fun _ : ι => μ‖ with hX
  have hXn : 0 ≤ X := norm_nonneg _
  set Y := X * (1 + ‖w‖) ^ N with hY
  have hYn : 0 ≤ Y := by positivity
  have s1 : X * (1 + ‖v‖ + ‖w‖) ^ N ≤ Y * (1 + ‖v‖) ^ N := by
    rw [hY, mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hXn
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [norm_nonneg v, norm_nonneg w]
  refine s1.trans ?_
  by_cases hv : ‖v‖ ≤ 1
  · calc Y * (1 + ‖v‖) ^ N ≤ Y * 2 ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hYn
      _ ≤ max C0 CN * 2 ^ N := mul_le_mul_of_nonneg_right (a0.trans (le_max_left _ _)) (by positivity)
      _ = _ := mul_comm _ _
  · push Not at hv
    obtain ⟨i, hi⟩ : ∃ i, ‖v‖ ≤ ‖v i‖ := by
      by_contra hcon
      push Not at hcon
      exact lt_irrefl _ ((pi_norm_lt_iff (by linarith)).2 hcon)
    have aN := hN (Pi.single i (conj (v i))) v w
    rw [fe, abs_traceForm_single_conj, ← hX, mul_assoc, ← hY, Pi.norm_single, RCLike.norm_conj] at aN
    set r := ‖v i‖ with hr
    have hr1 : 1 < r := hv.trans_le hi
    have hrN : 0 < r ^ N := by positivity
    have b1 : r ^ N * (r ^ N * Y) ≤ r ^ N * CN := by
      refine le_trans ?_ aN
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      apply mul_le_mul_of_nonneg_right _ hYn
      apply pow_le_pow_left₀ (by positivity)
      have := one_le_realDegree_cast (𝕜 := 𝕜)
      nlinarith [sq_nonneg r]
    have b2 : r ^ N * Y ≤ CN := le_of_mul_le_mul_left b1 hrN
    calc Y * (1 + ‖v‖) ^ N ≤ Y * (2 * r) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hYn
      _ = 2 ^ N * (r ^ N * Y) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * max C0 CN := mul_le_mul_of_nonneg_left (b2.trans (le_max_right _ _)) (by positivity)

end GeneralLinearForms.Proofs₂.PartialFourierDecay
