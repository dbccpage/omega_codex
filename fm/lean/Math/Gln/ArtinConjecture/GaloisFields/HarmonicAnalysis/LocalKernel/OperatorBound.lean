import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Translation
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem cs (h : X → ℂ) (hh : Continuous h) : (∫ x, ‖h x‖ ∂μ) ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 ∂μ := by
  set m := ∫ x, ‖h x‖ ∂μ
  have hi1 : Integrable (fun x => ‖h x‖) μ :=
    hh.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => ‖h x‖ ^ 2) μ :=
    (hh.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : 0 ≤ ∫ x, (‖h x‖ - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have e2 : ∫ x, (‖h x‖ - m) ^ 2 ∂μ = ∫ x, ‖h x‖ ^ 2 ∂μ - 2 * m * m + m ^ 2 := by
    have e1 : (fun x => (‖h x‖ - m) ^ 2) = fun x => (‖h x‖ ^ 2 - 2 * m * ‖h x‖) + m ^ 2 := by
      ext x; ring
    rw [e1, integral_add _ (integrable_const (m ^ 2)),
      integral_sub hi2 (hi1.const_mul (2 * m)), integral_const_mul]
    · simp [m]
    · exact hi2.sub (hi1.const_mul (2 * m))
  nlinarith

theorem integral_kernel_operator_sq_le (E : ℕ → Submodule ℂ (X → ℂ)) (hmono : Monotone E)
    (hmul : ∀ j j', ∀ f ∈ E j, ∀ f' ∈ E j', f * f' ∈ E (j + j')) (hcj : ∀ j, ∀ f ∈ E j, star f ∈ E j)
    {d : ℕ} (e : Fin d → X → ℂ) (hc : ∀ a, Continuous (e a)) (j : Fin d → ℕ) (hjE : ∀ a, e a ∈ E (j a))
    (N : ℕ → ℝ) (hN : ∀ a x, ‖e a x‖ ≤ N (j a)) (w : ℕ → ℝ) (hw : ∀ l, 0 ≤ w l)
    (k : ℕ) (h : X → ℂ) (hh : Continuous h) (horth : ∀ f ∈ E k, ∫ x, h x * f x ∂μ = 0) (C : ℝ)
    (hC : ∑ a, ∑ b, (if k < j a + j b then w (j a) * w (j b) * (N (j a) * N (j b)) ^ 2 else 0) ≤ C) :
    ∫ x, ‖∫ x', ((‖∑ a, (w (j a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ‖ ^ 2 ∂μ ≤
      C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ := by
  set C' := ∑ a, ∑ b, (if k < j a + j b then w (j a) * w (j b) * (N (j a) * N (j b)) ^ 2 else 0) with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (sq_nonneg _)
    · exact le_rfl))
  set m := ∫ x, ‖h x‖ ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun x => norm_nonneg _)
  let I : Fin d → Fin d → ℂ := fun a b => ∫ x', e a x' * conj (e b x') * h x' ∂μ
  have hI0 : ∀ a b, j a + j b ≤ k → I a b = 0 := by
    intro a b hle
    have hmem : e a * star (e b) ∈ E k := hmono hle (hmul _ _ _ (hjE a) _ (hcj _ _ (hjE b)))
    have := horth _ hmem
    show ∫ x', e a x' * conj (e b x') * h x' ∂μ = 0
    rw [← this]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def]; ring
  have hIb : ∀ a b, ‖I a b‖ ≤ N (j a) * N (j b) * m := by
    intro a b
    have ha := hc a; have hb := hc b
    calc ‖I a b‖ ≤ ∫ x', ‖e a x' * conj (e b x') * h x'‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x', N (j a) * N (j b) * ‖h x'‖ ∂μ := by
          apply integral_mono
          · exact (by fun_prop : Continuous fun x' => ‖e a x' * conj (e b x') * h x'‖).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (by fun_prop : Continuous fun x' => N (j a) * N (j b) * ‖h x'‖).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · intro x'
            simp only [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hN a x') (hN b x') (norm_nonneg _)
              ((norm_nonneg _).trans (hN a x'))) (norm_nonneg _)
      _ = N (j a) * N (j b) * m := integral_const_mul _ _
  have hT : ∀ x, ∫ x', ((‖∑ a, (w (j a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ =
      ∑ a, ∑ b, (if k < j a + j b then ((w (j a) * w (j b) : ℝ) : ℂ) * (conj (e a x) * e b x) * I a b else 0) := by
    intro x
    have hK : ∀ x', ((‖∑ a, (w (j a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) * h x' =
        ∑ a, ∑ b, ((w (j a) * w (j b) : ℝ) : ℂ) * (conj (e a x) * e b x) * (e a x' * conj (e b x') * h x') := by
      intro x'
      have hz : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
        intro z; rw [Complex.mul_conj']; push_cast; ring
      rw [hz, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      push_cast; ring
    simp_rw [hK]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [integral_const_mul]
        split_ifs with hlt
        · rfl
        · rw [show (∫ x', e a x' * conj (e b x') * h x' ∂μ) = 0 from hI0 a b (not_lt.mp hlt), mul_zero]
      · intro b _
        have ha := hc a; have hb := hc b
        exact intg μ (by fun_prop)
    · intro a _
      have ha := hc a
      refine integrable_finset_sum _ (fun b _ => ?_)
      have hb := hc b
      exact intg μ (by fun_prop)
  have hpt : ∀ x, ‖∫ x', ((‖∑ a, (w (j a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ‖ ≤ C' * m := by
    intro x
    rw [hT x, hC', Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
    split_ifs
    · have hww : 0 ≤ w (j a) * w (j b) := mul_nonneg (hw _) (hw _)
      have hNa : 0 ≤ N (j a) := (norm_nonneg _).trans (hN a x)
      have hNb : 0 ≤ N (j b) := (norm_nonneg _).trans (hN b x)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hww]
      have hEE : ‖e a x‖ * ‖e b x‖ ≤ N (j a) * N (j b) :=
        mul_le_mul (hN a x) (hN b x) (norm_nonneg _) hNa
      calc w (j a) * w (j b) * (‖e a x‖ * ‖e b x‖) * ‖I a b‖
          ≤ w (j a) * w (j b) * (N (j a) * N (j b)) * (N (j a) * N (j b) * m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEE hww) (hIb a b) (norm_nonneg _)
              (mul_nonneg hww (mul_nonneg hNa hNb))
        _ = w (j a) * w (j b) * (N (j a) * N (j b)) ^ 2 * m := by ring
    · simp
  calc ∫ x, ‖∫ x', ((‖∑ a, (w (j a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) * h x' ∂μ‖ ^ 2 ∂μ
      ≤ ∫ x, (C' * m) ^ 2 ∂μ := integral_mono_of_nonneg (ae_of_all _ (fun x => sq_nonneg _))
          (integrable_const _) (ae_of_all _ (fun x => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2))
    _ = C' ^ 2 * m ^ 2 := by simp; ring
    _ ≤ C' ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_left (cs μ h hh) (sq_nonneg _)
    _ ≤ C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC'0 hC 2)
          (integral_nonneg (fun x => sq_nonneg _))

end ArtinGaloisProofs.LocalKernelBound
