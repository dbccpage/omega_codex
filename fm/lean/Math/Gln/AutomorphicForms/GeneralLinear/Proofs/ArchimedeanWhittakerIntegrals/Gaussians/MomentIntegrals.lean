import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.LineDerivative

open Filter Complex MeasureTheory Set
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜}

theorem E_int (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (n : ℕ) (hM : M μ n) : Integrable (E ε y n) μ :=
  Integrable.mono' hM (E_cont ε y n).aestronglyMeasurable (Eventually.of_forall fun x => (E_norm ε hε y n x).le)

theorem lE_int (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (n : ℕ) (hM : M μ (n + 1)) (l : 𝕜 → ℝ) (hl : Continuous l) (hb : ∀ x, |l x| ≤ ‖x‖) :
    Integrable (fun x => ((l x : ℝ) : ℂ) * E ε y n x) μ := by
  refine Integrable.mono' hM ((continuous_ofReal.comp hl).mul (E_cont ε y n)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, E_norm ε hε, norm_real, Real.norm_eq_abs, pow_succ' _ n, mul_assoc ‖x‖]
  exact mul_le_mul_of_nonneg_right (hb x) (by positivity)

theorem ibp [μ.IsAddHaarMeasure] (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (n : ℕ) (h0 : M μ (n - 1)) (h1 : M μ n) (h2 : M μ (n + 1)) (v : 𝕜) :
    (n : ℂ) * ce ε v * (∫ x, E ε y (n - 1) x ∂μ) + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (v * y) : ℝ) * (∫ x, E ε y n x ∂μ)
      - (2 * Real.pi * dd 𝕜 : ℂ) * ((RCLike.re v : ℝ) * (∫ x, ((RCLike.re x : ℝ) : ℂ) * E ε y n x ∂μ)
        + (RCLike.im v : ℝ) * (∫ x, ((RCLike.im x : ℝ) : ℂ) * E ε y n x ∂μ)) = 0 := by
  have j0 := E_int ε hε y _ h0
  have j1 := E_int ε hε y _ h1
  have jr := lE_int ε hε y n h2 RCLike.re RCLike.continuous_re RCLike.abs_re_le_norm
  have ji := lE_int ε hε y n h2 RCLike.im RCLike.continuous_im RCLike.abs_im_le_norm
  have i1 := j0.const_mul ((n : ℂ) * ce ε v)
  have i2 := j1.const_mul ((2 * Real.pi * I * dd 𝕜) * (RCLike.re (v * y) : ℝ))
  have i3a := jr.const_mul ((RCLike.re v : ℝ) : ℂ)
  have i3b := ji.const_mul ((RCLike.im v : ℝ) : ℂ)
  have i3 := (i3a.add i3b).const_mul (2 * Real.pi * dd 𝕜 : ℂ)
  have iD := (i1.add i2).sub i3
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (f := E ε y n)
    (g := fun _ => (1 : ℂ)) (g' := fun _ => 0) (v := v) (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simp only [ContinuousLinearMap.mul_apply', mul_one]; exact iD) (by simp) (by simpa using j1) (fun x _ => E_line ε y n x v) (fun x _ => hasDerivAt_const _ _)
  simp only [ContinuousLinearMap.mul_apply', mul_zero, integral_zero, mul_one] at key
  have key' := neg_eq_zero.mp key.symm
  rw [← key']
  symm
  have e1 := integral_sub (i1.add i2) i3
  have e2 := integral_add i1 i2
  have e3 := integral_add i3a i3b
  simp only [Pi.add_apply, integral_const_mul] at e1 e2 e3
  rw [e1, e2, e3]

theorem rec [μ.IsAddHaarMeasure] (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (n : ℕ) (h0 : M μ (n - 1)) (h1 : M μ n) (h2 : M μ (n + 1))
    (hj : (n : ℂ) * (1 - ((RCLike.im (RCLike.I : 𝕜) : ℝ) : ℂ)) = 0) :
    ∫ x, E ε y (n + 1) x ∂μ = I * ce (-ε) y * ∫ x, E ε y n x ∂μ := by
  have a1 := ibp ε hε y n h0 h1 h2 1
  have a2 := ibp ε hε y n h0 h1 h2 RCLike.I
  have jr := lE_int ε hε y n h2 RCLike.re RCLike.continuous_re RCLike.abs_re_le_norm
  have ji := lE_int ε hε y n h2 RCLike.im RCLike.continuous_im RCLike.abs_im_le_norm
  have c1 : ce ε (1 : 𝕜) = 1 := by simp [ce]
  have c2 : ce ε (RCLike.I : 𝕜) = (ε : ℂ) * ((RCLike.im (RCLike.I : 𝕜) : ℝ) : ℂ) * I := by simp [ce]
  have eI : RCLike.re (RCLike.I * y) = - RCLike.im y := by
    rw [RCLike.mul_re, RCLike.I_re, RCLike.I_im']; ring
  simp only [c1, one_mul, RCLike.one_re, RCLike.one_im, ofReal_one, ofReal_zero] at a1
  simp only [c2, eI, RCLike.I_re, ofReal_zero, ofReal_neg] at a2
  have hS : ((RCLike.im (RCLike.I : 𝕜) : ℝ) : ℂ) * (∫ x, ((RCLike.im x : ℝ) : ℂ) * E ε y n x ∂μ) = ∫ x, ((RCLike.im x : ℝ) : ℂ) * E ε y n x ∂μ := by
    rw [← integral_const_mul]
    congr 1; ext x
    rw [← mul_assoc, ← ofReal_mul, RCLike.I_im']
  have hJ : ∫ x, E ε y (n + 1) x ∂μ = (∫ x, ((RCLike.re x : ℝ) : ℂ) * E ε y n x ∂μ) + (ε : ℂ) * I * ∫ x, ((RCLike.im x : ℝ) : ℂ) * E ε y n x ∂μ := by
    rw [← integral_const_mul, ← integral_add jr (ji.const_mul _)]
    congr 1; ext x
    simp only [E, ce, pow_succ]; push_cast; ring
  have hεc : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
  have hd : (2 * Real.pi * dd 𝕜 : ℂ) ≠ 0 := by
    have h : 0 < dd 𝕜 := Module.finrank_pos
    have h' : (dd 𝕜 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [h', hp]
  rw [hJ, ← sub_eq_zero]
  refine (mul_eq_zero.mp (?_ : (2 * Real.pi * dd 𝕜 : ℂ) * _ = 0)).resolve_left hd
  simp only [ce]; push_cast
  set J' := ∫ x, E ε y (n - 1) x ∂μ
  set j := ((RCLike.im (RCLike.I : 𝕜) : ℝ) : ℂ)
  linear_combination -a1 - (ε : ℂ) * I * a2 - (2 * Real.pi * dd 𝕜 : ℂ) * ε * I * hS + (n : ℂ) * j * J' * I ^ 2 * hεc
    + (n : ℂ) * j * J' * I_sq + J' * hj

theorem all (hμ : IsSelfDualMeasure μ) (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (w : ℕ) (hM : ∀ n ≤ w, M μ n)
    (hj : RCLike.im (RCLike.I : 𝕜) = 1 ∨ w ≤ 1) :
    ∫ x, E ε y w x ∂μ = (I * ce (-ε) y) ^ w * cexp (-(Real.pi * dd 𝕜 : ℂ) * ‖y‖ ^ 2) := by
  have := hμ.1
  induction w with
  | zero => simpa [E, Q] using base 𝕜 μ hμ y
  | succ n ih =>
    rw [rec ε hε y n (hM _ (by omega)) (hM _ (by omega)) (hM _ le_rfl) ?_, ih (fun m hm => hM m (by omega)) (hj.imp id (by omega))]
    · ring
    · rcases hj with h | h
      · rw [h]; simp
      · have : n = 0 := by omega
        simp [this]

end GeneralLinearForms.Proofs₂.GaussianFourierTransform
