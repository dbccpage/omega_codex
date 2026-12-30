import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.PositivityInjectivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.a5_l2f

theorem real_char (f : ℝ → ℂ) (hc : Continuous f) (hm : ∀ s t, f (s + t) = f s * f t) (hn : ∀ t, ‖f t‖ = 1) :
    ∃ c : ℝ, ∀ t : ℝ, f t = Complex.exp (Complex.I * c * t) := by
  have f0 : f 0 = 1 := by
    have h := hm 0 0
    rw [add_zero] at h
    have hne : f 0 ≠ 0 := fun e => by simpa [e] using hn 0
    exact mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hc.continuousAt (1 / 2) (by norm_num)
  set d := δ / 2 with hd
  have d0 : 0 < d := by positivity
  have hle : ∀ s ∈ Set.uIoc 0 d, ‖f s - 1‖ ≤ 1 / 2 := fun s hs => by
    rw [Set.uIoc_of_le d0.le] at hs
    have := hδ (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
    rw [dist_eq_norm, f0] at this
    exact this.le
  set A := ∫ s in (0 : ℝ)..d, f s with hA
  have hA0 : A ≠ 0 := by
    intro h0
    have e : ∫ s in (0 : ℝ)..d, (f s - 1) = A - d := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [e, h0, zero_sub, norm_neg, sub_zero, abs_of_pos d0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos d0] at b
    linarith
  set F : ℝ → ℂ := fun x => ∫ s in (0 : ℝ)..x, f s with hF
  have hFd : ∀ x, HasDerivAt F (f x) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have key : ∀ t, f t = (F (t + d) - F t) / A := fun t => by
    rw [eq_div_iff hA0, hA, ← intervalIntegral.integral_const_mul]
    have e1 : ∫ s in (0 : ℝ)..d, f t * f s = ∫ s in (0 : ℝ)..d, f (t + s) :=
      intervalIntegral.integral_congr fun s _ => (hm t s).symm
    rw [e1, intervalIntegral.integral_comp_add_left (fun s => f s) t, add_zero, hF,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  set k := (f d - 1) / A with hk
  have hder : ∀ t, HasDerivAt f (f t * k) t := fun t => by
    have h1 : HasDerivAt (fun t => (F (t + d) - F t) / A) ((f (t + d) - f t) / A) t :=
      (((hFd (t + d)).comp_add_const t d).sub (hFd t)).div_const A
    have e : (fun t => (F (t + d) - F t) / A) = f := funext fun t => (key t).symm
    rw [e] at h1
    convert h1 using 1
    rw [hk, hm]
    ring
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-k * t)) (Complex.exp (-k * t) * (-k * 1)) t :=
    fun t => ((hasDerivAt_id t).ofReal_comp.const_mul (-k)).cexp
  have hd0 : ∀ t, HasDerivAt (fun t : ℝ => f t * Complex.exp (-k * t)) 0 t := fun t => by
    refine ((hder t).mul (hexp t)).congr_deriv ?_
    ring
  have hf : ∀ t : ℝ, f t = Complex.exp (k * t) := fun t => by
    have h := is_const_of_deriv_eq_zero (fun t => (hd0 t).differentiableAt) (fun t => (hd0 t).deriv) t 0
    rw [f0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_mul, Complex.exp_neg,
      mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h
    exact h
  have hre : k.re = 0 := by
    have h := hn 1
    rw [hf, Complex.norm_exp, Complex.ofReal_one, mul_one, Real.exp_eq_one_iff] at h
    exact h
  refine ⟨k.im, fun t => ?_⟩
  rw [hf, show k = Complex.I * k.im from Complex.ext (by simp [hre]) (by simp)]
  simp

theorem addChar_form (ψ : AddChar ℂ Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hR : ∀ x : ℝ, ψ (x : ℂ) = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℂ, (ψ z : ℂ) = Complex.exp (Complex.I * c * z.im) := by
  obtain ⟨c, hψ⟩ := real_char (fun t : ℝ => (ψ ((t : ℂ) * Complex.I) : ℂ))
    (continuous_subtype_val.comp (hc.comp (Complex.continuous_ofReal.mul continuous_const)))
    (fun s t => by rw [Complex.ofReal_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul])
    (fun t => Circle.norm_coe _)
  have key : ∀ z : ℂ, (ψ z : ℂ) = Complex.exp (Complex.I * c * z.im) := by
    intro z
    have h : ψ z = ψ ((z.im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im z, AddChar.map_add_eq_mul, hR, one_mul]
    rw [h, hψ]
  refine ⟨c, ?_, key⟩
  intro h0
  apply h1
  refine DFunLike.ext _ _ fun z => Circle.ext ?_
  rw [key z, h0]
  simp

theorem fourier_inj (m : ℕ) (f : (Fin m → ℝ) → ℂ) (hc : Continuous f) (hi : Integrable f)
    (h : ∀ ξ : Fin m → ℝ, ∫ t, f t * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * t i)) = 0) : f = 0 := by
  let g : EuclideanSpace ℝ (Fin m) → ℂ := fun v => f (WithLp.ofLp v)
  have hgc : Continuous g := hc.comp (PiLp.continuous_ofLp 2 _)
  have mp := PiLp.volume_preserving_ofLp (Fin m)
  have hgi : Integrable g := mp.integrable_comp_of_integrable hi
  have hF : 𝓕 g = 0 := by
    funext w
    rw [Real.fourier_eq', Pi.zero_apply, ← (PiLp.volume_preserving_toLp (Fin m)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
    refine Eq.trans ?_ (h (fun i => 2 * Real.pi * w i))
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [g, smul_eq_mul]
    rw [mul_comm]
    congr 1
    congr 1
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hi2 : Integrable (𝓕 g) := by
    rw [hF]
    exact integrable_zero _ _ _
  have hg := hgc.fourierInv_fourier_eq hgi hi2
  funext t
  have e : f t = 𝓕⁻ (𝓕 g) (WithLp.toLp 2 t) := by rw [hg]
  rw [e, hF, Real.fourierInv_eq]
  simp

end ArtinGaloisProofs.a5_l2f

theorem ArtinGalois.EllipticWhittakerLocal.fourierInjectivity_holds : ArtinGalois.EllipticWhittakerLocal.L2F := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2F ArtinGalois.EllipticWhittakerLocal.CharacterFormFourierInjective
  exact ⟨ArtinGaloisProofs.a5_l2f.addChar_form, ArtinGaloisProofs.a5_l2f.fourier_inj⟩
