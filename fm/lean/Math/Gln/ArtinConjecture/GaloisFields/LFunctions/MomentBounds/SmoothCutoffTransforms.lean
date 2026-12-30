import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff FourierTransform
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW

structure TwiceDiffBoundedCut (C lo hi : ℝ) (η : ℝ → ℂ) : Prop where
  cd : ContDiff ℝ 2 η
  supp : tsupport η ⊆ Set.Icc lo hi
  le : lo ≤ hi
  bd : ∀ ν, ‖η ν‖ ≤ C ∧ ‖iteratedDeriv 2 η ν‖ ≤ C

variable {C lo hi : ℝ} {η : ℝ → ℂ}

theorem TwiceDiffBoundedCut.nonneg (h : TwiceDiffBoundedCut C lo hi η) : 0 ≤ C := le_trans (norm_nonneg _) (h.bd 0).1

theorem TwiceDiffBoundedCut.cpt (h : TwiceDiffBoundedCut C lo hi η) : HasCompactSupport η :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport η) h.supp

theorem TwiceDiffBoundedCut.zero (h : TwiceDiffBoundedCut C lo hi η) (ν : ℝ) (hν : ν < lo ∨ hi < ν) : η ν = 0 := by
  by_contra hh
  have := h.supp (subset_tsupport η hh)
  rcases hν with hν | hν
  · linarith [this.1]
  · linarith [this.2]

theorem hat_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℂ) :
    hat (deriv f) z = -(z * hat f z) := by
  have hd : ∀ ν : ℝ, HasDerivAt (fun ν : ℝ => exp (z * ν)) (exp (z * ν) * z) ν := by
    intro ν
    have h1 : HasDerivAt (fun ν : ℝ => z * (ν : ℂ)) z ν := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ν)).const_mul z
    exact h1.cexp
  have hf' : ∀ ν, HasDerivAt f (deriv f ν) ν := fun ν =>
    ((hf.differentiable one_ne_zero) ν).hasDerivAt
  have hcf : Continuous f := hf.continuous
  have hcd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hce : Continuous fun ν : ℝ => exp (z * ν) := by fun_prop
  have key := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (u := f)
    (v := fun ν : ℝ => exp (z * ν)) (fun ν _ => hf' ν) (fun ν _ => hd ν)
    (Continuous.integrable_of_hasCompactSupport (hcf.mul (hce.mul continuous_const)) hc.mul_right)
    (Continuous.integrable_of_hasCompactSupport (hcd.mul hce) hc.deriv.mul_right)
    (Continuous.integrable_of_hasCompactSupport (hcf.mul hce) hc.mul_right)
  unfold hat
  rw [← integral_const_mul, ← neg_eq_iff_eq_neg]
  rw [← key]
  apply integral_congr_ae
  filter_upwards with ν
  ring

theorem TwiceDiffBoundedCut.bound (h : TwiceDiffBoundedCut C lo hi η) (x t : ℝ) : ‖hat η (x + t * I)‖ ≤
    2 * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)) * (1 + t ^ 2)⁻¹ := by
  set z : ℂ := x + t * I with hz
  set E := Real.exp (x * lo) + Real.exp (x * hi) with hE
  have hC := h.nonneg
  have h1 : ContDiff ℝ 1 η := h.cd.of_le (by norm_num)
  have h1' : ContDiff ℝ 1 (deriv η) := by
    have := h.cd
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have est : ∀ f : ℝ → ℂ, (∀ ν, ‖f ν‖ ≤ C) → (∀ ν, ν ∉ Set.Icc lo hi → f ν = 0) →
      ‖hat f z‖ ≤ C * (hi - lo) * E := by
    intro f hb hs
    unfold hat
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc lo hi)
      (fun ν hν => by rw [hs ν hν, zero_mul])]
    refine le_trans (norm_setIntegral_le_of_norm_le_const (C := C * E) measure_Icc_lt_top ?_) ?_
    · intro ν hν
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul (hb ν) ?_ (Real.exp_nonneg _) hC
      have e : (z * (ν : ℂ)).re = x * ν := by simp [hz]
      rw [e]
      rcases le_total 0 x with hx | hx
      · have : Real.exp (x * ν) ≤ Real.exp (x * hi) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hν.2 hx)
        linarith [Real.exp_nonneg (x * lo)]
      · have : Real.exp (x * ν) ≤ Real.exp (x * lo) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hν.1 hx)
        linarith [Real.exp_nonneg (x * hi)]
    · rw [Real.volume_real_Icc_of_le h.le]
      linarith
  have hs : ∀ ν, ν ∉ Set.Icc lo hi → η ν = 0 := fun ν hν => by
    by_contra hh; exact hν (h.supp (subset_tsupport η hh))
  have a := est η (fun ν => (h.bd ν).1) hs
  have b := est (deriv (deriv η)) (fun ν => by
      simpa [iteratedDeriv_succ, iteratedDeriv_zero] using (h.bd ν).2) (fun ν hν => by
      by_contra hh
      exact hν (h.supp (tsupport_deriv_subset (tsupport_deriv_subset (subset_tsupport _ hh)))))
  rw [hat_deriv h1' h.cpt.deriv, hat_deriv h1 h.cpt] at b
  simp only [norm_neg, norm_mul] at b
  have ht : t ^ 2 ≤ ‖z‖ * ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [show z.im = t by simp [hz]] at this
    nlinarith [abs_nonneg t, sq_abs t]
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (hat η z))]

theorem TwiceDiffBoundedCut.continuous (h : TwiceDiffBoundedCut C lo hi η) (x : ℝ) : Continuous fun t : ℝ => hat η (x + t * I) := by
  unfold hat
  refine continuous_parametric_integral_of_continuous (s := Set.Icc lo hi) ?_ isCompact_Icc
    |>.congr fun t => setIntegral_eq_integral_of_forall_compl_eq_zero fun ν hν => ?_
  · have := h.cd.continuous
    fun_prop
  · rw [show η ν = 0 by by_contra hh; exact hν (h.supp (subset_tsupport η hh)), zero_mul]

theorem TwiceDiffBoundedCut.line (h : TwiceDiffBoundedCut C lo hi η) (x : ℝ) : Integrable (fun t : ℝ => hat η (x + t * I)) ∧
    ∫ t : ℝ, ‖hat η (x + t * I)‖ ≤
      2 * Real.pi * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)) := by
  have hi' := integrable_inv_one_add_sq.const_mul
    (2 * C * (hi - lo) * (Real.exp (x * lo) + Real.exp (x * hi)))
  have hint : Integrable (fun t : ℝ => hat η (x + t * I)) :=
    hi'.mono' (h.continuous x).aestronglyMeasurable (ae_of_all _ fun t => h.bound x t)
  refine ⟨hint, (integral_mono hint.norm hi' fun t => h.bound x t).trans_eq ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  ring

theorem TwiceDiffBoundedCut.inv (h : TwiceDiffBoundedCut C lo hi η) (x ν : ℝ) :
    ∫ t : ℝ, hat η (x + t * I) * exp (-((x + t * I) * ν)) = 2 * Real.pi * η ν := by
  set g : ℝ → ℂ := fun v => η v * exp ((x : ℂ) * v) with hg
  have hgc : Continuous g := by have := h.cd.continuous; fun_prop
  have hF : ∀ w : ℝ, (𝓕 g) w = hat η (x + (-2 * Real.pi * w : ℝ) * I) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold hat
    apply integral_congr_ae
    filter_upwards with v
    rw [smul_eq_mul, hg]
    dsimp only
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFi : Integrable (𝓕 g) := by
    rw [funext hF]
    exact (h.line x).1.comp_mul_left' (R := -2 * Real.pi) (by simp [Real.pi_ne_zero])
  have key := congrFun (hgc.fourierInv_fourier_eq
    (hgc.integrable_of_hasCompactSupport h.cpt.mul_right) hFi) ν
  rw [Real.fourierInv_eq'] at key
  set Φ : ℝ → ℂ := fun t => hat η (x + t * I) * exp (-((t : ℂ) * I * ν)) with hΦ
  have hk : ∫ w : ℝ, Φ (-2 * Real.pi * w) = g ν := by
    rw [← key]
    apply integral_congr_ae
    filter_upwards with w
    rw [hΦ, smul_eq_mul, hF, mul_comm (exp _)]
    dsimp only
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [Measure.integral_comp_mul_left Φ] at hk
  have hs : ∫ t, Φ t = 2 * Real.pi * g ν := by
    rw [← hk, Complex.real_smul]
    have : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, neg_mul, abs_neg, abs_of_pos Real.two_pi_pos]
    rw [this]
    push_cast
    field_simp
  calc _ = ∫ t, Φ t * exp (-((x : ℂ) * ν)) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hΦ]; dsimp only
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring
    _ = _ := by
        rw [integral_mul_const, hs, hg]; dsimp only
        have : exp ((x : ℂ) * ν) * exp (-((x : ℂ) * ν)) = 1 := by rw [← Complex.exp_add]; simp
        linear_combination (2 * (Real.pi : ℂ) * η ν) * this

def twoPointCutoff (a b : ℝ) (ν : ℝ) : ℂ :=
  (Real.smoothTransition (ν + a) * Real.smoothTransition (b - ν) : ℝ)

theorem st_symm (x : ℝ) : 1 - Real.smoothTransition (1 - x) = Real.smoothTransition x := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel, eq_comm, eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - x)), ← add_div]
  exact div_self (ne_of_gt (Real.smoothTransition.pos_denom x))

theorem exists_twiceDiffBoundedCut_twoPointCutoff : ∃ C : ℝ, ∀ a b : ℝ, 0 ≤ a + b → TwiceDiffBoundedCut C (-a) b (twoPointCutoff a b) := by
  set S := Real.smoothTransition with hS
  have hc : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hd1 : ∀ k : ℕ, 1 ≤ k → ∃ K, ∀ x, ‖iteratedDeriv k S x‖ ≤ K := by
    intro k hk
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hc.continuous_iteratedDeriv k (mod_cast le_top)).continuousOn
    refine ⟨max K 0, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · exact (hK x hx).trans (le_max_left _ _)
    · have hev : S =ᶠ[nhds x] fun _ => if x < 0 then (0:ℝ) else 1 := by
        simp only [Set.mem_Icc, not_and, not_le] at hx
        by_cases h0 : x < 0
        · filter_upwards [eventually_lt_nhds h0] with y hy
          simp [h0, hS, Real.smoothTransition.zero_of_nonpos hy.le]
        · filter_upwards [eventually_gt_nhds (hx (not_lt.1 h0))] with y hy
          simp [h0, hS, Real.smoothTransition.one_of_one_le hy.le]
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
      simp [Nat.one_le_iff_ne_zero.1 hk]
  obtain ⟨K₁, h1⟩ := hd1 1 le_rfl
  obtain ⟨K₂, h2⟩ := hd1 2 (by norm_num)
  have n1 : 0 ≤ K₁ := le_trans (norm_nonneg _) (h1 0)
  have n2 : 0 ≤ K₂ := le_trans (norm_nonneg _) (h2 0)
  refine ⟨1 + (K₂ + 2 * K₁ * K₁ + K₂), fun a b hab => ⟨?_, ?_, by linarith, fun ν => ?_⟩⟩
  · exact Complex.ofRealCLM.contDiff.comp (((hc.comp (contDiff_id.add contDiff_const)).mul
      (hc.comp (contDiff_const.sub contDiff_id))).of_le (by exact WithTop.coe_le_coe.2 le_top))
  · refine closure_minimal (fun ν hν => ?_) isClosed_Icc
    by_contra hh
    apply hν
    simp only [Set.mem_Icc, not_and_or, not_le] at hh
    rcases hh with hh | hh
    · simp [twoPointCutoff, Real.smoothTransition.zero_of_nonpos (show ν + a ≤ 0 by linarith)]
    · simp [twoPointCutoff, Real.smoothTransition.zero_of_nonpos (show b - ν ≤ 0 by linarith)]
  · have b0 : ∀ x, |S x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]; exact Real.smoothTransition.le_one x
    constructor
    · simp only [twoPointCutoff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      nlinarith [b0 (ν + a), b0 (b - ν), abs_nonneg (S (ν + a)), abs_nonneg (S (b - ν))]
    have hd : ∀ x, HasDerivAt S (iteratedDeriv 1 S x) x := fun x => by
      rw [iteratedDeriv_one]; exact (hc.differentiable (by simp) x).hasDerivAt
    have hd' : ∀ x, HasDerivAt (iteratedDeriv 1 S) (iteratedDeriv 2 S x) x := fun x => by
      rw [show iteratedDeriv 2 S = deriv (iteratedDeriv 1 S) from iteratedDeriv_succ]
      exact ((hc.differentiable_iteratedDeriv 1 (mod_cast ENat.natCast_lt_top 1)) x).hasDerivAt
    have e1 : deriv (twoPointCutoff a b) = fun x : ℝ => ((iteratedDeriv 1 S (x + a) * S (b - x) -
        S (x + a) * iteratedDeriv 1 S (b - x) : ℝ) : ℂ) := by
      funext x
      have := ((hd (x + a)).comp_add_const x a).mul ((hd (b - x)).comp x ((hasDerivAt_id x).const_sub b))
      refine HasDerivAt.deriv ?_
      exact (this.congr_deriv (by simp only [Function.comp_apply]; ring)).ofReal_comp
    have e2 := (((hd' (ν + a)).comp_add_const ν a).mul ((hd (b - ν)).comp ν ((hasDerivAt_id ν).const_sub b))).sub
      (((hd (ν + a)).comp_add_const ν a).mul ((hd' (b - ν)).comp ν ((hasDerivAt_id ν).const_sub b)))
    rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
    erw [e2.ofReal_comp.deriv]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have p1 : ∀ x, |iteratedDeriv 1 S x| ≤ K₁ := fun x => Real.norm_eq_abs _ ▸ h1 x
    have p2 : ∀ x, |iteratedDeriv 2 S x| ≤ K₂ := fun x => Real.norm_eq_abs _ ▸ h2 x
    have q : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} hx hy => by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
    have u1 := abs_le.1 (q (p2 (ν + a)) (b0 (b - ν)))
    have u2 := abs_le.1 (q (p1 (ν + a)) (p1 (b - ν)))
    have u3 := abs_le.1 (q (b0 (ν + a)) (p2 (b - ν)))
    simp only [Function.comp_apply, id]
    rw [abs_le]; constructor <;> nlinarith

theorem integral_norm_kk_line_le (h : ArtinGalois.LabelledConfigurationBounds.CutInt) : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    Integrable (fun t : ℝ => kk (σ + t * I)) ∧ ∫ t : ℝ, ‖kk (σ + t * I)‖ ≤ K / σ := by
  obtain ⟨G, hG, -, hk, hb⟩ := h.2
  obtain ⟨K, hK⟩ := hb 2 1
  refine ⟨max K 0 * Real.pi, by positivity, fun σ h0 h1 => ?_⟩
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 0 := fun t e => by have := hre t; simp [e] at this; linarith
  have e : (fun t : ℝ => kk (σ + t * I)) = fun t : ℝ => G (σ + t * I) / (σ + t * I) :=
    funext fun t => hk _ (by rw [hre]; exact h0)
  have hbd : ∀ t : ℝ, ‖G (σ + t * I) / (σ + t * I)‖ ≤ max K 0 / σ * (1 + t ^ 2)⁻¹ := by
    intro t
    have a := hK (σ + t * I) (by rw [hre, abs_of_pos h0]; exact h1)
    set n := ‖(σ : ℂ) + t * I‖ with hn
    have b : σ ≤ n := by
      have := Complex.re_le_norm ((σ : ℂ) + t * I)
      rwa [hre] at this
    have c : |t| ≤ n := by simpa using Complex.abs_im_le_norm ((σ : ℂ) + t * I)
    have d : (1 + n) ^ (-((2:ℕ) : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t, sq_abs t])
    rw [norm_div]
    refine le_trans (div_le_div₀ (by positivity) (le_trans a ?_) h0 b) (le_of_eq ?_) (b := max K 0 * (1 + t ^ 2)⁻¹ / σ)
    · exact mul_le_mul (le_max_left _ _) d (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
    · ring
  rw [e]
  have hi' := integrable_inv_one_add_sq.const_mul (max K 0 / σ)
  have hint : Integrable (fun t : ℝ => G (σ + t * I) / (σ + t * I)) :=
    hi'.mono' ((hG.continuous.comp (by fun_prop)).div (by fun_prop) hne).aestronglyMeasurable
      (ae_of_all _ hbd)
  refine ⟨hint, ?_⟩
  rw [show (fun t : ℝ => ‖kk (σ + t * I)‖) = fun t : ℝ => ‖G (σ + t * I) / (σ + t * I)‖ from
    funext fun t => congrArg norm (congrFun e t)]
  refine (integral_mono hint.norm hi' hbd).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  ring

end ArtinGaloisProofs.CutoffMomentBound
