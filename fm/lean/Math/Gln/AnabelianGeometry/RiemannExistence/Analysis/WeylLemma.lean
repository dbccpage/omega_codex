import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology
open scoped Classical

def smoothCutoff₂ (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

lemma one_le_coe_top_enat : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

lemma smoothCutoff₂_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) smoothCutoff₂ :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma smoothCutoff₂_eq_zero {s : ℝ} (hs : s ≤ 1 / 2) : smoothCutoff₂ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smoothCutoff₂_eq_one {s : ℝ} (hs : 1 ≤ s) : smoothCutoff₂ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def smoothCutoffDeriv (s : ℝ) : ℝ := deriv smoothCutoff₂ s

lemma smoothCutoffDeriv_eq_zero {s : ℝ} (hs : s < 1 / 2 ∨ 1 < s) : smoothCutoffDeriv s = 0 := by
  rcases hs with hs | hs
  · have : smoothCutoff₂ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht using smoothCutoff₂_eq_zero (le_of_lt ht)
    simp [smoothCutoffDeriv, this.deriv_eq]
  · have : smoothCutoff₂ =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using smoothCutoff₂_eq_one (le_of_lt ht)
    simp [smoothCutoffDeriv, this.deriv_eq]

lemma smoothCutoffDeriv_continuous : Continuous smoothCutoffDeriv :=
  smoothCutoff₂_contDiff.continuous_deriv one_le_coe_top_enat

lemma smoothCutoff₂_hasDerivAt (s : ℝ) : HasDerivAt smoothCutoff₂ (smoothCutoffDeriv s) s :=
  ((smoothCutoff₂_contDiff.differentiable (by simp)) s).hasDerivAt

lemma dbar_of_hasFDerivAt {f : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f D z) :
    dbar f z = (1 / 2 : ℂ) * (D 1 + I * D I) := by
  simp [dbar, h.fderiv]

lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  rw [dbar_of_hasFDerivAt (h.hasFDerivAt.restrictScalars ℝ)]
  have h1 : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    rw [← smul_eq_mul, ← (fderiv ℂ f z).map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', h1]
  have hI : I * (I * fderiv ℂ f z 1) = - fderiv ℂ f z 1 := by rw [← mul_assoc, I_mul_I]; ring
  rw [hI]; ring

lemma dbar_comp_sub {f : ℂ → ℂ} {z t : ℂ} (h : DifferentiableAt ℝ f (z - t)) :
    dbar (fun s => f (z - s)) t = - dbar f (z - t) := by
  have h2 : HasFDerivAt (fun s => f (z - s)) (-(fderiv ℝ f (z - t))) t := by
    refine (h.hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub z)).congr_fderiv ?_
    ext v; simp
  rw [dbar_of_hasFDerivAt h2, dbar_of_hasFDerivAt h.hasFDerivAt]
  simp only [ContinuousLinearMap.neg_apply]; ring

lemma dbar_sub_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  rw [show (fun w => f w - g w) = f - g from rfl,
    dbar_of_hasFDerivAt (hf.hasFDerivAt.sub hg.hasFDerivAt), dbar_of_hasFDerivAt hf.hasFDerivAt,
    dbar_of_hasFDerivAt hg.hasFDerivAt]
  simp only [ContinuousLinearMap.sub_apply]; ring

lemma dbar_eq_zero_of_not_mem {f : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport f) : dbar f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra hne; exact h (support_fderiv_subset ℝ hne)
  simp [dbar, this]


lemma differentiableAt_of_hasFDerivAt {f : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f D z)
    (hI : D I = I * D 1) : DifferentiableAt ℂ f z := by
  refine (hasFDerivAt_of_restrictScalars ℝ h ?_ :
    HasFDerivAt f ((1 : ℂ →L[ℂ] ℂ).smulRight (D 1)) z).differentiableAt
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
  have : v * D 1 = (v.re + v.im * I) * D 1 := by rw [Complex.re_add_im]
  rw [this]; ring


def smoothedCauchyKernel (e : ℝ) (w : ℂ) : ℂ := (smoothCutoff₂ (‖w‖ ^ 2 / e ^ 2) : ℂ) * ((Real.pi : ℂ) * w)⁻¹

def dbarMollifier (e : ℝ) (w : ℂ) : ℂ := dbar (smoothedCauchyKernel e) w

lemma smoothedCauchyKernel_eventually_zero {e : ℝ} (he : 0 < e) : smoothedCauchyKernel e =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos he)] with w hw
  rw [mem_ball_zero_iff] at hw
  have : ‖w‖ ^ 2 / e ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  simp [smoothedCauchyKernel, smoothCutoff₂_eq_zero this]

lemma smoothedCauchyKernel_contDiff {e : ℝ} (he : 0 < e) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smoothedCauchyKernel e) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (smoothedCauchyKernel_eventually_zero he)
  · have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => (smoothCutoff₂ (‖w‖ ^ 2 / e ^ 2) : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp (smoothCutoff₂_contDiff.comp ((contDiff_norm_sq ℝ).div_const _))).contDiffAt
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => ((Real.pi : ℂ) * w)⁻¹) w := by
      have : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => (Real.pi : ℂ) * w) w :=
        (contDiff_const.mul contDiff_id).contDiffAt
      exact this.inv (by simp [hw, Real.pi_ne_zero])
    exact h1.mul h2

lemma smoothedCauchyKernel_eq_far {e : ℝ} (he : 0 < e) {w : ℂ} (hw : e ≤ ‖w‖) : smoothedCauchyKernel e w = ((Real.pi : ℂ) * w)⁻¹ := by
  have : 1 ≤ ‖w‖ ^ 2 / e ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  simp [smoothedCauchyKernel, smoothCutoff₂_eq_one this]

lemma dbarMollifier_eq_zero {e : ℝ} (he : 0 < e) {w : ℂ} (hw : e < ‖w‖) : dbarMollifier e w = 0 := by
  have hev : smoothedCauchyKernel e =ᶠ[𝓝 w] fun x => ((Real.pi : ℂ) * x)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with x hx
    exact smoothedCauchyKernel_eq_far he (le_of_lt hx)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hd : DifferentiableAt ℂ (fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) w :=
    DifferentiableAt.inv (by fun_prop) (by simp [hw0, Real.pi_ne_zero])
  unfold dbarMollifier
  rw [show dbar (smoothedCauchyKernel e) w = dbar (fun x => ((Real.pi : ℂ) * x)⁻¹) w by simp [dbar, hev.fderiv_eq]]
  exact dbar_eq_zero_of_differentiableAt hd

lemma dbarMollifier_hasCompactSupport {e : ℝ} (he : 0 < e) : HasCompactSupport (dbarMollifier e) :=
  HasCompactSupport.intro (isCompact_closedBall 0 e) fun w hw => by
    simp only [mem_closedBall, dist_zero_right, not_le] at hw
    exact dbarMollifier_eq_zero he hw

lemma dbarMollifier_contDiff {e : ℝ} (he : 0 < e) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dbarMollifier e) := by
  have hf := (smoothedCauchyKernel_contDiff he).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (le_of_eq rfl)
  show ContDiff ℝ _ (fun w => (1 / 2 : ℂ) * (fderiv ℝ (smoothedCauchyKernel e) w 1 + I * fderiv ℝ (smoothedCauchyKernel e) w I))
  exact contDiff_const.mul ((hf.clm_apply contDiff_const).add (contDiff_const.mul (hf.clm_apply contDiff_const)))


lemma dbarMollifier_eq {e : ℝ} (he : 0 < e) (w : ℂ) :
    dbarMollifier e w = ((smoothCutoffDeriv (‖w‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2) : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : smoothCutoffDeriv (‖(0 : ℂ)‖ ^ 2 / e ^ 2) = 0 := smoothCutoffDeriv_eq_zero (Or.inl (by simp))
    rw [h0]
    have : fderiv ℝ (smoothedCauchyKernel e) 0 = 0 := by
      rw [(smoothedCauchyKernel_eventually_zero he).fderiv_eq]; simp
    simp [dbarMollifier, dbar, this]
  · have hk : HasDerivAt (fun s : ℝ => smoothCutoff₂ (s / e ^ 2))
        (smoothCutoffDeriv (‖w‖ ^ 2 / e ^ 2) * (1 / e ^ 2)) (‖w‖ ^ 2) :=
      HasDerivAt.comp (h₂ := smoothCutoff₂) (h := fun s : ℝ => s / e ^ 2) (‖w‖ ^ 2)
        (smoothCutoff₂_hasDerivAt (‖w‖ ^ 2 / e ^ 2)) ((hasDerivAt_id (‖w‖ ^ 2)).div_const (e ^ 2))
    have hq : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) (2 • innerSL ℝ w) w := by
      simpa using (hasFDerivAt_id w).norm_sq
    have hu := Complex.ofRealCLM.hasFDerivAt.comp w (hk.comp_hasFDerivAt w hq)
    have hd : DifferentiableAt ℂ (fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) w :=
      DifferentiableAt.inv (by fun_prop) (by simp [hw, Real.pi_ne_zero])
    have hB := hu.mul (hd.hasFDerivAt.restrictScalars ℝ)
    have hdb := dbar_of_hasFDerivAt hB
    have hDI : fderiv ℂ (fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) w I =
        I * fderiv ℂ (fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) w 1 := by
      rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
    unfold dbarMollifier
    rw [show smoothedCauchyKernel e = ((Complex.ofRealCLM ∘ ((fun s : ℝ => smoothCutoff₂ (s / e ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2)) *
      fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) from rfl, hdb]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_restrictScalars', hDI, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.smul_apply]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul]
    have h1 : (innerSL ℝ w) (1 : ℂ) = w.re := by simp
    have h2 : (innerSL ℝ w) I = w.im := by simp
    rw [h1, h2]
    have hwre : (w.re : ℂ) + w.im * I = w := Complex.re_add_im w
    have hw' : (w : ℂ)⁻¹ * w = 1 := inv_mul_cancel₀ hw
    have hfin : ((Real.pi : ℂ) * w)⁻¹ * ((smoothCutoffDeriv (‖w‖ ^ 2 / e ^ 2) * (1 / e ^ 2) : ℝ) : ℂ) *
        ((w.re : ℂ) + w.im * I) = ((smoothCutoffDeriv (‖w‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2) : ℝ) : ℂ) := by
      rw [hwre, mul_inv]; push_cast
      linear_combination (↑(smoothCutoffDeriv (‖w‖ ^ 2 / e ^ 2)) * (Real.pi : ℂ)⁻¹ * ((e : ℂ) ^ 2)⁻¹) * hw'
    rw [← hfin]; push_cast
    linear_combination ((1 : ℂ) / 2 * ↑(smoothCutoff₂ (‖w‖ ^ 2 / e ^ 2)) *
      fderiv ℂ (fun x : ℂ => ((Real.pi : ℂ) * x)⁻¹) w 1) * I_sq

def mollifierConvolution (F₀ : ℂ → ℂ) (e : ℝ) (z : ℂ) : ℂ :=
  convolution F₀ (dbarMollifier e) (ContinuousLinearMap.mul ℝ ℂ) volume z

lemma mollifierConvolution_eq (F₀ : ℂ → ℂ) (e : ℝ) (z : ℂ) : mollifierConvolution F₀ e z = ∫ t, F₀ t * dbarMollifier e (z - t) := by
  simp [mollifierConvolution, convolution_def]

lemma integrable_mul_comp_sub_of_hasCompactSupport {F₀ : ℂ → ℂ} (hF₀ : LocallyIntegrable F₀) {g : ℂ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : ℂ) : Integrable (fun t => F₀ t * g (z - t)) := by
  have := hgc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hF₀ hg z
  simpa [ConvolutionExistsAt] using this

lemma weyl_pairing_integral_indicator_mul_dbar_eq_zero {G K : Set ℂ} {F : ℂ → ℂ} (hKG : K ⊆ G)
    (h : ∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G → ∫ z, F z * dbar a z = 0)
    {a : ℂ → ℂ} (ha : Smooth a) (hac : HasCompactSupport a) (haK : tsupport a ⊆ K) :
    ∫ t, K.indicator F t * dbar a t = 0 := by
  rw [← h a ha hac (haK.trans hKG)]
  congr 1; ext t
  by_cases ht : t ∈ K
  · simp [Set.indicator_of_mem ht]
  · rw [dbar_eq_zero_of_not_mem (fun h' => ht (haK h'))]; simp

lemma smoothedCauchyKernel_sub_eq_zero_far {e d : ℝ} (he : 0 < e) (hd : 0 < d) {w : ℂ} (hw : max e d ≤ ‖w‖) :
    smoothedCauchyKernel d w - smoothedCauchyKernel e w = 0 := by
  rw [smoothedCauchyKernel_eq_far hd (le_trans (le_max_right _ _) hw), smoothedCauchyKernel_eq_far he (le_trans (le_max_left _ _) hw),
    sub_self]

lemma mollifierConvolution_indep {G K : Set ℂ} {F : ℂ → ℂ} (hKG : K ⊆ G)
    (h : ∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G → ∫ z, F z * dbar a z = 0)
    (hF₀ : LocallyIntegrable (K.indicator F)) {e d : ℝ} (he : 0 < e) (hd : 0 < d) {z : ℂ}
    (hz : closedBall z (max e d) ⊆ K) : mollifierConvolution (K.indicator F) e z = mollifierConvolution (K.indicator F) d z := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℂ → ℂ, a = fun t => smoothedCauchyKernel d (z - t) - smoothedCauchyKernel e (z - t) := ⟨_, rfl⟩
  have hsupp : ∀ t, t ∉ closedBall z (max e d) → a t = 0 := by
    intro t ht
    simp only [mem_closedBall, not_le] at ht
    rw [dist_comm, dist_eq_norm] at ht
    rw [ha_def]
    exact smoothedCauchyKernel_sub_eq_zero_far he hd (le_of_lt ht)
  have ha : Smooth a := by
    rw [ha_def]
    exact ((smoothedCauchyKernel_contDiff hd).sub (smoothedCauchyKernel_contDiff he)).comp (contDiff_const.sub contDiff_id)
  have hac : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall z _) hsupp
  have hts : tsupport a ⊆ closedBall z (max e d) :=
    closure_minimal (fun t ht => by by_contra h'; exact ht (hsupp t h')) isClosed_closedBall
  have hpair := weyl_pairing_integral_indicator_mul_dbar_eq_zero hKG h ha hac (hts.trans hz)
  have hda : ∀ t, dbar a t = dbarMollifier e (z - t) - dbarMollifier d (z - t) := by
    intro t
    have hβ : DifferentiableAt ℝ (fun w => smoothedCauchyKernel d w - smoothedCauchyKernel e w) (z - t) :=
      (((smoothedCauchyKernel_contDiff hd).sub (smoothedCauchyKernel_contDiff he)).differentiable (by simp)) _
    have h1 := dbar_comp_sub (z := z) (t := t) hβ
    have h2 := dbar_sub_of_differentiableAt (z := z - t) ((smoothedCauchyKernel_contDiff hd).differentiable (by simp) _)
      ((smoothedCauchyKernel_contDiff he).differentiable (by simp) _)
    rw [ha_def, h1, h2]
    simp only [dbarMollifier]; ring
  rw [← sub_eq_zero, mollifierConvolution_eq, mollifierConvolution_eq, ← integral_sub
    (integrable_mul_comp_sub_of_hasCompactSupport hF₀ (dbarMollifier_contDiff he).continuous (dbarMollifier_hasCompactSupport he) z)
    (integrable_mul_comp_sub_of_hasCompactSupport hF₀ (dbarMollifier_contDiff hd).continuous (dbarMollifier_hasCompactSupport hd) z)]
  simp_rw [← mul_sub, ← hda]
  exact hpair


lemma hasCompactSupport_apply {f : ℂ → ℂ →L[ℝ] ℂ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (fun u => f u v) :=
  hf.mono' (fun u hu => subset_tsupport _ (fun h0 => hu (by simp [h0])))

lemma mollifierConvolution_differentiableAt {G K : Set ℂ} {F : ℂ → ℂ} (hKG : K ⊆ G)
    (h : ∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G → ∫ z, F z * dbar a z = 0)
    (hF₀ : LocallyIntegrable (K.indicator F)) {e : ℝ} (he : 0 < e) {z : ℂ}
    (hz : closedBall z e ⊆ K) : DifferentiableAt ℂ (mollifierConvolution (K.indicator F) e) z := by
  have hφ := dbarMollifier_contDiff he
  have hφc := dbarMollifier_hasCompactSupport he
  have hD := hφc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hF₀ (hφ.of_le (by simp)) z
  have hcf : Continuous (fderiv ℝ (dbarMollifier e)) := hφ.continuous_fderiv (by simp)
  have hint : Integrable (fun t => (ContinuousLinearMap.precompR ℂ (ContinuousLinearMap.mul ℝ ℂ))
      (K.indicator F t) (fderiv ℝ (dbarMollifier e) (z - t))) :=
    (hφc.fderiv ℝ).convolutionExists_right _ hF₀ hcf z
  have hDv : ∀ v, (convolution (K.indicator F) (fderiv ℝ (dbarMollifier e))
      (ContinuousLinearMap.precompR ℂ (ContinuousLinearMap.mul ℝ ℂ)) volume z) v =
      ∫ t, K.indicator F t * fderiv ℝ (dbarMollifier e) (z - t) v := by
    intro v; rw [convolution_def, ContinuousLinearMap.integral_apply hint]; simp
  have hint' : ∀ v, Integrable (fun t => K.indicator F t * fderiv ℝ (dbarMollifier e) (z - t) v) := fun v =>
    integrable_mul_comp_sub_of_hasCompactSupport hF₀ (hcf.clm_apply continuous_const) (hasCompactSupport_apply (hφc.fderiv ℝ) v) z
  refine differentiableAt_of_hasFDerivAt (show HasFDerivAt (mollifierConvolution (K.indicator F) e) _ z from hD) ?_
  obtain ⟨a, ha_def⟩ : ∃ a : ℂ → ℂ, a = fun t => dbarMollifier e (z - t) := ⟨_, rfl⟩
  have hsupp : ∀ t, t ∉ closedBall z e → a t = 0 := by
    intro t ht
    simp only [mem_closedBall, not_le] at ht
    rw [dist_comm, dist_eq_norm] at ht
    rw [ha_def]; exact dbarMollifier_eq_zero he ht
  have ha : Smooth a := by rw [ha_def]; exact hφ.comp (contDiff_const.sub contDiff_id)
  have hac : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall z _) hsupp
  have hts : tsupport a ⊆ closedBall z e :=
    closure_minimal (fun t ht => by by_contra h'; exact ht (hsupp t h')) isClosed_closedBall
  have hpair := weyl_pairing_integral_indicator_mul_dbar_eq_zero hKG h ha hac (hts.trans hz)
  have hda : ∀ t, K.indicator F t * dbar a t = (-(1 / 2) : ℂ) * (K.indicator F t * fderiv ℝ (dbarMollifier e) (z - t) 1)
      + (-(1 / 2) * I) * (K.indicator F t * fderiv ℝ (dbarMollifier e) (z - t) I) := by
    intro t
    rw [ha_def, dbar_comp_sub (hφ.differentiable (by simp) _)]
    simp only [dbar]; ring
  simp_rw [hda] at hpair
  rw [integral_add ((hint' 1).const_mul _) ((hint' I).const_mul _), integral_const_mul, integral_const_mul] at hpair
  rw [hDv, hDv]
  linear_combination (2 * I) * hpair + (∫ t, K.indicator F t * fderiv ℝ (dbarMollifier e) (z - t) I) * I_sq


lemma smoothCutoffDeriv_hasCompactSupport : HasCompactSupport smoothCutoffDeriv :=
  HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)) fun s hs => by
    simp only [Set.mem_Icc, not_and_or, not_le] at hs
    exact smoothCutoffDeriv_eq_zero hs

lemma integral_smoothCutoffDeriv_norm_sq : ∫ u : ℂ, smoothCutoffDeriv (‖u‖ ^ 2) = Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => smoothCutoffDeriv (r ^ 2))
  rw [h, Complex.finrank_real_complex]
  have hb : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hb]
  have hcs : HasCompactSupport (fun y : ℝ => y * smoothCutoffDeriv (y ^ 2)) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hy
      have : 1 < y ^ 2 := by rcases hy with hy | hy <;> nlinarith
      simp [smoothCutoffDeriv_eq_zero (Or.inr this)]
  have hcont : Continuous (fun y : ℝ => y * smoothCutoffDeriv (y ^ 2)) :=
    continuous_id.mul (smoothCutoffDeriv_continuous.comp (continuous_pow 2))
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun y : ℝ => smoothCutoff₂ (y ^ 2) / 2)
    (f' := fun y : ℝ => y * smoothCutoffDeriv (y ^ 2)) (a := 0) (m := 1 / 2)
    ((smoothCutoff₂_contDiff.continuous.comp (continuous_pow 2)).div_const 2).continuousWithinAt
    (fun y _ => by
      have := ((smoothCutoff₂_hasDerivAt (y ^ 2)).comp y (hasDerivAt_pow 2 y)).div_const 2
      exact this.congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring))
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      rw [smoothCutoff₂_eq_one (by nlinarith)]))
  have hI' : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • smoothCutoffDeriv (y ^ 2) = 1 / 2 := by
    rw [show (2 : ℕ) - 1 = 1 from rfl]
    simp only [pow_one, smul_eq_mul]
    rw [hI, smoothCutoff₂_eq_zero (by norm_num)]; ring
  rw [hI']; simp; ring

lemma mollifierConvolution_tendsto {F₀ : ℂ → ℂ} (hF₀ : LocallyIntegrable F₀) :
    ∀ᵐ x, Tendsto (fun e => mollifierConvolution F₀ e x) (𝓝[>] 0) (𝓝 (F₀ x)) := by
  obtain ⟨M, hM⟩ := smoothCutoffDeriv_continuous.bounded_above_of_compact_support smoothCutoffDeriv_hasCompactSupport
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hF₀ 1] with x hx
  have hav := hx (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with j hj
    simp [le_of_lt (show (0 : ℝ) < j from hj)])
  have hg : Tendsto (fun e : ℝ => ∫ y, smoothCutoffDeriv (‖x - y‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : (0 : ℝ) < e := he
    have h1 : ∫ y, smoothCutoffDeriv (‖x - y‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2) =
        ∫ u, smoothCutoffDeriv (‖u‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2) :=
      integral_sub_left_eq_self (fun u => smoothCutoffDeriv (‖u‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2)) volume x
    have h2 : ∫ u : ℂ, smoothCutoffDeriv (‖u‖ ^ 2 / e ^ 2) = e ^ 2 * Real.pi := by
      have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ)
        (fun u : ℂ => smoothCutoffDeriv (‖u‖ ^ 2)) he.le
      rw [Complex.finrank_real_complex, integral_smoothCutoffDeriv_norm_sq, smul_eq_mul] at this
      rw [← this]; congr 1; ext u
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos he, inv_pow]; ring_nf
    rw [h1, integral_div, h2, eq_div_iff (by positivity)]; ring
  have hsupp : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      Function.support (fun y => smoothCutoffDeriv (‖x - y‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2)) ⊆ closedBall x e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : (0 : ℝ) < e := he
    intro y hy
    by_contra hyx
    simp only [mem_closedBall, not_le] at hyx
    apply hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hyx
    have : 1 < ‖x - y‖ ^ 2 / e ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [norm_nonneg (x - y)]
    simp [smoothCutoffDeriv_eq_zero (Or.inr this)]
  have hbd : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ y,
      |smoothCutoffDeriv (‖x - y‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2)| ≤ M / (volume : Measure ℂ).real (closedBall x e) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he : (0 : ℝ) < e := he
    intro y
    have hv : (volume : Measure ℂ).real (closedBall x e) = Real.pi * e ^ 2 := by
      simp [Measure.real, Complex.volume_closedBall, he.le]; ring
    rw [hv, abs_div, abs_of_pos (by positivity : 0 < Real.pi * e ^ 2)]
    have := hM (‖x - y‖ ^ 2 / e ^ 2)
    rw [Real.norm_eq_abs] at this
    exact div_le_div_of_nonneg_right this (by positivity)
  refine (tendsto_integral_smul_of_tendsto_average_norm_sub (μ := volume) M
    (a := fun e => closedBall x e) (g := fun e y => smoothCutoffDeriv (‖x - y‖ ^ 2 / e ^ 2) / (Real.pi * e ^ 2))
    hav (Eventually.of_forall fun e => hF₀.integrableOn_isCompact (isCompact_closedBall x e))
    hg hsupp hbd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he : (0 : ℝ) < e := he
  rw [mollifierConvolution_eq]; congr 1; ext t
  rw [dbarMollifier_eq he, Complex.real_smul, mul_comm]


lemma weyl_local {G : Set ℂ} (hG : IsOpen G) {F : ℂ → ℂ} (hF : LocallyIntegrableOn F G)
    (h : ∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G → ∫ z, F z * dbar a z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ G) :
    ∃ R > 0, ball z₀ R ⊆ G ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ R) ∧
      F =ᵐ[volume.restrict (ball z₀ R)] g := by
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG z₀ hz₀
  have hR0 : 0 < r / 4 := by positivity
  have hKG : closedBall z₀ (3 * (r / 4)) ⊆ G := (closedBall_subset_ball (by linarith)).trans hrG
  have hF₀ : LocallyIntegrable ((closedBall z₀ (3 * (r / 4))).indicator F) :=
    ((integrable_indicator_iff measurableSet_closedBall).2
      ((hF.mono_set hKG).integrableOn_isCompact (isCompact_closedBall _ _))).locallyIntegrable
  refine ⟨r / 4, hR0, (ball_subset_ball (by linarith)).trans hrG,
    mollifierConvolution ((closedBall z₀ (3 * (r / 4))).indicator F) (r / 4), ?_, ?_⟩
  · intro z hz
    have hzb : closedBall z (r / 4) ⊆ closedBall z₀ (3 * (r / 4)) := by
      intro t ht; simp only [mem_closedBall] at ht ⊢; rw [mem_ball] at hz
      linarith [dist_triangle t z z₀]
    exact (mollifierConvolution_differentiableAt hKG h hF₀ hR0 hzb).differentiableWithinAt
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [mollifierConvolution_tendsto hF₀] with x hx hxb
    have hev : (fun e => mollifierConvolution ((closedBall z₀ (3 * (r / 4))).indicator F) e x) =ᶠ[𝓝[>] 0]
        fun _ => mollifierConvolution ((closedBall z₀ (3 * (r / 4))).indicator F) (r / 4) x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR0)] with e he1 he2
      have he1 : (0 : ℝ) < e := he1
      have he2 : e < r / 4 := he2
      apply mollifierConvolution_indep hKG h hF₀ he1 hR0
      intro t ht; simp only [mem_closedBall] at ht ⊢; rw [mem_ball] at hxb
      rw [max_eq_right (le_of_lt he2)] at ht
      linarith [dist_triangle t x z₀]
    have hlim := tendsto_nhds_unique hx (tendsto_const_nhds.congr' hev.symm)
    have hxK : x ∈ closedBall z₀ (3 * (r / 4)) := by
      rw [mem_ball] at hxb; rw [mem_closedBall]; linarith
    rw [Set.indicator_of_mem hxK] at hlim
    exact hlim

theorem weyl_C (G : Set ℂ) (hG : IsOpen G) (F : ℂ → ℂ) (hF : LocallyIntegrableOn F G)
    (h : ∀ a : ℂ → ℂ, Smooth a → HasCompactSupport a → tsupport a ⊆ G →
      ∫ z, F z * dbar a z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g G ∧ F =ᵐ[volume.restrict G] g := by
  classical
  choose! R hR hRG g hg hgF using fun z (hz : z ∈ G) => weyl_local hG hF h hz
  have hagree : ∀ z ∈ G, ∀ w ∈ G, ∀ x ∈ ball z (R z) ∩ ball w (R w), g z x = g w x := by
    intro z hz w hw
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_ball.inter isOpen_ball)
      ((hg z hz).continuousOn.mono Set.inter_subset_left) ((hg w hw).continuousOn.mono Set.inter_subset_right)
    have h1 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := ball w (R w))) (hgF z hz)
    have h2 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right (s := ball z (R z))) (hgF w hw)
    filter_upwards [h1, h2] with x hx1 hx2
    exact hx1.symm.trans hx2
  refine ⟨fun x => g x x, ?_, ?_⟩
  · intro x hx
    have hloc : (fun y => g y y) =ᶠ[𝓝 x] g x := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hR x hx)), hG.mem_nhds hx] with y hy hyG
      exact hagree y hyG x hx y ⟨mem_ball_self (hR y hyG), hy⟩
    exact (((hg x hx).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hR x hx)))).congr_of_eventuallyEq
      hloc).differentiableWithinAt
  · obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : G => ball (z : ℂ) (R z)) (fun _ => isOpen_ball)
    have hGU : G = ⋃ z ∈ T, ball (z : ℂ) (R z) := by
      rw [hTU]; ext x; simp only [Set.mem_iUnion]; constructor
      · intro hx; exact ⟨⟨x, hx⟩, mem_ball_self (hR x hx)⟩
      · rintro ⟨z, hz⟩; exact hRG z z.2 hz
    rw [Filter.EventuallyEq, hGU, ae_restrict_biUnion_iff _ hTc]
    intro z _
    filter_upwards [hgF z z.2, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx]
    exact hagree z z.2 x (hRG z z.2 hxb) x ⟨hxb, mem_ball_self (hR x (hRG z z.2 hxb))⟩

end NonPolarizableAndCovers

end
