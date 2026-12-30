import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private def primRe (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  convolution ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) (fun x : ℝ => g (x + z.im * I))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume z.re

private def primIm (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  primRe (fun w => g (w * I)) (-(z * I))

private lemma primRe_eq (g : ℂ → ℂ) (z : ℂ) :
    primRe g z = ∫ t in Iio z.re, g (t + z.im * I) := by
  rw [primRe, convolution_eq_swap, ← integral_indicator measurableSet_Iio]
  congr 1
  ext t
  by_cases ht : t < z.re
  · simp [indicator, ht, sub_pos.mpr ht]
  · simp [indicator, ht, sub_pos]

private lemma primIm_eq (g : ℂ → ℂ) (z : ℂ) :
    primIm g z = ∫ t in Iio z.im, g (z.re + t * I) := by
  rw [primIm, primRe_eq]
  have h1 : (-(z * I)).re = z.im := by simp
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Iio fun t _ => ?_
  congr 1
  apply Complex.ext <;> simp

private lemma contDiff_primRe {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (primRe g) := by
  set G : ℝ → ℝ → ℂ := fun y x => g (x + y * I) with hG
  have hk : IsCompact (re '' tsupport g) := hc.isCompact.image continuous_re
  have hgs : ∀ y x, y ∈ (univ : Set ℝ) → x ∉ re '' tsupport g → G y x = 0 := by
    intro y x _ hx
    by_contra h
    exact hx ⟨x + y * I, subset_tsupport _ h, by simp⟩
  have hf : LocallyIntegrable ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * I :=
    (ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hGc : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ univ) :=
    (hg.comp hlin).contDiffOn
  have key := contDiffOn_convolution_right_with_param (ContinuousLinearMap.lsmul ℝ ℝ)
    isOpen_univ hk hgs hf hGc
  rw [univ_prod_univ, contDiffOn_univ] at key
  have hsw : ContDiff ℝ ∞ fun z : ℂ => (z.im, z.re) :=
    (imCLM.contDiff).prodMk reCLM.contDiff
  exact key.comp hsw

private lemma fderiv_primRe {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    fderiv ℝ (primRe g) z 1 = g z := by
  set G : ℝ → ℂ := fun x => g (x + z.im * I) with hG
  set f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ) with hfdef
  have hk : IsCompact (re '' tsupport g) := hc.isCompact.image continuous_re
  have hGz : ∀ x ∉ re '' tsupport g, G x = 0 := by
    intro x hx
    by_contra h
    exact hx ⟨x + z.im * I, subset_tsupport _ h, by simp⟩
  have hGc : HasCompactSupport G := HasCompactSupport.intro hk hGz
  have hlin : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) + z.im * I :=
    ofRealCLM.contDiff.add contDiff_const
  have hGs : ContDiff ℝ ∞ G := hg.comp hlin
  have hf : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hd := hGc.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (hGs.of_le (by simp)) z.re
  have hline : HasDerivAt (fun s : ℝ => primRe g (z + s))
      (convolution f (deriv G) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.re) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z.re + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add z.re
    have h2 := (show HasDerivAt (convolution f G (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      (convolution f (deriv G) (ContinuousLinearMap.lsmul ℝ ℝ) volume z.re) (z.re + 0) by
        simpa using hd).scomp 0 h1
    simp only [one_smul] at h2
    convert h2 using 1
    ext s
    simp [primRe, Function.comp, hG, hfdef]
  have hdiff : DifferentiableAt ℝ (primRe g) z :=
    ((contDiff_primRe hg hc).differentiable (by simp)) z
  have hline' : HasDerivAt (fun s : ℝ => primRe g (z + s)) (fderiv ℝ (primRe g) z 1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 := by
      simpa using ((ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt).const_add z
    have hz : HasFDerivAt (primRe g) (fderiv ℝ (primRe g) z) (z + ((0 : ℝ) : ℂ)) := by
      simpa using hdiff.hasFDerivAt
    exact hz.comp_hasDerivAt (0 : ℝ) h1
  rw [hline'.unique hline, convolution_eq_swap]
  have hcd : Continuous (deriv G) := hGs.continuous_deriv (by simp)
  have hint : Integrable (deriv G) := hcd.integrable_of_hasCompactSupport hGc.deriv
  obtain ⟨B, hB⟩ := hk.bddBelow
  have htend : Tendsto G atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot B] with x hx
    exact (hGz x fun hx' => absurd (hB hx') (not_le.mpr hx)).symm
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := z.re)
    (fun x _ => ((hGs.differentiable (by simp)) x).hasDerivAt) hint.integrableOn htend
  rw [sub_zero, integral_Iic_eq_integral_Iio] at hftc
  rw [← integral_indicator measurableSet_Iio] at hftc
  have hGre : G z.re = g z := by simp [hG]
  rw [← hGre, ← hftc]
  congr 1
  ext t
  by_cases ht : t < z.re
  · simp [hfdef, indicator, ht, sub_pos.mpr ht]
  · simp [hfdef, indicator, ht, sub_pos]

private lemma hasDerivAt_line {F : ℂ → ℂ} {z : ℂ} (v : ℂ) (h : DifferentiableAt ℝ F z) :
    HasDerivAt (fun s : ℝ => F (z + s * v)) (fderiv ℝ F z v) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ) * v) v 0 := by
    have := ((ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt).mul_const v
    simpa using this.const_add z
  have hz : HasFDerivAt F (fderiv ℝ F z) (z + ((0 : ℝ) : ℂ) * v) := by
    simpa using h.hasFDerivAt
  exact hz.comp_hasDerivAt (0 : ℝ) h1

private lemma hasCompactSupport_comp_mul_I {g : ℂ → ℂ} (hc : HasCompactSupport g) :
    HasCompactSupport fun w => g (w * I) := by
  refine HasCompactSupport.intro (hc.isCompact.image (continuous_id.mul continuous_const : Continuous fun w : ℂ => w * (-I))) fun w hw => ?_
  by_contra h
  exact hw ⟨w * I, subset_tsupport _ h, by simp [mul_assoc]⟩

private lemma contDiff_primIm {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (primIm g) := by
  have h' : ContDiff ℝ ∞ fun w => g (w * I) := hg.comp (contDiff_id.mul contDiff_const)
  exact (contDiff_primRe h' (hasCompactSupport_comp_mul_I hc)).comp
    (contDiff_id.mul contDiff_const).neg

private lemma fderiv_primIm {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    fderiv ℝ (primIm g) z I = g z := by
  have h' : ContDiff ℝ ∞ fun w => g (w * I) := hg.comp (contDiff_id.mul contDiff_const)
  have hc' := hasCompactSupport_comp_mul_I hc
  have hd : DifferentiableAt ℝ (primIm g) z :=
    ((contDiff_primIm hg hc).differentiable (by simp)) z
  have hd' : DifferentiableAt ℝ (primRe fun w => g (w * I)) (-(z * I)) :=
    ((contDiff_primRe h' hc').differentiable (by simp)) _
  have e1 := hasDerivAt_line I hd
  have e2 := hasDerivAt_line 1 hd'
  rw [fderiv_primRe h' hc'] at e2
  have : (fun s : ℝ => primIm g (z + s * I)) =
      fun s : ℝ => primRe (fun w => g (w * I)) (-(z * I) + s * 1) := by
    ext s
    simp only [primIm]
    congr 1
    ring_nf
    simp [I_sq]
  rw [this] at e1
  rw [e1.unique e2]
  congr 1
  ring_nf
  simp [I_sq]

private lemma integral_eq_iterated {f : ℂ → ℂ} (hf : Integrable f) :
    ∫ z, f z = ∫ y : ℝ, ∫ x : ℝ, f (x + y * I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  rw [← hmp.symm.integral_comp (Complex.measurableEquivRealProd.symm.measurableEmbedding)]
  have hi : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p)) :=
    (hmp.symm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  congr 1; ext y; congr 1; ext x
  congr 1
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd]

private lemma dzBar_sub_add_dz_eq_divergence {A B : ℂ → ℂ} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    dzBar (fun w => A w - I * B w) z + dz (fun w => A w + I * B w) z =
      fderiv ℝ A z 1 + fderiv ℝ B z I := by
  have hIB : DifferentiableAt ℝ (fun w => I * B w) z := hB.const_mul I
  have e1 : fderiv ℝ (fun w => A w - I * B w) z = fderiv ℝ A z - fderiv ℝ (fun w => I * B w) z :=
    fderiv_sub hA hIB
  have e2 : fderiv ℝ (fun w => A w + I * B w) z = fderiv ℝ A z + fderiv ℝ (fun w => I * B w) z :=
    fderiv_add hA hIB
  have e3 : ∀ v, fderiv ℝ (fun w => I * B w) z v = I * fderiv ℝ B z v := by
    intro v
    rw [fderiv_const_mul hB]
    simp
  unfold dzBar dz
  rw [e1, e2]
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, e3]
  ring_nf
  rw [I_sq]
  ring

theorem Abel.divergence_proof [UptoEnergy] : Divergence := by
  intro c r ν hν hsupp hint
  by_cases hK0 : tsupport ν = ∅
  · have h0 : ν = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport (by simp [hK0])
    refine ⟨0, 0, contDiff_const, contDiff_const, by simp, fun z => ?_⟩
    simp [h0, dz, dzBar]
  obtain ⟨z0, hz0⟩ := nonempty_iff_ne_empty.2 hK0
  have hr : 0 < r := by
    have := hsupp hz0
    exact (abs_nonneg _).trans_lt this.1
  have hKb : tsupport ν ⊆ closedBall c (2 * r) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hsupp hz
    rw [mem_closedBall, dist_eq]
    calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * r := by linarith
  have hKc : IsCompact (tsupport ν) :=
    (isCompact_closedBall c (2 * r)).of_isClosed_subset (isClosed_tsupport ν) hKb
  set f : ℂ → ℝ := fun z => max |(z - c).re| |(z - c).im| with hf
  have hfc : Continuous f := by fun_prop
  obtain ⟨z1, hz1, hmax⟩ := hKc.exists_isMaxOn ⟨z0, hz0⟩ hfc.continuousOn
  have hf1 : f z1 < r := max_lt (hsupp hz1).1 (hsupp hz1).2
  set s : ℝ := (f z1 + r) / 2 with hs
  have hf0 : 0 ≤ f z1 := (abs_nonneg _).trans (le_max_left _ _)
  have hs0 : 0 < s := by rw [hs]; linarith
  have hsr : s < r := by rw [hs]; linarith
  set D : Set ℂ := {z | |(z - c).re| ≤ s ∧ |(z - c).im| ≤ s} with hD
  have hDc : IsClosed D := by
    rw [hD]
    exact (isClosed_le (by fun_prop : Continuous fun z : ℂ => |(z - c).re|) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun z : ℂ => |(z - c).im|) continuous_const)
  have hDb : D ⊆ closedBall c (2 * s) := by
    intro z hz
    rw [mem_closedBall, dist_eq]
    calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 * s := by linarith [hz.1, hz.2]
  have hDk : IsCompact D := (isCompact_closedBall c (2 * s)).of_isClosed_subset hDc hDb
  have hDQ : D ⊆ {z | |(z - c).re| < r ∧ |(z - c).im| < r} :=
    fun z hz => ⟨hz.1.trans_lt hsr, hz.2.trans_lt hsr⟩
  have hνD : ∀ z ∉ D, ν z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzK
    apply hz
    have := hmax hzK
    simp only [mem_ofPred_eq, hf] at this
    exact ⟨(le_max_left _ _).trans (this.trans (by rw [hs]; linarith)),
      (le_max_right _ _).trans (this.trans (by rw [hs]; linarith))⟩
  have hνc : HasCompactSupport ν := HasCompactSupport.intro hDk hνD
  have hνi : Integrable ν := hν.continuous.integrable_of_hasCompactSupport hνc
  let bump : ContDiffBump c.re := ⟨s / 2, s, by positivity, by linarith⟩
  set φ : ℝ → ℝ := bump.normed volume with hφ
  have hφs : ContDiff ℝ ∞ φ := bump.contDiff_normed
  have hφ1 : ∫ x, φ x = 1 := bump.integral_normed
  have hφi : Integrable φ := bump.integrable_normed
  have hφ0 : ∀ x : ℝ, s < |x - c.re| → φ x = 0 := by
    intro x hx
    by_contra h0
    have hx' : x ∈ Function.support φ := h0
    rw [hφ, bump.support_normed_eq, mem_ball, Real.dist_eq] at hx'
    linarith
  set X : ℝ := c.re + r with hX
  set A1 := primRe ν with hA1
  have hA1s : ContDiff ℝ ∞ A1 := contDiff_primRe hν hνc
  have hline : ∀ y : ℝ, A1 (X + y * I) = ∫ t : ℝ, ν (t + y * I) := by
    intro y
    rw [hA1, primRe_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hνD
    simp only [mem_Iio, not_lt] at ht
    simp only [hD, mem_ofPred_eq, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero, not_and_or, not_le]
    left
    rw [abs_of_pos (by linarith)]
    linarith
  have hlineD : ∀ y : ℝ, s < |y - c.im| → A1 (X + y * I) = 0 := by
    intro y hy
    rw [hline]
    refine (integral_congr_ae (Eventually.of_forall fun t => hνD _ ?_)).trans (integral_zero ℝ ℂ)
    simp [hD, hy]
  set m : ℂ → ℂ := fun z => A1 (X + z.im * I) with hm
  set k : ℂ → ℂ := fun z => (φ z.re : ℂ) * m z with hk
  have hks : ContDiff ℝ ∞ k := by
    refine (ofRealCLM.contDiff.comp (hφs.comp reCLM.contDiff)).mul (hA1s.comp ?_)
    exact contDiff_const.add ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)
  have hkD : ∀ z ∉ D, k z = 0 := by
    intro z hz
    simp only [hD, mem_ofPred_eq, not_and_or, not_le] at hz
    rcases hz with hz | hz
    · simp [hk, hφ0 z.re (by simpa using hz)]
    · simp only [hk, hm]
      rw [hlineD z.im (by simpa using hz), mul_zero]
  set h : ℂ → ℂ := fun z => ν z - k z with hh
  have hhs : ContDiff ℝ ∞ h := hν.sub hks
  have hhD : ∀ z ∉ D, h z = 0 := fun z hz => by simp [hh, hνD z hz, hkD z hz]
  have hkc : HasCompactSupport k := HasCompactSupport.intro hDk hkD
  have hhc : HasCompactSupport h := HasCompactSupport.intro hDk hhD
  set A := primRe h with hA
  set B := primIm k with hB
  have hAs : ContDiff ℝ ∞ A := contDiff_primRe hhs hhc
  have hBs : ContDiff ℝ ∞ B := contDiff_primIm hks hkc
  have hre : ∀ w : ℂ, s < |w.re - c.re| → w ∉ D := fun w hw hwD => by
    have := hwD.1; rw [sub_re] at this; linarith
  have him : ∀ w : ℂ, s < |w.im - c.im| → w ∉ D := fun w hw hwD => by
    have := hwD.2; rw [sub_im] at this; linarith
  have hA0 : ∀ z ∉ D, A z = 0 := by
    intro z hz
    rw [hA, primRe_eq]
    simp only [hD, mem_ofPred_eq, not_and_or, not_le, sub_re, sub_im] at hz
    rcases hz with hz | hz
    · rcases lt_abs.1 hz with hz | hz
      · have hνl : Integrable fun t : ℝ => ν (t + z.im * I) := by
          refine (hν.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (isCompact_Icc (a := c.re - s) (b := c.re + s))
              fun t ht => hνD _ (hre _ ?_))
          simp only [mem_Icc, not_and_or, not_le] at ht
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero]
          rcases ht with ht | ht
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hhD _ (hre _ (by
          simp only [mem_Iio, not_lt] at ht
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero]
          rw [abs_of_pos (by linarith)]; linarith)))]
        have e : ∀ t : ℝ, h (t + z.im * I) = ν (t + z.im * I) - (φ t : ℂ) * A1 (X + z.im * I) := by
          intro t; simp [hh, hk, hm]
        have hφl : Integrable fun t : ℝ => (φ t : ℂ) * A1 (X + z.im * I) :=
          hφi.ofReal.mul_const _
        simp_rw [e]
        rw [integral_sub hνl hφl, integral_mul_const, integral_complex_ofReal, hφ1, hline]
        simp
      · refine (setIntegral_congr_fun measurableSet_Iio fun t ht => hhD _ (hre _ ?_)).trans
          (integral_zero ℝ ℂ)
        simp only [mem_Iio] at ht
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        rw [abs_of_neg (by linarith)]; linarith
    · refine (setIntegral_congr_fun measurableSet_Iio fun t ht => hhD _ (him _ ?_)).trans
        (integral_zero ℝ ℂ)
      simpa using hz
  have hB0 : ∀ z ∉ D, B z = 0 := by
    intro z hz
    rw [hB, primIm_eq]
    have e : ∀ t : ℝ, k (z.re + t * I) = (φ z.re : ℂ) * A1 (X + t * I) := by
      intro t; simp [hk, hm]
    simp_rw [e]
    simp only [hD, mem_ofPred_eq, not_and_or, not_le, sub_re, sub_im] at hz
    rcases hz with hz | hz
    · simp [hφ0 z.re hz]
    · rcases lt_abs.1 hz with hz | hz
      · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          simp only [mem_Iio, not_lt] at ht
          rw [hlineD t (by rw [abs_of_pos (by linarith)]; linarith), mul_zero]),
          integral_const_mul]
        simp_rw [hline]
        rw [← integral_eq_iterated hνi, hint, mul_zero]
      · refine (setIntegral_congr_fun measurableSet_Iio fun t ht => ?_).trans (integral_zero ℝ ℂ)
        simp only [mem_Iio] at ht
        rw [hlineD t (by rw [abs_of_neg (by linarith)]; linarith), mul_zero]
  have hsub : ∀ F : ℂ → ℂ, (∀ z ∉ D, F z = 0) → tsupport F ⊆ D := fun F hF =>
    closure_minimal (fun z hz => by_contra fun h' => hz (hF z h')) hDc
  refine ⟨fun w => A w - I * B w, fun w => A w + I * B w, hAs.sub (contDiff_const.mul hBs),
    hAs.add (contDiff_const.mul hBs), ?_, fun z => ?_⟩
  · refine union_subset ((hsub _ fun z hz => ?_).trans hDQ) ((hsub _ fun z hz => ?_).trans hDQ) <;>
      simp [hA0 z hz, hB0 z hz]
  · rw [dzBar_sub_add_dz_eq_divergence (hAs.differentiable (by simp)).differentiableAt
      (hBs.differentiable (by simp)).differentiableAt, hA, hB, fderiv_primRe hhs hhc,
      fderiv_primIm hks hkc]
    simp [hh]

end AbcNumberFields.Torelli
