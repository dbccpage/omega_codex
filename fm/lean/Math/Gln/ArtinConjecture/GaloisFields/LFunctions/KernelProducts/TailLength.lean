import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.TailSize
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

theorem both_difference_terms_vanish {B : Places} (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity) {U : Type} [TopologicalSpace U] [MeasurableSpace U]
    [BorelSpace U] {m : Measure U} {Gen : ℝ → Set (U → ℂ)} (gr : Grd Gen) {G : U → ℂ} (hG : Integrable G m)
    {Λ x : ℝ} (hx : Λ < x)
    (hgen : ∀ y, Λ < y → ∀ g ∈ Gen y, Integrable (fun u => G u * g u) m ∧ ∫ u, G u * g u ∂m = 0)
    {f : U → ℂ} (hf : f ∈ Spn Gen x) (hfm : Measurable f) {C : ℝ} (hfb : ∀ u, ‖f u‖ ≤ C)
    {Num : U → ℂ} (hNc : Continuous Num) {D : ℝ} (hNb : ∀ u, ‖Num u‖ ≤ D) (hNm : Num ∈ Spn Gen 0)
    (l q : U → B.P → ℂ) (hlc : ∀ p, Continuous fun u => l u p) (hqc : ∀ p, Continuous fun u => q u p)
    (hl : ∀ p, (fun u => l u p) ∈ Spn Gen 0) (hq : ∀ p, (fun u => q u p) ∈ Spn Gen 0)
    (bl bq : B.P → ℝ) (sl : Summable bl) (sq' : Summable bq) (hlb : ∀ u p, ‖l u p‖ ≤ bl p)
    (hqb : ∀ u p, ‖q u p‖ ≤ bq p) :
    ∫ u, (G u * f u * exp (∑' p, (l u p + q u p)) - G u * (f u * Num u) * exp (∑' p, l u p)) ∂m = 0 := by
  have hlq : ∀ u p, ‖l u p + q u p‖ ≤ bl p + bq p := fun u p =>
    (norm_add_le _ _).trans (add_le_add (hlb u p) (hqb u p))
  have hn : ∀ g : B.P → ℝ, Summable g → Summable fun p => ‖(g p : ℂ)‖ := fun g hg => by
    simpa [Complex.norm_real] using hg.abs
  have hfN : ∀ u, ‖f u * Num u‖ ≤ C * D := fun u => by
    rw [norm_mul]; exact mul_le_mul (hfb u) (hNb u) (norm_nonneg _) ((norm_nonneg _).trans (hfb u))
  have hfNm : Measurable fun u => f u * Num u := hfm.mul hNc.measurable
  have cl : ∀ (g : U → B.P → ℂ) (b : B.P → ℝ), Summable b → (∀ p, Continuous fun u => g u p) →
      (∀ u p, ‖g u p‖ ≤ b p) → AEStronglyMeasurable (fun u => exp (∑' p, g u p)) m ∧
      ∀ u, ‖exp (∑' p, g u p)‖ ≤ Real.exp (∑' p, b p) := fun g b hb hc hb' =>
    ⟨(Complex.continuous_exp.comp (continuous_tsum hc hb fun p u => hb' u p)).measurable.aestronglyMeasurable,
      fun u => (exp_sq_bound b _ hb (hb' u) le_rfl).1⟩
  obtain ⟨m1, n1⟩ := cl (fun u p => l u p + q u p) _ (sl.add sq') (fun p => (hlc p).add (hqc p)) hlq
  obtain ⟨m2, n2⟩ := cl l bl sl hlc hlb
  have i1 := (hG.mul_bdd hfm.aestronglyMeasurable (ae_of_all _ hfb)).mul_bdd m1 (ae_of_all _ n1)
  have i2 := (hG.mul_bdd hfNm.aestronglyMeasurable (ae_of_all _ hfN)).mul_bdd m2 (ae_of_all _ n2)
  rw [integral_sub i1 i2,
    gr.vanish hM hB hG hx hgen hf hfm hfb (fun u p => l u p + q u p) (fun p => ((hlc p).add (hqc p)).measurable)
      (fun p => Submodule.add_mem _ (hl p) (hq p)) _ hlq (hn _ (sl.add sq')),
    gr.vanish hM hB hG hx hgen (f := fun u => f u * Num u) (by
      have := gr.mul' hf hNm
      rwa [add_zero] at this) hfNm hfN l (fun p => (hlc p).measurable) hl _ hlb (hn _ sl), sub_zero]

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ : ℝ}
variable {N : ℕ} {KD : ℝ}

theorem tail_data (E : Env W c i e₂ N KD) {h : ℕ} (hN : 2 + h * 2 ≤ N) {L₀ : ℝ}
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a →
      (Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧ nsq (sh a (W.ι i / 2 : ℝ)) ≤ L₀)
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a))))
    (e₃ e₄ : ℝ) {Ee Kk : ℝ} (hT : 0 < W.T i) (hTe : (W.T i ^ e₄) ^ W.ι i ≤ Ee)
    (hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk)
    {ζ : ℝ → ℂ} {C lo hi : ℝ} (hζ : TwiceDiffBoundedCut C lo hi ζ) {s : ℝ} (u u' : ℂ) (hu : u.re = s) (hu' : u'.re = s) :
    Integrable (KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u') (volume : Measure (ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h)) ∧
    (∀ p, Measurable fun t => KernelProductChangeData W i ψ u u' t p) ∧
    (∀ t, IsShiftedTame W c i (2 + h * 2 + (2 + h * 2)) (KernelProductChangeData W i ψ u u' t)) ∧
    (∀ μ : B.P →₀ ℕ, Real.exp (2 * (hi + 2 * h * (j + 2 * h))) < len μ →
      ∫ t, KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u' t * mono (KernelProductChangeData W i ψ u u' t) μ = 0) ∧
    ∫ t, ‖KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u' t‖ ≤
      (Real.exp (4 * ((h : ℝ) + 1) ^ 2 * L₀) + Real.exp (4 * (4 * ((h : ℝ) + 1) ^ 2 * L₀))) *
      (C * (hi - lo) * (Real.exp ((W.ι i - s) * lo) + Real.exp ((W.ι i - s) * hi)) * ZPartSizeBound W i KD h j * (Ee * Kk)) ^ 2 := by
  have hM := E.hM
  have hB := E.hB
  set M : ℝ := 4 * ((h : ℝ) + 1) ^ 2 * L₀ with hMd
  set Λ : ℝ := hi + 2 * h * (j + 2 * h) with hΛ
  obtain ⟨hs, hsM⟩ := summable_bT_sq_and_tsum_le (ψ := ψ) E (by omega) hd hS
  obtain ⟨hQ, hQb, G0, hG0, eQ, hk1⟩ :=
    line_Q E hN (fun a ha => (hS a ha).1) vdm ψ η j hη hd e₄ hT hTe hk hζ hu
  obtain ⟨hQ', hQb', G0', hG0', eQ', hk2⟩ :=
    line_Q E hN (fun a ha => (hS a ha).1) vdm ψ η j hη hd e₄ hT hTe hk hζ hu'
  obtain ⟨Num, hNc, hNb, hNm, hDe, hDc, hDb⟩ := pairingTail_parts (ψ := ψ) E hs hsM e₃ hT u u'
  have gr : Grd (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) := G2.grd (GradedExponentials.grd h u) (GradedExponentials.grd h u')
  have hQc' : Integrable (fun t => conj (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' t)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hQ'
  have hG0c : Integrable (fun t => conj (G0' t)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hG0'
  have hP : Integrable (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h =>
      ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t.1 * conj (ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' t.2))
      ((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) := hQ.mul_prod hQc'
  have hG : Integrable (KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u') ((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) :=
    hP.mul_bdd hDc.aestronglyMeasurable (ae_of_all _ hDb)
  have ha : ∀ p, Continuous fun t => KernelProductChangeData W i ψ u u' t p := fun p =>
    (((good_sum (ψ := ψ) E u).cont p).comp continuous_fst).add
      (Complex.continuous_conj.comp (((good_sum (ψ := ψ) E u').cont (bar p)).comp continuous_snd))
  refine ⟨by rw [Measure.volume_eq_prod]; exact hG, fun p => (ha p).measurable,
    fun t => isShiftedTame_add (isShiftedTame_theta_add ψ E hd u t.1) (isShiftedTame_st hM E.hW (isShiftedTame_theta_add ψ E hd u' t.2)), fun μ hμ => ?_, ?_⟩
  · rw [Measure.volume_eq_prod]
    have hμ' : 2 * Λ < Real.log (len μ) := by
      rw [← Real.log_exp (2 * Λ)]; exact Real.log_lt_log (Real.exp_pos _) hμ
    obtain ⟨b, hbs, hb⟩ := exists_majorant_pw_and_norm_D_az_le E (by omega) (fun a ha => (hS a ha).1) ψ hd
    have hz : ∀ t : ArtinGalois.A9.LineParameters h, ∀ a, (ArtinGalois.A9.lz W i t a).re = 2 * W.ι i := fun t a => by simp [ArtinGalois.A9.lz]
    have hlp : ∀ p, Continuous fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p := fun p => by
      simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
        continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)
    set l₁ : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t p =>
      pw W ψ (ArtinGalois.A9.lz W i t.1) p + conj (pw W ψ (ArtinGalois.A9.lz W i t.2) p) with hl₁
    set q : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t p => (ArtinGalois.A9.Θφ W i u t.1 + ArtinGalois.A9.Θψ W i ψ u t.1) p *
      st (ArtinGalois.A9.Θφ W i u' t.2 + ArtinGalois.A9.Θψ W i ψ u' t.2) (bar p) with hq
    have hq0 := fun p => pair_good E (good_sum (ψ := ψ) E u) (good_sum (ψ := ψ) E u') p
    have hl₁m : ∀ p, (fun t => l₁ t p) ∈ Spn (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) 0 := fun p =>
      Submodule.add_mem _ (G2.fst (GradedExponentials.grd h u') (theta_mem ψ E u p).2)
        (G2.snd (GradedExponentials.grd h u) (theta_mem ψ E u' p).2)
    have hl₁b : ∀ t p, ‖l₁ t p‖ ≤ 2 * ‖(b p : ℂ)‖ := fun t p => by
      refine (norm_add_le _ _).trans ?_
      rw [RCLike.norm_conj, two_mul]
      exact add_le_add (((hb _ (hz t.1)).1 p).trans ((le_abs_self _).trans_eq (by simp)))
        (((hb _ (hz t.2)).1 p).trans ((le_abs_self _).trans_eq (by simp)))
    have hsum₁ : ∀ t, Summable fun p => l₁ t p := fun t =>
      Summable.of_norm_bounded (hbs.mul_left 2) (hl₁b t)
    have hsumq : ∀ t, Summable fun p => q t p := fun t => Summable.of_norm_bounded hs fun p => (hq0 p).2.1 t
    have e1 : ∀ t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h, exp (∑' p, l₁ t p) =
        exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t.1) p) * conj (exp (∑' p, pw W ψ (ArtinGalois.A9.lz W i t.2) p)) := fun t => by
      have hw : ∀ t : ArtinGalois.A9.LineParameters h, Summable fun p => pw W ψ (ArtinGalois.A9.lz W i t) p := fun t =>
        Summable.of_norm_bounded hbs fun p => ((hb _ (hz t)).1 p).trans ((le_abs_self _).trans_eq (by simp))
      rw [← Complex.exp_conj, ← Complex.exp_add, Complex.conj_tsum]
      exact congrArg _ ((hw t.1).tsum_add (Summable.of_norm_bounded hbs fun p => by
        rw [RCLike.norm_conj]; exact ((hb _ (hz t.2)).1 p).trans ((le_abs_self _).trans_eq (by simp))))
    set G00 : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → ℂ := fun t => G0 t.1 * conj (G0' t.2) with hG00
    have hG00i : Integrable G00 ((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) := hG0.mul_prod hG0c
    have hgen : ∀ y, 2 * Λ < y → ∀ g ∈ G2 (GradedExponentials W i h u) (GradedExponentials W i h u') y,
        Integrable (fun t => G00 t * g t) ((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) ∧
          ∫ t, G00 t * g t ∂((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) = 0 := by
      rintro y hy _ ⟨x₁, x₂, f₁, f₂, h₁, h₂, hx, rfl⟩
      obtain ⟨i1, z1⟩ := hk1 x₁ f₁ h₁
      obtain ⟨i2, z2⟩ := hk2 x₂ f₂ h₂
      have e : (fun t : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h => G00 t * (f₁ t.1 * conj (f₂ t.2))) =
          fun t => (G0 t.1 * f₁ t.1) * conj (G0' t.2 * f₂ t.2) := by
        funext t; simp only [hG00, map_mul]; ring
      rw [e]
      refine ⟨i1.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp i2), ?_⟩
      rw [integral_prod_mul (fun t => G0 t * f₁ t) (fun t => conj (G0' t * f₂ t)), integral_conj]
      rcases lt_or_ge Λ x₁ with hh | hh
      · rw [z1 hh, zero_mul]
      · rw [z2 (by linarith), map_zero, mul_zero]
    set f : ArtinGalois.A9.LineParameters h × ArtinGalois.A9.LineParameters h → ℂ := fun t => mono (KernelProductChangeData W i ψ u u' t) μ with hf
    have hfm : Measurable f := measurable_mono (fun p => (ha p).measurable) μ
    have hfb : ∀ t, ‖f t‖ ≤ ‖mono (fun p => ((bT W i ψ p + bT W i ψ (bar p) : ℝ) : ℂ)) μ‖ := fun t =>
      norm_mono_le (fun p => by
        refine (norm_add_le _ _).trans (add_le_add ((good_sum (ψ := ψ) E u).le t.1 p) ?_)
        simp only [st, RCLike.norm_conj]
        exact (good_sum (ψ := ψ) E u').le t.2 (bar p)) μ
    have hfs : f ∈ Spn (G2 (GradedExponentials W i h u) (GradedExponentials W i h u')) (Real.log (len μ)) := by
      have := gr.mono_mem hM hB (KernelProductChangeData W i ψ u u') (fun p => Real.log (nm p)) (fun p =>
        Submodule.add_mem _ (G2.fst (GradedExponentials.grd h u') (theta_mem ψ E u p).1) (by
          have h2 := G2.snd (Gb := GradedExponentials W i h u') (GradedExponentials.grd (W := W) (i := i) h u)
            (theta_mem ψ E u' (bar p)).1
          rw [ArtinGaloisProofs.CutoffMomentBound.placeNorm_bar₃ hM hB] at h2
          exact h2)) μ
      rwa [log_len hM hB] at this
    have hl₁c : ∀ p, Continuous fun t => l₁ t p := fun p => ((hlp p).comp continuous_fst).add
      (Complex.continuous_conj.comp ((hlp p).comp continuous_snd))
    have key := both_difference_terms_vanish hM hB gr hG00i hμ' hgen hfs hfm hfb hNc hNb hNm l₁ q hl₁c (fun p => (hq0 p).1)
      hl₁m (fun p => (hq0 p).2.2) _ _ (hbs.mul_left 2) hs hl₁b (fun t p => (hq0 p).2.1 t)
    rw [← key]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u' t * f t = _
    beta_reduce
    rw [(hsum₁ t).tsum_add (hsumq t), Complex.exp_add, e1]
    simp only [KernelProductChange, hDe, hq, hG00, eQ, eQ', map_mul]
    ring
  · rw [Measure.volume_eq_prod]
    calc ∫ t, ‖KernelProductChange W i vdm ψ η j e₃ e₄ ζ u u' t‖ ∂((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume)
        ≤ ∫ t, (Real.exp M + Real.exp (4 * M)) * (‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t.1‖ *
            ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' t.2‖) ∂((volume : Measure (ArtinGalois.A9.LineParameters h)).prod volume) := by
          refine integral_mono hG.norm ((hQ.norm.mul_prod hQ'.norm).const_mul _) fun t => ?_
          simp only [KernelProductChange, norm_mul, RCLike.norm_conj]
          rw [mul_comm (Real.exp M + _)]
          exact mul_le_mul_of_nonneg_left (hDb t) (by positivity)
      _ ≤ _ := by
          rw [integral_const_mul, integral_prod_mul (fun t => ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t‖)
            (fun t => ‖ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u' t‖), sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hQb hQb' (integral_nonneg fun t => norm_nonneg _)
            ((integral_nonneg fun t => norm_nonneg _).trans hQb)) (by positivity)

end ArtinGaloisProofs.LowProductMeanSteps
