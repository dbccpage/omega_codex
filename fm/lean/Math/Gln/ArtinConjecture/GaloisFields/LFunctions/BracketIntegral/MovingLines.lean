import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate FourierTransform Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW

def w1 (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

lemma w1_nonneg (t : ℝ) : 0 ≤ w1 t := by unfold w1; positivity
lemma w1_int : Integrable w1 := integrable_inv_one_add_sq

lemma hat_le {f : ℝ → ℂ} {a b M E : ℝ} {z : ℂ} (hab : a ≤ b) (hs : tsupport f ⊆ Icc a b) (hM : ∀ ν, ‖f ν‖ ≤ M)
    (hE : ∀ ν ∈ Icc a b, Real.exp (z.re * ν) ≤ E) : ‖hat f z‖ ≤ M * E * (b - a) := by
  have hE0 : 0 ≤ E := le_trans (Real.exp_pos _).le (hE a ⟨le_rfl, hab⟩)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a)
  unfold hat
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) fun ν hν => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hν (hs h), zero_mul]]
  refine (norm_setIntegral_le_of_norm_le_const (C := M * E) measure_Icc_lt_top fun ν hν => ?_).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul (hM ν) (hE ν hν) (Real.exp_pos _).le hM0
  · simp [hab]

lemma hat_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (z : ℂ) :
    hat (deriv f) z = - (z * hat f z) := by
  have hd : ∀ ν : ℝ, HasDerivAt (fun ν : ℝ => exp (z * ν)) (exp (z * ν) * z) ν := fun ν => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := ν)).const_mul z).cexp
  have hfd : ∀ ν : ℝ, HasDerivAt f (deriv f ν) ν := fun ν => ((hf.differentiable (by simp)) ν).hasDerivAt
  have he : Continuous fun ν : ℝ => exp (z * ν) := by fun_prop
  have hd0 : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := deriv f)
    (v := fun ν : ℝ => exp (z * ν)) (v' := fun ν : ℝ => exp (z * ν) * z) (fun ν _ => hfd ν) (fun ν _ => hd ν)
    ((hf.continuous.mul (he.mul continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((hd0.mul he).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((hf.continuous.mul he).integrable_of_hasCompactSupport hc.mul_right)
  unfold hat
  rw [← integral_const_mul]
  have : (fun ν : ℝ => z * (f ν * exp (z * ν))) = fun ν => f ν * (exp (z * ν) * z) := by funext ν; ring
  rw [this, h, neg_neg]

lemma hat_decay {f : ℝ → ℂ} {a b M E : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ Icc a b)
    (hM : ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k f ν‖ ≤ M) (x t : ℝ) (hE : ∀ ν ∈ Icc a b, Real.exp (x * ν) ≤ E) :
    ‖hat f (x + t * I)‖ ≤ 2 * (M * E * (b - a)) * w1 t := by
  set z : ℂ := x + t * I with hz
  have hre : z.re = x := by simp [hz]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport f).trans hs)
  have h0 : ‖hat f z‖ ≤ M * E * (b - a) :=
    hat_le hab hs (fun ν => by simpa using hM 0 (by norm_num) ν) (by rw [hre]; exact hE)
  have hd1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h2 : ‖hat (deriv (deriv f)) z‖ ≤ M * E * (b - a) := by
    refine hat_le hab ((tsupport_deriv_subset.trans tsupport_deriv_subset).trans hs) (fun ν => ?_) (by rw [hre]; exact hE)
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hM 2 le_rfl ν
  rw [hat_deriv hd1 hc.deriv, hat_deriv (hf.of_le (by norm_num)) hc] at h2
  have h3 : ‖z‖ ^ 2 * ‖hat f z‖ ≤ M * E * (b - a) := by
    refine le_trans (le_of_eq ?_) h2
    simp only [norm_neg, norm_mul, mul_neg]; ring
  have h4 : t ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hz]; nlinarith [sq_nonneg x]
  unfold w1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (hat f z))]

lemma hat_differentiable {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : Differentiable ℂ (hat f) := by
  intro z₀
  obtain ⟨R, hR⟩ := (hc.isCompact).isBounded.subset_closedBall 0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun z (ν : ℝ) => f ν * exp (z * ν))
    (F' := fun z (ν : ℝ) => f ν * (exp (z * ν) * ν)) (x₀ := z₀)
    (bound := fun ν => ‖f ν‖ * (Real.exp ((‖z₀‖ + 1) * |ν|) * |ν|)) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (by fun_prop : Continuous fun ν : ℝ => f ν * exp (z * ν)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun ν : ℝ => f ν * exp (z₀ * ν)).integrable_of_hasCompactSupport hc.mul_right)
    ((by fun_prop : Continuous fun ν : ℝ => f ν * (exp (z₀ * ν) * ν)).aestronglyMeasurable)
    (Eventually.of_forall fun ν z hz => ?_)
    ((by fun_prop : Continuous fun ν : ℝ => ‖f ν‖ * (Real.exp ((‖z₀‖ + 1) * |ν|) * |ν|)).integrable_of_hasCompactSupport
      hc.norm.mul_right)
    (Eventually.of_forall fun ν z _ => ?_)
  · exact key.2.differentiableAt
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have := norm_le_norm_add_norm_sub' z z₀
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  · simpa using (((hasDerivAt_id z).mul_const (ν : ℂ)).cexp).const_mul (f ν)

lemma hat_inv {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ Icc a b)
    (hM : ∀ k ≤ 2, ∀ ν, ‖iteratedDeriv k f ν‖ ≤ M) (σ ν : ℝ) :
    ∫ t : ℝ, hat f (σ + t * I) * exp (-((σ + t * I) * ν)) = 2 * Real.pi * f ν := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport f).trans hs)
  set g : ℝ → ℂ := fun x => f x * exp ((σ : ℂ) * x) with hgdef
  have hgc : Continuous g := hf.continuous.mul (by fun_prop)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hc.mul_right
  have hF : ∀ w : ℝ, 𝓕 g w = hat f (σ + (-(2 * Real.pi) * w : ℝ) * I) := fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold hat
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hgdef, smul_eq_mul]
    rw [add_mul, Complex.exp_add]
    push_cast
    ring_nf
  obtain ⟨E, hE⟩ : ∃ E, ∀ x ∈ Icc a b, Real.exp (σ * x) ≤ E :=
    ⟨Real.exp (max (σ * a) (σ * b)), fun x hx => Real.exp_le_exp.2 (by
      rcases le_total 0 σ with h | h
      · exact le_max_of_le_right (by nlinarith [hx.2])
      · exact le_max_of_le_left (by nlinarith [hx.1]))⟩
  have hhat : Integrable fun t : ℝ => hat f (σ + t * I) :=
    (w1_int.const_mul (2 * (M * E * (b - a)))).mono'
      (((hat_differentiable hf.continuous hc).continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t => hat_decay hab hf hs hM σ t hE)
  have hFi : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun w : ℝ => hat f (σ + (-(2 * Real.pi) * w : ℝ) * I) from funext hF]
    exact hhat.comp_mul_left' (R := -(2 * Real.pi)) (by simp [Real.pi_ne_zero])
  have h := congrFun (hgc.fourierInv_fourier_eq hgi hFi) ν
  rw [Real.fourierInv_eq'] at h
  set G : ℝ → ℂ := fun t => hat f (σ + t * I) * exp (-(t * I * ν)) with hG
  have h1 : (∫ v : ℝ, G (-(2 * Real.pi) * v)) = g ν := by
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hG, hF, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
  rw [Measure.integral_comp_mul_left, Complex.real_smul] at h1
  have hp : |(-(2 * Real.pi))⁻¹| = (2 * Real.pi)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos]
  rw [hp] at h1
  have h2 : ∫ t : ℝ, hat f (σ + t * I) * exp (-((σ + t * I) * ν)) = exp (-(σ * ν : ℂ)) * ∫ t, G t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hG]
    rw [add_mul, neg_add, Complex.exp_add]; ring
  have h3 : ∫ t, G t = 2 * Real.pi * g ν := by
    rw [← h1]; push_cast; field_simp
  rw [h2, h3, hgdef]
  simp only
  rw [mul_comm (f ν) _, ← mul_assoc, mul_comm (exp _) (2 * (Real.pi : ℂ)), mul_assoc, ← mul_assoc (exp _),
    ← Complex.exp_add]
  simp

lemma shift1 (G : ℂ → ℂ) (a b C : ℝ) (hab : a ≤ b) (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖G z‖ ≤ C * w1 z.im) :
    ∫ t : ℝ, G (a + t * I) = ∫ t : ℝ, G (b + t * I) := by
  have hcont : ∀ x : ℝ, a ≤ x → x ≤ b → Continuous fun t : ℝ => G (x + t * I) := fun x h1 h2 =>
    continuous_iff_continuousAt.2 fun t => by
      have hg : ContinuousAt G (x + t * I) := (hd _ (by simp [h1]) (by simp [h2])).continuousAt
      exact ContinuousAt.comp' (g := G) (f := fun t : ℝ => (x : ℂ) + t * I) hg (by fun_prop)
  have hint : ∀ x : ℝ, a ≤ x → x ≤ b → Integrable fun t : ℝ => G (x + t * I) := fun x h1 h2 =>
    (w1_int.const_mul C).mono' (hcont x h1 h2).aestronglyMeasurable (Eventually.of_forall fun t => by
      simpa using hb (x + t * I) (by simp [h1]) (by simp [h2]))
  have ha := intervalIntegral_tendsto_integral (hint a le_rfl hab) tendsto_neg_atTop_atBot tendsto_id
  have hb' := intervalIntegral_tendsto_integral (hint b hab le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have key : ∀ R : ℝ, 0 ≤ R → ‖(∫ y in (-R)..R, G (b + y * I)) - ∫ y in (-R)..R, G (a + y * I)‖ ≤
      2 * (C * w1 R * |b - a|) := by
    intro R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨a, -R⟩ ⟨b, R⟩ fun z hz => by
      rw [Complex.mem_reProdIm, uIcc_of_le hab] at hz
      exact (hd z hz.1.1 hz.1.2).differentiableWithinAt
    simp only at h
    have hh : ∀ s : ℝ, ‖∫ x in a..b, G (x + s * I)‖ ≤ C * w1 s * |b - a| := fun s =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        simpa using hb (x + s * I) (by simp [hx.1.le]) (by simp [hx.2])
    have e : I • ((∫ y in (-R)..R, G (b + y * I)) - ∫ y in (-R)..R, G (a + y * I)) =
        (∫ x in a..b, G (x + R * I)) - ∫ x in a..b, G (x + (-R : ℝ) * I) := by
      simp only [smul_eq_mul] at h ⊢
      push_cast at h ⊢
      linear_combination h
    have h2 := norm_sub_le (∫ x in a..b, G (x + R * I)) (∫ x in a..b, G (x + (-R : ℝ) * I))
    rw [← e, norm_smul, norm_I, one_mul] at h2
    have h3 := hh R; have h4 := hh (-R)
    simp only [w1, neg_sq] at h3 h4 ⊢
    linarith
  have hw : Tendsto (fun R => 2 * (C * w1 R * |b - a|)) atTop (𝓝 0) := by
    have : Tendsto w1 atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    simpa using ((this.const_mul C).mul_const |b - a|).const_mul 2
  have h0 := squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono key) hw
  exact (sub_eq_zero.1 (tendsto_nhds_unique (hb'.sub ha) h0)).symm

variable {ι : Type} [Fintype ι]
def ln (σ s : ι → ℝ) : ι → ℂ := fun k => (σ k : ℂ) + s k * I
def wP (s : ι → ℝ) : ℝ := ∏ k, w1 (s k)
lemma productWeight_nonneg (s : ι → ℝ) : 0 ≤ wP s := Finset.prod_nonneg fun k _ => w1_nonneg _
lemma integrable_productWeight : Integrable (wP : (ι → ℝ) → ℝ) := Integrable.fintype_prod fun _ => w1_int
def reP (q : ι → ℂ) : ι → ℝ := fun k => (q k).re

structure Box (F : (ι → ℂ) → ℂ) (lo hi : ι → ℝ) : Prop where
  meas : ∀ σ ∈ Icc lo hi, (∀ k, σ k = lo k ∨ σ k = hi k) → AEStronglyMeasurable (fun s => F (ln σ s))
  diff : ∀ q, reP q ∈ Icc lo hi → ∀ k, lo k < hi k → DifferentiableAt ℂ (fun z => F (Function.update q k z)) (q k)
  bd : ∃ C, ∀ σ ∈ Icc lo hi, ∀ s, ‖F (ln σ s)‖ ≤ C * wP s

lemma Box.intble {F : (ι → ℂ) → ℂ} {lo hi σ : ι → ℝ} (h : Box F lo hi) (hσ : σ ∈ Icc lo hi)
    (hσc : ∀ k, σ k = lo k ∨ σ k = hi k) :
    Integrable fun s => F (ln σ s) := by
  obtain ⟨C, hC⟩ := h.bd
  exact (integrable_productWeight.const_mul C).mono' (h.meas σ hσ hσc) (Eventually.of_forall (hC σ hσ))

lemma Box.shift1 {F : (ι → ℂ) → ℂ} {lo hi : ι → ℝ} (h : Box F lo hi) (k : ι) {σ σ' : ι → ℝ} (hσ : σ ∈ Icc lo hi)
    (hσ' : σ' ∈ Icc lo hi) (hσc : ∀ k, σ k = lo k ∨ σ k = hi k) (hσc' : ∀ k, σ' k = lo k ∨ σ' k = hi k)
    (he : ∀ l ≠ k, σ l = σ' l) (hle : σ k ≤ σ' k) :
    ∫ s, F (ln σ s) = ∫ s, F (ln σ' s) := by
  rcases hle.eq_or_lt with hk | hk
  · have : σ = σ' := funext fun l => by rcases eq_or_ne l k with rfl | hl <;> [exact hk; exact he l hl]
    rw [this]
  have hlt : lo k < hi k := lt_of_le_of_lt (hσ.1 k) (lt_of_lt_of_le hk (hσ'.2 k))
  obtain ⟨C, hC⟩ := h.bd
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun l => l = k)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun l => l = k)
  rw [← hp.symm.integral_comp', ← hp.symm.integral_comp']
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by exact (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (h.intble hσ hσc)),
    integral_prod_symm _ (by exact (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (h.intble hσ' hσc'))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hu : ∀ (inst : Fintype {l // l = k}) (φ : ({l // l = k} → ℝ) → ℂ),
      ∫ x, φ x ∂(@Measure.pi {l // l = k} (fun _ => ℝ) inst _ fun _ => volume) =
        ∫ t : ℝ, φ ((MeasurableEquiv.funUnique {l // l = k} ℝ).symm t) := fun inst φ => by
    obtain rfl : inst = Unique.fintype := Subsingleton.elim _ _
    exact ((volume_preserving_funUnique {l // l = k} ℝ).symm.integral_comp' φ).symm
  simp only
  refine (hu _ _).trans (Eq.trans ?_ (hu _ _).symm)
  set s₀ : ι → ℝ := fun l => if hl : l = k then 0 else y ⟨l, hl⟩ with hs₀
  have hval : ∀ (τ : ι → ℝ), (∀ l ≠ k, τ l = σ l) → ∀ t : ℝ,
      ln τ (e.symm ((MeasurableEquiv.funUnique {l // l = k} ℝ).symm t, y)) =
        Function.update (ln σ s₀) k (τ k + t * I) := by
    intro τ hτ t
    funext l
    by_cases hl : l = k
    · subst hl
      simp [ln, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    · simp [ln, e, hl, hs₀, hτ l hl, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  simp only [hval σ (fun _ _ => rfl), hval σ' (fun l hl => (he l hl).symm)]
  refine ArtinGaloisProofs.EmptyConfigurationTerm.shift1 (fun z => F (Function.update (ln σ s₀) k z)) _ _
    (C * ∏ l ∈ Finset.univ.erase k, w1 (s₀ l)) hle (fun z h1 h2 => ?_) (fun z h1 h2 => ?_)
  all_goals
    have hm : Function.update σ k z.re ∈ Icc lo hi := ⟨fun l => by
        by_cases hl : l = k
        · subst hl; simpa using (hσ.1 l).trans h1
        · simpa [hl] using hσ.1 l, fun l => by
        by_cases hl : l = k
        · subst hl; simpa using h2.trans (hσ'.2 l)
        · simpa [hl] using hσ.2 l⟩
  · have := h.diff (Function.update (ln σ s₀) k z) (by
      convert hm using 1
      funext l
      by_cases hl : l = k
      · subst hl; simp [reP]
      · simp [reP, hl, ln]) k hlt
    simpa using this
  · have e1 : Function.update (ln σ s₀) k z = ln (Function.update σ k z.re) (Function.update s₀ k z.im) := by
      funext l
      by_cases hl : l = k
      · subst hl; simp [ln]
      · simp [hl, ln]
    have := hC _ hm (Function.update s₀ k z.im)
    rw [← e1] at this
    refine this.trans (le_of_eq ?_)
    rw [wP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self,
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
    ring

lemma Box.shift {F : (ι → ℂ) → ℂ} {lo hi : ι → ℝ} (h : Box F lo hi) (hlh : lo ≤ hi) :
    ∫ s, F (ln lo s) = ∫ s, F (ln hi s) := by
  set σ := lo with hσd
  set σ' := hi with hσd'
  have hσ : σ ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hσ' : σ' ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  suffices H : ∀ S : Finset ι, ∫ s, F (ln σ s) = ∫ s, F (ln (fun l => if l ∈ S then σ' l else σ l) s) by
    simpa using H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [ih]
    set τ : ι → ℝ := fun l => if l ∈ S then σ' l else σ l with hτ
    set τ' : ι → ℝ := fun l => if l ∈ insert k S then σ' l else σ l with hτ'
    have m : τ ∈ Icc lo hi := ⟨fun l => by by_cases hl : l ∈ S <;> simp [hτ, hl, hσ.1 l, hσ'.1 l],
      fun l => by by_cases hl : l ∈ S <;> simp [hτ, hl, hσ.2 l, hσ'.2 l]⟩
    have m' : τ' ∈ Icc lo hi :=
      ⟨fun l => by by_cases hl : l ∈ insert k S <;> simp only [hτ', hl, if_true, if_false, hσ.1 l, hσ'.1 l],
      fun l => by by_cases hl : l ∈ insert k S <;> simp only [hτ', hl, if_true, if_false, hσ.2 l, hσ'.2 l]⟩
    have c : ∀ k, τ k = lo k ∨ τ k = hi k := fun l => by by_cases hl : l ∈ S <;> simp [hτ, hl, hσd, hσd']
    have c' : ∀ k, τ' k = lo k ∨ τ' k = hi k := fun l => by
      by_cases hl : l ∈ insert k S <;> simp only [hτ', hl, if_true, if_false, hσd, hσd', eq_self, or_true, true_or]
    rcases le_total (τ k) (τ' k) with hle | hle
    · exact h.shift1 k m m' c c' (fun l hl => by simp [hτ, hτ', hl]) hle
    · exact (h.shift1 k m' m c' c (fun l hl => by simp [hτ, hτ', hl]) hle).symm
end ArtinGaloisProofs.EmptyConfigurationTerm
