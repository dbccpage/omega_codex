import Gln.ArtinConjecture.GaloisFields.LFunctions.WickExpansion.MeanDerivative
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Wick
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Poly

abbrev ln (σ t : ℝ) : ℂ := (σ : ℂ) + t * I

lemma verticalLine_re₂ (σ t : ℝ) : (ln σ t).re = σ := by simp

def ker (Y σ t : ℝ) : ℂ := (Y : ℂ) ^ ln σ t * kk (ln σ t)

lemma ker_int (hC : LabelledConfigurationBounds.CutInt) {Y σ : ℝ} (hY : 0 < Y) (hσ : 0 < σ) :
    Continuous (ker Y σ) ∧ Integrable (ker Y σ) := by
  obtain ⟨Gf, hG, -, hk, hb⟩ := hC.2
  obtain ⟨K, hK⟩ := hb 2 σ
  have e : ker Y σ = fun t => (Y : ℂ) ^ ln σ t * (Gf (ln σ t) / ln σ t) := by
    funext t; rw [ker, hk _ (by rw [verticalLine_re₂]; exact hσ)]
  have hc : Continuous (ker Y σ) := by
    rw [e]
    refine Continuous.mul ?_ (Continuous.div (hG.continuous.comp (by fun_prop)) (by fun_prop) fun t h => ?_)
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 hY.ne'))
    · have := congrArg Complex.re h
      rw [verticalLine_re₂] at this; simp at this; linarith
  refine ⟨hc, Integrable.mono' (g := fun t : ℝ => Y ^ σ * (|K| * (1 + t ^ 2)⁻¹ / σ))
    (((integrable_inv_one_add_sq.const_mul _).div_const _).const_mul _) hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)⟩
  rw [e]
  simp only [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hY, verticalLine_re₂]
  have h1 : σ ≤ ‖ln σ t‖ := by
    have := Complex.abs_re_le_norm (ln σ t); rw [verticalLine_re₂, abs_of_pos hσ] at this; exact this
  have h2 : |t| ≤ ‖ln σ t‖ := by simpa using Complex.abs_im_le_norm (ln σ t)
  have h3 : ‖Gf (ln σ t)‖ ≤ |K| * (1 + t ^ 2)⁻¹ := by
    refine (hK _ (by rw [verticalLine_re₂, abs_of_pos hσ])).trans ?_
    have h0 : 0 < 1 + ‖ln σ t‖ := by positivity
    rw [Real.rpow_neg h0.le, Real.rpow_natCast]
    refine mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg _)
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg t, sq_abs t]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h3 hσ h1) (by positivity)

variable {B : Base}

section mono
variable (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
include hM hB

lemma placeNorm_pos₇ (p : B.P) : 0 < nm p := by have := ((hM B.toPlaces hB).1 p).2.2.2; omega

lemma norm_sh_ln (a : B.P → ℂ) (σ t : ℝ) (p : B.P) : ‖sh a (ln σ t) p‖ = ‖sh a σ p‖ := by
  simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (placeNorm_pos₇ hM hB p), Complex.neg_re, verticalLine_re₂, Complex.ofReal_re]

lemma placeNorm_le_length_of_mem_support₂ {μ : B.P →₀ ℕ} {p : B.P} (hp : p ∈ μ.support) : nm p ≤ len μ := by
  refine le_trans ?_ (Finset.single_le_prod' (f := fun q => nm q ^ μ q)
    (fun q _ => Nat.one_le_pow _ _ (placeNorm_pos₇ hM hB q)) hp)
  exact Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _

omit hM hB in
lemma cut_ne_le {Y : ℝ} (hY : 0 < Y) {μ : B.P →₀ ℕ} (h : η₀ (Real.log (len μ / Y)) ≠ 0) :
    (len μ : ℝ) ≤ Real.exp 1 * Y := by
  by_contra hh
  push Not at hh
  apply h
  apply Real.smoothTransition.zero_of_nonpos
  have hl : 0 < (len μ : ℝ) / Y := div_pos ((by positivity : 0 < Real.exp 1 * Y).trans hh) hY
  have : (1 : ℝ) ≤ Real.log (len μ / Y) := by
    rw [Real.le_log_iff_exp_le hl, le_div_iff₀ hY]; exact hh.le
  linarith

end mono

variable (W : TowerWithFamilies B) (i : W.Fam)

def co (μ : B.P →₀ ℕ) (g : W.K) : ℂ := MvPowerSeries.coeff μ (QuadraticExpSeries fun p => W.x i p g)

lemma co_eq (hMx : MeanValueSeriesProperties.FormalExponentialProperties) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (QuadraticExpSeries fun p g => W.x i p g) = co W i μ := by
  funext g
  exact (hMx B.toPlaces ℂ).2.2.2.2 W.K (fun p g => W.x i p g) μ g

lemma co_mem (hM : MeanValueSeriesProperties.Mono) (hMx : MeanValueSeriesProperties.FormalExponentialProperties) (hP : MeanValueSeriesProperties.Poly) {c : Consts} (hW : W.A3 c) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∉ W.S) : co W i μ ∈ W.LenK i (len μ) := by
  have := hW.probΩ i
  obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (W.μΩ i)
  obtain ⟨-, hP⟩ := hP B c W hB hW
  obtain ⟨-, -, -, hK, hL, -, hV⟩ := hP i
  have h := hV (fun p (z : W.Pt i) => W.x i p z.2) (fun p hp => (hK _ _ (x_mem W i p hp)).2.2.2.1) μ hμ
  have h2 := (hL _ _ h).2.2.2.1 o
  convert h2 using 1
  funext g
  exact ((hMx B.toPlaces ℂ).2.2.2.2 (W.Pt i) (fun p z => W.x i p z.2) μ (o, g)).symm

lemma cut_sum (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (hMx : MeanValueSeriesProperties.FormalExponentialProperties) {Y : ℝ} (hY : 0 < Y) (a : B.P → ℂ) :
    cut (QuadraticExpSeries fun p g => W.x i p g) a Y = ∑ μ ∈ ((hM B.toPlaces hB).2.1 (Real.exp 1 * Y)).2.toFinset,
      ((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • co W i μ := by
  rw [cut, finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun μ _ => by rw [co_eq W i hMx]
  · intro μ h
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    refine cut_ne_le hY fun h0 => h ?_
    simp [h0]

lemma cut_mem (hM : MeanValueSeriesProperties.Mono) (hMx : MeanValueSeriesProperties.FormalExponentialProperties) (hP : MeanValueSeriesProperties.Poly) {c : Consts} (hW : W.A3 c) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    {Y : ℝ} (hY : 0 < Y) (a : B.P → ℂ) (ha : ∀ p, pl p ∈ W.S → a p = 0) :
    cut (QuadraticExpSeries fun p g => W.x i p g) a Y ∈ W.LenK i (Real.exp 1 * Y) := by
  rw [cut_sum W i hM hB hMx hY a]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
  by_cases h : ∀ p ∈ μ.support, pl p ∉ W.S
  · exact Submodule.smul_mem _ _ (compactLengthSpace_monotone W i hμ (co_mem W i hM hMx hP hW hB μ h))
  · push Not at h
    obtain ⟨p, hp, hS⟩ := h
    have : mono a μ = 0 := Finset.prod_eq_zero hp (by simp [ha p hS, zero_pow (Finsupp.mem_support_iff.1 hp)])
    simp [this]

variable (hM : MeanValueSeriesProperties.Mono) (hMx : MeanValueSeriesProperties.FormalExponentialProperties) (hE : LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hC : LabelledConfigurationBounds.CutInt) (hB : B.toPlaces.HasBoundedNormMultiplicity)
  {Y σ : ℝ} (hY : 0 < Y) (hσ : 0 < σ)
include hM hMx hE hC hB hY hσ

lemma cut_int (a : B.P → ℂ) (T : ℕ) (hT : Real.exp 1 * Y ≤ T) (g : W.K) :
    cut (QuadraticExpSeries fun p g => W.x i p g) a Y g =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ker Y σ t * W.NormalizedExponentialFunction i (sh (part 0 (T : ℝ) a) (ln σ t)) g := by
  set b := part 0 (T : ℝ) a with hb
  have hbf : Fin' b := fin_part hM hB _ a
  have hsf : ∀ u, Fin' (sh b u) := fun u => hbf.subset fun p h => by simpa [sh] using left_ne_zero_of_mul h
  have hlen : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) ≤ Real.exp 1 * Y → mono b μ = mono a μ := fun μ hμ =>
    Finsupp.prod_congr fun p hp => by
      rw [hb, part, if_pos ⟨by exact_mod_cast placeNorm_pos₇ hM hB p,
        ((Nat.cast_le.2 (placeNorm_le_length_of_mem_support₂ hM hB hp)).trans hμ).trans hT⟩]
  have hshm := (hM B.toPlaces hB).2.2.2.2.1
  have hlp : ∀ μ : B.P →₀ ℕ, 0 < len μ := fun μ => ((hM B.toPlaces hB).2.2.2.1 μ μ).2.1
  let Ψ : (B.P →₀ ℕ) → ℝ → ℂ := fun μ t => ker Y σ t * (mono (sh b (ln σ t)) μ * co W i μ g)
  obtain ⟨hkc, hki⟩ := ker_int hC hY hσ
  have hnorm : ∀ μ t, ‖Ψ μ t‖ = ‖ker Y σ t‖ * ‖mono (sh b σ) μ * co W i μ g‖ := by
    intro μ t
    simp only [Ψ, norm_mul, hshm, Complex.norm_natCast_cpow_of_pos (hlp μ), Complex.neg_re, verticalLine_re₂, Complex.ofReal_re]
  have hsum : Summable fun μ => ∫ t, ‖Ψ μ t‖ := by
    simp only [hnorm, integral_mul_const]
    exact ((hE B.toPlaces hB (fun p => W.x i p g) _ (hsf _)).2).mul_left _
  have hint : ∀ μ, Integrable (Ψ μ) := by
    intro μ
    refine Integrable.mono' (hki.norm.mul_const ‖mono (sh b σ) μ * co W i μ g‖) ?_
      (Eventually.of_forall fun t => (hnorm μ t).le)
    simp only [Ψ, hshm]
    refine (hkc.mul ((continuous_const.mul ?_).mul continuous_const)).aestronglyMeasurable
    exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (hlp μ).ne'))
  have : Countable (B.P →₀ ℕ) := Set.countable_univ_iff.1
    ((Set.countable_iUnion fun n : ℕ => ((hM B.toPlaces hB).2.1 n).2.countable).mono
      fun μ _ => Set.mem_iUnion.2 ⟨len μ, show (len μ : ℝ) ≤ ((len μ : ℕ) : ℝ) from le_rfl⟩)
  have h := integral_tsum_of_summable_integral_norm hint hsum
  have h1 : ∀ t, ∑' μ, Ψ μ t = ker Y σ t * W.NormalizedExponentialFunction i (sh b (ln σ t)) g := fun t => by
    simp only [Ψ]
    rw [tsum_mul_left]
    exact congrArg _ (hE B.toPlaces hB (fun p => W.x i p g) _ (hsf _)).1.tsum_eq
  have h2 : ∀ μ, ∫ t, Ψ μ t = (2 * Real.pi : ℂ) * ((η₀ (Real.log (len μ / Y)) : ℂ) * mono b μ * co W i μ g) := by
    intro μ
    have hl : (0 : ℝ) < len μ := by exact_mod_cast hlp μ
    have hc := hC.1 (Y / len μ) σ (div_pos hY hl) hσ
    rw [← Real.log_inv, inv_div] at hc
    rw [hc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_mul,
      ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Ψ, ker, hshm]
    rw [Complex.cpow_neg, div_eq_mul_inv Y, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hY.le (inv_nonneg.2 hl.le), Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hl.le]; exact Real.pi_pos.ne), Complex.ofReal_natCast]
    ring
  simp only [h1] at h
  rw [← h]
  simp only [h2]
  rw [tsum_mul_left, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero]),
    tsum_eq_sum (s := ((hM B.toPlaces hB).2.1 (Real.exp 1 * Y)).2.toFinset), cut_sum W i hM hB hMx hY a,
    Finset.sum_apply]
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    rw [hlen μ hμ]; simp
  · intro μ hμ
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    have : η₀ (Real.log (len μ / Y)) = 0 := by_contra fun hh => hμ (cut_ne_le hY hh)
    simp [this]

lemma meanCutExchange_truncated [IsFiniteMeasure W.μK] (a Θ : B.P → ℂ) (T : ℕ) (hT : Real.exp 1 * Y ≤ T)
    {f : W.K → ℂ} (hf : IsMeasurableBounded f) (hΘ : Fin' Θ) :
    let F : ℝ → ℂ := fun t => ker Y σ t * D (sh (part 0 (T : ℝ) a) (ln σ t)) Θ *
      G W i f (Θ + sh (part 0 (T : ℝ) a) (ln σ t))
    Integrable F ∧ G W i (f * cut (QuadraticExpSeries fun p g => W.x i p g) a Y) Θ = (2 * Real.pi : ℂ)⁻¹ * ∫ t, F t := by
  set b := part 0 (T : ℝ) a with hb
  intro F
  have hbf : Fin' b := fin_part hM hB _ a
  have hsf : ∀ u, Fin' (sh b u) := fun u => hbf.subset fun p h => by simpa [sh] using left_ne_zero_of_mul h
  obtain ⟨hkc, hki⟩ := ker_int hC hY hσ
  obtain ⟨hm, Mc, hc⟩ := hf.mul (MB_Vf_of_finite_support W i hΘ)
  simp only [Pi.mul_apply] at hc
  let s := hbf.toFinset
  have hout : ∀ p ∉ s, ∀ u, sh b u p = 0 := fun p hp u => by simp [sh, show b p = 0 by simpa [s] using hp]
  have hVf : ∀ u g, W.NormalizedExponentialFunction i (sh b u) g =
      exp (∑ p ∈ s, sh b u p * W.x i p g - (∑ p ∈ s, sh b u p * sh b u (bar p)) / 2) := by
    intro u g
    simp only [TowerWithFamilies.NormalizedExponentialFunction, pr]
    rw [tsum_eq_sum (s := s) fun p hp => by simp [hout p hp], tsum_eq_sum (s := s) fun p hp => by simp [hout p hp]]
  let C := Real.exp (∑ p ∈ s, ‖sh b σ p‖ * (W.N + 1) + (∑ p ∈ s, ‖sh b σ p‖ * ‖sh b σ (bar p)‖) / 2)
  have hVb : ∀ t g, ‖W.NormalizedExponentialFunction i (sh b (ln σ t)) g‖ ≤ C := by
    intro t g
    rw [hVf, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_sh_ln hM hB]
      exact mul_le_mul_of_nonneg_left (x_norm W i p g) (norm_nonneg _)
    · rw [norm_div, Complex.norm_ofNat]
      gcongr
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => ?_)
      rw [norm_mul, norm_sh_ln hM hB, norm_sh_ln hM hB]
  let Φ : ℝ × W.K → ℂ := fun z => ker Y σ z.1 * (f z.2 * W.NormalizedExponentialFunction i Θ z.2 * W.NormalizedExponentialFunction i (sh b (ln σ z.1)) z.2)
  have hΦm : Measurable Φ := by
    refine (hkc.measurable.comp measurable_fst).mul ((hm.comp measurable_snd).mul ?_)
    simp only [hVf]
    have hsm : ∀ p, Measurable fun z : ℝ × W.K => sh b (ln σ z.1) p := fun p => by
      refine Measurable.comp (g := fun t => sh b (ln σ t) p) ?_ measurable_fst
      refine (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))).measurable
      exact_mod_cast (placeNorm_pos₇ hM hB p).ne'
    exact Complex.measurable_exp.comp ((Finset.measurable_sum _ fun p _ =>
      (hsm p).mul ((meas_x W i p).comp measurable_snd)).sub
        ((Finset.measurable_sum _ fun p _ => (hsm p).mul (hsm (bar p))).div_const 2))
  have hΦi : Integrable Φ (volume.prod W.μK) := by
    refine Integrable.mono' ((hki.norm.mul_prod (integrable_const (|Mc| * C) (μ := W.μK))))
      hΦm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Φ, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hVb _ _) (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)
    rw [← norm_mul]; exact (hc _).trans (le_abs_self _)
  have hin : ∀ t, F t = ∫ g, Φ (t, g) ∂W.μK := by
    intro t
    simp only [F, Φ, G]
    rw [mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [TowerWithFamilies.NormalizedExponentialFunction, D]
    rw [← lf, ← lf, ← lf, linearForm_add_of_finite_support W i hΘ (hsf _), pr_add_left₃ hΘ (hsf _), pr_add_right₂ hΘ, pr_add_right₂ (hsf _),
      pr_comm₃ hM hB Θ (sh b (ln σ t))]
    have key : ∀ k p' f' x y z : ℂ, x + p' = y + z →
        k * (exp p' * (f' * exp x)) = k * (f' * exp y * exp z) := fun k p' f' x y z h => by
      rw [mul_assoc f', mul_left_comm (exp p'), ← Complex.exp_add, ← Complex.exp_add, add_comm p', h]
    apply key
    ring
  refine ⟨(hΦi.integral_prod_left).congr (Eventually.of_forall fun t => (hin t).symm), ?_⟩
  simp only [hin]
  rw [integral_integral_swap (f := fun t g => Φ (t, g)) hΦi, ← integral_const_mul, G]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [Pi.mul_apply]
  rw [cut_int W i hM hMx hE hC hB hY hσ a T hT g]
  simp only [Φ, ← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [hb]; ring)

end ArtinGaloisProofs.A6Wick
