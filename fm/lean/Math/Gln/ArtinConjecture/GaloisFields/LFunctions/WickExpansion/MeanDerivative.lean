import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.CoefficientLength
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Wick
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.A6Poly

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

abbrev Fin' (a : B.P → ℂ) : Prop := (Function.support a).Finite

def lf (a : B.P → ℂ) (g : W.K) : ℂ := ∑' p, a p * W.x i p g

def G (F : W.K → ℂ) (Θ : B.P → ℂ) : ℂ := ∫ g, F g * W.NormalizedExponentialFunction i Θ g ∂W.μK

lemma summable_mul_of_finite_support {a : B.P → ℂ} (ha : Fin' a) (b : B.P → ℂ) : Summable fun p => a p * b p :=
  summable_of_ne_finset_zero (s := ha.toFinset) fun p hp => by
    rw [show a p = 0 by simpa using hp, zero_mul]

lemma fin_add {a b : B.P → ℂ} (ha : Fin' a) (hb : Fin' b) : Fin' (a + b) :=
  (ha.union hb).subset (Function.support_add a b)

lemma fin_smul (s : ℂ) {a : B.P → ℂ} (ha : Fin' a) : Fin' (s • a) :=
  ha.subset (Function.support_const_smul_subset s a)

lemma linearForm_add_of_finite_support {a b : B.P → ℂ} (ha : Fin' a) (hb : Fin' b) (g : W.K) :
    lf W i (a + b) g = lf W i a g + lf W i b g := by
  simp only [lf, Pi.add_apply, add_mul]
  exact (summable_mul_of_finite_support ha _).tsum_add (summable_mul_of_finite_support hb _)

lemma linearForm_smul_data (s : ℂ) (a : B.P → ℂ) (g : W.K) : lf W i (s • a) g = s * lf W i a g := by
  simp only [lf, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma pr_add_left₃ {a b : B.P → ℂ} (ha : Fin' a) (hb : Fin' b) (c : B.P → ℂ) :
    pr (a + b) c = pr a c + pr b c := by
  simp only [pr, Pi.add_apply, add_mul]
  exact (summable_mul_of_finite_support ha _).tsum_add (summable_mul_of_finite_support hb _)

lemma pr_add_right₂ {a : B.P → ℂ} (ha : Fin' a) (b c : B.P → ℂ) :
    pr a (b + c) = pr a b + pr a c := by
  simp only [pr, Pi.add_apply, mul_add]
  exact (summable_mul_of_finite_support ha _).tsum_add (summable_mul_of_finite_support ha _)

lemma pr_smul_left₃ (s : ℂ) (a b : B.P → ℂ) : pr (s • a) b = s * pr a b := by
  simp only [pr, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma pr_smul_right₂ (s : ℂ) (a b : B.P → ℂ) : pr a (s • b) = s * pr a b := by
  rw [pr, pr, ← tsum_mul_left]
  exact tsum_congr fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma pr_comm₃ (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a b : B.P → ℂ) : pr a b = pr b a :=
  (hM B.toPlaces hB).2.2.2.2.2.1 a b

lemma Vf_add_eq_mul_exp (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {a b : B.P → ℂ} (ha : Fin' a) (hb : Fin' b) (g : W.K) :
    W.NormalizedExponentialFunction i (a + b) g = W.NormalizedExponentialFunction i a g * exp (lf W i b g - pr b a - pr b b / 2) := by
  have h := linearForm_add_of_finite_support W i ha hb g
  simp only [TowerWithFamilies.NormalizedExponentialFunction, lf] at *
  rw [← Complex.exp_add, h, pr_add_left₃ ha hb, pr_add_right₂ ha, pr_add_right₂ hb, pr_comm₃ hM hB a b]
  congr 1; ring

lemma lf_eq_sum {a : B.P → ℂ} (ha : Fin' a) :
    lf W i a = ∑ p ∈ ha.toFinset, a p • fun g => W.x i p g := by
  funext g
  rw [Finset.sum_apply, lf, tsum_eq_sum (s := ha.toFinset) fun p hp => by
    rw [show a p = 0 by simpa using hp, zero_mul]]
  rfl

lemma measurable_lf {a : B.P → ℂ} (ha : Fin' a) : Measurable (lf W i a) := by
  rw [lf_eq_sum W i ha]
  simpa [Finset.sum_fn] using Finset.measurable_sum ha.toFinset fun p _ => (meas_x W i p).const_mul (a p)

lemma norm_lf_le {a : B.P → ℂ} (ha : Fin' a) (g : W.K) :
    ‖lf W i a g‖ ≤ (∑' p, ‖a p‖) * (W.N + 1) := by
  have hs : Summable fun p => ‖a p * W.x i p g‖ := summable_of_ne_finset_zero (s := ha.toFinset) fun p hp => by
    rw [show a p = 0 by simpa using hp, zero_mul, norm_zero]
  have ha' : Summable fun p => ‖a p‖ := summable_of_ne_finset_zero (s := ha.toFinset) fun p hp => by
    rw [show a p = 0 by simpa using hp, norm_zero]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_right]
  exact hs.tsum_le_tsum (fun p => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (x_norm W i p g) (norm_nonneg _)) (ha'.mul_right _)

lemma MB_cexp_comp {X : Type} [MeasurableSpace X] {f : X → ℂ} (hf : IsMeasurableBounded f) : IsMeasurableBounded fun x => exp (f x) := by
  obtain ⟨h, M, hM⟩ := hf
  exact ⟨Complex.measurable_exp.comp h, Real.exp M, fun x =>
    (Complex.norm_exp (f x)).le.trans (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hM x)))⟩

lemma MB_lf_of_finite_support {a : B.P → ℂ} (ha : Fin' a) : IsMeasurableBounded (lf W i a) := ⟨measurable_lf W i ha, _, norm_lf_le W i ha⟩

lemma MB_Vf_of_finite_support {a : B.P → ℂ} (ha : Fin' a) : IsMeasurableBounded (W.NormalizedExponentialFunction i a) :=
  MB_cexp_comp ((MB_lf_of_finite_support W i ha).add (IsMeasurableBounded.const (-(pr a a / 2))))

lemma integrable_of_MB {f : W.K → ℂ} [IsFiniteMeasure W.μK] (hf : IsMeasurableBounded f) : Integrable f W.μK := by
  obtain ⟨h, M, hM⟩ := hf
  exact Integrable.of_bound h.aestronglyMeasurable M (Eventually.of_forall hM)

lemma fin_part (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) (a : B.P → ℂ) : Fin' (part 0 t a) :=
  ((hM B.toPlaces hB).2.1 t).1.subset fun p hp => by
    simp only [Function.mem_support, part, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    exact hp.1.2

lemma part_norm (t : ℝ) (a : B.P → ℂ) (p : B.P) : ‖part 0 t a p‖ ≤ ‖a p‖ := by
  simp only [part]; split_ifs
  · rfl
  · simp

lemma part_ev (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (p : B.P) :
    ∀ᶠ t : ℕ in atTop, part 0 (t : ℝ) a p = a p := by
  filter_upwards [eventually_ge_atTop (nm p)] with t ht
  have := ((hM B.toPlaces hB).1 p).2.2.2
  simp only [part]
  exact if_pos ⟨by exact_mod_cast (show 0 < nm p by omega), by exact_mod_cast ht⟩

lemma eventually_pr_part_eq (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {a : B.P → ℂ} (ha : Fin' a) (Θ : B.P → ℂ) :
    ∀ᶠ t : ℕ in atTop, pr a (part 0 (t : ℝ) Θ) = pr a Θ := by
  have h := (ha.toFinset.eventually_all).2 fun p _ => part_ev hM hB Θ (bar p)
  filter_upwards [h] with t ht
  refine tsum_congr fun p => ?_
  by_cases hp : a p = 0
  · simp [hp]
  · rw [ht p (by simpa using hp)]

lemma x_mem (p : B.P) (hp : pl p ∉ W.S) :
    (fun g => W.x i p g) ∈ W.LenK i (nm p) := by
  refine Submodule.subset_span ⟨Finsupp.single p 1, ?_, ?_, ?_⟩
  · intro q hq
    have : q = p := by simpa [Finsupp.support_single] using hq
    rwa [this]
  · simp [len, Finsupp.prod_single_index]
  · funext g; simp [mono, Finsupp.prod_single_index]

lemma one_mem : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

lemma prod_mem (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) :
    ∀ l : List (B.P → ℂ), (∀ a ∈ l, Fin' a ∧ ∀ p, a p ≠ 0 → pl p ∉ W.S) →
      ∃ n : ℝ, 1 ≤ n ∧ (fun g => (l.map fun a => lf W i a g).prod) ∈ W.LenK i n := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨1, le_rfl, one_mem W i⟩
  | cons a l ih =>
    intro h
    obtain ⟨n, hn, hl⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨ha, hS⟩ := h a List.mem_cons_self
    let m : ℝ := 1 + ∑ p ∈ ha.toFinset, (nm p : ℝ)
    have hm : lf W i a ∈ W.LenK i m := by
      rw [lf_eq_sum W i ha]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (compactLengthSpace_monotone W i ?_ (x_mem W i p (hS p (by simpa using hp))))
      have : (nm p : ℝ) ≤ ∑ q ∈ ha.toFinset, (nm q : ℝ) :=
        Finset.single_le_sum (f := fun q : B.P => (nm q : ℝ)) (fun q _ => by positivity) hp
      simp only [m]; linarith
    have h1 : 1 ≤ m := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => by positivity)
    exact ⟨m * n, by nlinarith, mul_mem_compactLengthSpace W hM hB i hm hl⟩

lemma G_deriv (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) [IsFiniteMeasure W.μK] {F : W.K → ℂ} (hF : IsMeasurableBounded F)
    {Θ a : B.P → ℂ} (hΘ : Fin' Θ) (ha : Fin' a) :
    Differentiable ℂ (fun s : ℂ => G W i F (Θ + s • a)) ∧
      G W i (fun g => lf W i a g * F g) Θ = pr a Θ * G W i F Θ + deriv (fun s : ℂ => G W i F (Θ + s • a)) 0 := by
  obtain ⟨hlm, Ml, hl⟩ := MB_lf_of_finite_support W i ha
  obtain ⟨hgm, Mg, hg⟩ := hF.mul (MB_Vf_of_finite_support W i hΘ)
  simp only [Pi.mul_apply] at hg
  let φ : ℂ → W.K → ℂ := fun s g => F g * W.NormalizedExponentialFunction i Θ g * exp (s * lf W i a g)
  have hφm : ∀ s, Measurable (φ s) := fun s =>
    hgm.mul (Complex.measurable_exp.comp (hlm.const_mul s))
  have hb : ∀ s g, ‖φ s g‖ ≤ |Mg| * Real.exp (‖s‖ * |Ml|) := by
    intro s g
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul ((hg g).trans (le_abs_self _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hl g).trans (le_abs_self _)) (norm_nonneg _)
  have hd : ∀ s₀ : ℂ, HasDerivAt (fun s => ∫ g, φ s g ∂W.μK) (∫ g, φ s₀ g * lf W i a g ∂W.μK) s₀ := by
    intro s₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := φ)
      (F' := fun s g => φ s g * lf W i a g) (bound := fun _ => |Mg| * Real.exp ((‖s₀‖ + 1) * |Ml|) * |Ml|)
      (Metric.ball_mem_nhds s₀ one_pos) (Eventually.of_forall fun s => (hφm s).aestronglyMeasurable)
      (Integrable.of_bound (hφm s₀).aestronglyMeasurable _ (Eventually.of_forall (hb s₀)))
      ((hφm s₀).mul hlm).aestronglyMeasurable (Eventually.of_forall fun g s hs => ?_)
      (integrable_const _) (Eventually.of_forall fun g s _ => ?_)).2
    · rw [norm_mul]
      refine mul_le_mul ((hb s g).trans ?_) ((hl g).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      gcongr
      have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h2 := norm_le_norm_add_norm_sub' s s₀
      linarith
    · have := (((hasDerivAt_id s).mul_const (lf W i a g)).cexp).const_mul (F g * W.NormalizedExponentialFunction i Θ g)
      simpa [φ, mul_assoc] using this
  have he : (fun s : ℂ => G W i F (Θ + s • a)) =
      fun s => exp (-(s * pr a Θ) - s * s * pr a a / 2) * ∫ g, φ s g ∂W.μK := by
    funext s
    rw [G, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [φ]
    rw [Vf_add_eq_mul_exp W i hM hB hΘ (fin_smul s ha), pr_smul_left₃, pr_smul_left₃, pr_smul_right₂, linearForm_smul_data]
    rw [show s * lf W i a g - s * pr a Θ - s * (s * pr a a) / 2 =
      s * lf W i a g + (-(s * pr a Θ) - s * s * pr a a / 2) by ring, Complex.exp_add]
    ring
  rw [he]
  have hh : ∀ s : ℂ, HasDerivAt (fun s : ℂ => exp (-(s * pr a Θ) - s * s * pr a a / 2))
      (exp (-(s * pr a Θ) - s * s * pr a a / 2) * (-pr a Θ - s * pr a a)) s := by
    intro s
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id s).mul_const (pr a Θ)).neg.sub
      ((((hasDerivAt_id s).mul (hasDerivAt_id s)).mul_const (pr a a)).div_const 2)).cexp) ?_
    simp only [id_eq, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring_nf
  refine ⟨fun s => ((hh s).mul (hd s)).differentiableAt, ?_⟩
  have hd0 : deriv (fun s => exp (-(s * pr a Θ) - s * s * pr a a / 2) * ∫ g, φ s g ∂W.μK) 0 = _ :=
    ((hh 0).mul (hd 0)).deriv
  rw [hd0]
  have e0 : ∫ g, φ 0 g ∂W.μK = G W i F Θ := by simp [φ, G]
  have e1 : ∫ g, φ 0 g * lf W i a g ∂W.μK = G W i (fun g => lf W i a g * F g) Θ := by
    simp only [G]
    exact integral_congr_ae (Eventually.of_forall fun g => by simp only [φ, zero_mul, Complex.exp_zero]; ring)
  rw [e0, e1]
  simp

end ArtinGaloisProofs.A6Wick
