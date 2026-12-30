import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Density

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil Real

variable {p : ℕ} [Fact p.Prime] {U V ι : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] {f g : U → Qbar}

theorem isMoment_of_eq (h : FiniteJointHeight f) {c : Embedding → ℝ} {F : Embedding → U → ℂ}
    (hc : Integrable c) (hF : AreMixtures p F)
    (he : ∀ᵐ σ : Embedding, ∀ y, σ (f y) = exp (c σ) * F σ y) : IsMoment p f := by
  refine ⟨h, c, {σ | ∀ y, σ (f y) = exp (c σ) * F σ y}, hc, he, ?_⟩
  convert hF.reindex Subtype.val using 3 with σ y
  rw [σ.2 y, exp_neg]
  simp

theorem areMixtures_exp_mul {X : Type} {F : X → U → ℂ} (hF : AreMixtures p F) {c : X → ℝ}
    (hc : ∀ x, c x ≤ 0) : AreMixtures p fun x y => exp (c x) * F x y :=
  (areMixtures_const ⟨1, fun x => by simpa using hc x⟩).mul hF

theorem IsMoment.exists_eq (hf : IsMoment p f) : ∃ (c : Embedding → ℝ) (F : Embedding → U → ℂ),
    Integrable c ∧ AreMixtures p F ∧ ∀ᵐ σ : Embedding, ∀ y, σ (f y) = exp (c σ) * F σ y := by
  classical
  obtain ⟨c, s, hc, hs, hF⟩ := hf.mixtures
  obtain ⟨τ, hτ⟩ := hs.exists
  exact ⟨c, _, hc, hF.reindex fun σ => if h : σ ∈ s then ⟨σ, h⟩ else ⟨τ, hτ⟩,
    hs.mono fun σ h y => by simp [h, exp_neg]⟩

variable (p) in
theorem isMoment_const (c : Qbar) : IsMoment p fun _ : U => c :=
  ⟨.const c, _, .univ, integrable_posLog_norm c, univ_mem, areMixtures_const ⟨1, fun σ => by
    simpa [exp_neg, inv_mul_le_one₀ (exp_pos _)] using le_exp_posLog ‖σ.1 c‖⟩⟩

namespace IsMoment

theorem add (hf : IsMoment p f) (hg : IsMoment p g) : IsMoment p fun y => f y + g y := by
  obtain ⟨c, F, hc, hF, ef⟩ := hf.exists_eq
  obtain ⟨d, G, hd, hG, eg⟩ := hg.exists_eq
  refine isMoment_of_eq (hf.height.add hg.height) (hc.sup hd)
    ((areMixtures_exp_mul hF fun σ => sub_nonpos.2 (le_max_left (c σ) (d σ))).add
      (areMixtures_exp_mul hG fun σ => sub_nonpos.2 (le_max_right (c σ) (d σ)))) ?_
  filter_upwards [ef, eg] with σ ef eg y
  simp [ef, eg, exp_sub]
  field_simp

theorem mul (hf : IsMoment p f) (hg : IsMoment p g) : IsMoment p fun y => f y * g y := by
  obtain ⟨c, F, hc, hF, ef⟩ := hf.exists_eq
  obtain ⟨d, G, hd, hG, eg⟩ := hg.exists_eq
  refine isMoment_of_eq (hf.height.mul hg.height) (hc.add hd) (hF.mul hG) ?_
  filter_upwards [ef, eg] with σ ef eg y
  simp [ef, eg, exp_add]
  ring

theorem sum {s : Finset ι} {f : ι → U → Qbar} (hf : ∀ i ∈ s, IsMoment p (f i)) :
    IsMoment p fun y => ∑ i ∈ s, f i y :=
  Finset.sum_fn s f ▸ Finset.sum_induction f (IsMoment p) (fun _ _ => add) (isMoment_const p 0) hf

theorem prod {s : Finset ι} {f : ι → U → Qbar} (hf : ∀ i ∈ s, IsMoment p (f i)) :
    IsMoment p fun y => ∏ i ∈ s, f i y :=
  Finset.prod_fn s f ▸ Finset.prod_induction f (IsMoment p) (fun _ _ => mul) (isMoment_const p 1) hf

theorem comp (hf : IsMoment p f) (φ : V →ₗ[ℚ_[p]] U) : IsMoment p fun y => f (φ y) :=
  let ⟨c, s, hc, hs, hF⟩ := hf.mixtures
  ⟨hf.height.comp φ, c, s, hc, hs, hF.comp φ⟩

theorem translate (hf : IsMoment p f) (a : U) : IsMoment p fun y => f (y + a) :=
  let ⟨c, s, hc, hs, hF⟩ := hf.mixtures
  ⟨hf.height.comp _, c, s, hc, hs, hF.translate fun _ => a⟩

theorem isFraction (hf : IsMoment p f) : IsFraction p f := .of_isMoment hf

theorem ae_isMixture (hf : IsMoment p f) : ∀ᵐ σ : Embedding, IsMixture p fun y => σ (f y) := by
  obtain ⟨c, F, -, hF, ef⟩ := hf.exists_eq
  filter_upwards [ef] with σ h
  simp only [h]
  exact (areMixtures_const (c := fun _ => exp (c σ)) ⟨_, fun _ => le_rfl⟩).mul (hF.isMixture σ)

theorem periodic (hf : IsMoment p f) : ∀ᶠ a in 𝓝 0, Function.Periodic f a :=
  let ⟨σ, h⟩ := hf.ae_isMixture.exists
  (AreMixtures.periodic h).mono fun _ h y => σ.hom.injective (h () y)

variable [FiniteDimensional ℚ_[p] U]

theorem ae_isAlmostNil (hf : IsMoment p f) : ∀ᵐ σ : Embedding, IsAlmostNil p fun y => σ (f y) :=
  hf.ae_isMixture.mono fun _ h => AreMixtures.isAlmostNil h ()

theorem exists_sum_supNorm_le (hf : IsMoment p f) : ∃ c : Embedding → ℝ, Integrable c ∧
    ∀ᵐ σ : Embedding, ∀ s : Finset (Curvature p U),
      ∑ ω ∈ s, Nil.supNorm (component ω fun y => σ (f y)) ≤ Real.exp (c σ) := by
  obtain ⟨c, F, hc, hF, ef⟩ := hf.exists_eq
  obtain ⟨C, hC⟩ := hF.sum_supNorm_le
  refine ⟨fun σ => c σ + log C, hc.add (integrable_const _), ef.mono fun σ h s => ?_⟩
  simp only [h, component_mul (isNilsequence_const _) (hF.isAlmostNil σ), sub_zero, Nil.supNorm,
    norm_mul, Complex.norm_of_nonneg (exp_nonneg _), ← mul_iSup_of_nonneg (exp_nonneg _),
    ← Finset.mul_sum, exp_add]
  exact mul_le_mul_of_nonneg_left ((hC σ s).trans (le_exp_log C)) (exp_nonneg _)

theorem isMixtureSupport (hf : IsMoment p f) : IsMixtureSupport p {y | f y ≠ 0} := by
  obtain ⟨c, F, hc, hF, ef⟩ := hf.exists_eq
  obtain ⟨H, hH⟩ := hf.height.exists_height_le
  have hG := hF.mul hF.star
  simp only [Complex.mul_conj', ← Complex.ofReal_pow] at hG
  obtain ⟨C, hC⟩ := hG.bounded
  have he (y : U) : ∀ᵐ σ : Embedding, (‖σ (f y)‖ / exp (c σ)) ^ 2 = ‖F σ y‖ ^ 2 :=
    ef.mono fun σ h => by simp [h]
  have hi (y : U) : Integrable fun σ => ‖F σ y‖ ^ 2 := by
    have := hc.aemeasurable
    exact .of_bound (AEMeasurable.congr (by fun_prop) (he y)).aestronglyMeasurable C
      (.of_forall fun σ => by simpa using hC σ y)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * ((∫ σ, c σ) + H) := ⟨_, rfl⟩
  refine ⟨_, hG.integral volume fun y => (hi y).ofReal.1, ⟨exp (-K), exp_pos _, fun y hy => ?_⟩,
    fun y hy => ?_⟩ <;> rw [integral_complex_ofReal]
  swap
  · simp [← integral_congr_ae (he y), not_not.1 hy]
  have hg := (hc.fun_add (integrable_posLog_norm (f y)⁻¹)).const_mul 2
  calc exp (-K) ≤ ∫ σ : Embedding, exp (-K) * (1 + K - 2 * (c σ + log⁺ ‖σ (f y)⁻¹‖)) := by
        rw [integral_const_mul, integral_sub (integrable_const _) hg, integral_const_mul,
          integral_add hc (integrable_posLog_norm _), le_mul_iff_one_le_right (exp_pos _),
          integral_const, probReal_univ, one_smul]
        linarith [integral_posLog_norm_le (f y)⁻¹, height_inv (f y), hH y]
    _ ≤ ∫ σ, ‖F σ y‖ ^ 2 := by
        refine integral_mono_ae (((integrable_const _).sub hg).const_mul _) (hi y) ?_
        filter_upwards [he y] with σ h
        have h0 : 0 < ‖σ (f y)‖ := by simpa using hy
        have h1 : -log ‖σ (f y)‖ ≤ log⁺ ‖σ (f y)⁻¹‖ := by simp [posLog]
        rw [← h, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_log h0, ← exp_sub, sq, ← exp_add,
          ← exp_add]
        exact le_trans (by linarith) (add_one_le_exp _)
    _ ≤ _ := by simpa using le_abs_self _

theorem eq_zero_or_ne_zero (hf : IsMoment p f) :
    (∀ᶠ y in conull U, f y = 0) ∨ ∀ᶠ y in conull U, f y ≠ 0 :=
  hf.isMixtureSupport.conull_or_null.symm.imp_left fun h => mem_of_superset h fun _ => not_not.1

theorem ae_meanLE (hf : IsMoment p f) (h0 : ∀ᶠ y in conull U, f y ≠ 0) :
    ∀ᵐ σ : Embedding, ∀ δ > 0, ∃ ε > 0, MeanLE (fun y => if ε ≤ ‖σ (f y)‖ then 0 else 1) δ := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨H, hH⟩ := hf.height.exists_height_le
  let φ (t : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (2 - 2 * (‖z‖ / exp (-t))))
  have hφ (t : ℝ) : Continuous (φ t) := by fun_prop
  have hb (t z) : φ t z ∈ Set.Icc 0 1 := by simp [φ]
  refine (ae_exists_meanLE (μ := volume) (G := fun t (σ : Embedding) y => φ t (σ (f y)))
    (fun t y => (hφ t).measurable.comp (Embedding.measurable_apply _)) (fun _ _ _ => hb _ _)
    (fun t σ => uniformContinuous_of_periodic (hf.periodic.mono fun _ h => h.comp fun a => φ t (σ a)))
    (hf.ae_isAlmostNil.mono fun σ h t =>
      ⟨_, (h.map (Complex.continuous_ofReal.comp (hφ t))).hasMean.map Complex.reCLM⟩)
    fun ε hε => ?_).mono fun σ h δ hδ => ?_
  · obtain ⟨t, ht, ht0⟩ := (((tendsto_id.atTop_mul_const hε).eventually_ge_atTop H).and
      (eventually_gt_atTop 0)).exists
    refine ⟨t, h0.mono fun y hy => le_trans ?_ <|
      le_of_mul_le_mul_left ((mul_measure_le_height hy t).trans ((hH y).trans ht)) ht0⟩
    have hm : MeasurableSet {σ : Embedding | ‖σ (f y)‖ ≤ exp (-t)} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [← integral_indicator_one hm]
    refine integral_mono_of_nonneg (.of_forall fun _ => (hb _ _).1)
      ((integrable_const 1).indicator hm) (.of_forall <| Set.le_indicator (fun _ _ => (hb _ _).2) ?_)
    exact fun σ h => max_le le_rfl <| min_le_of_right_le <| by
      linarith [(one_lt_div (exp_pos (-t))).2 (not_le.1 h)]
  · obtain ⟨t, ht⟩ := h δ hδ
    refine ⟨1 / 2 * exp (-t), by positivity, ht.mono fun y => ?_⟩
    split_ifs with h
    · exact (hb _ _).1
    exact le_max_of_le_right <| le_min le_rfl <| by
      linarith [(div_lt_iff₀ (exp_pos (-t))).2 (not_le.1 h)]

end IsMoment

end MainClauses.AnabelianReciprocity.Forms.Theta
