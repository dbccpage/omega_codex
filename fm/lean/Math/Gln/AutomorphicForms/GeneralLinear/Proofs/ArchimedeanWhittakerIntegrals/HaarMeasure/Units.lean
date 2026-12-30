import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open MeasureTheory Set GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitsHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem borel₂ : BorelSpace 𝕜ˣ := by
  constructor
  have h := (Units.isOpenEmbedding_val (R := 𝕜)).isInducing.eq_induced
  rw [h, borel_comap, ← BorelSpace.measurable_eq (α := 𝕜)]
  rfl

theorem me : MeasurableEmbedding (Units.val : 𝕜ˣ → 𝕜) := by
  have := borel₂ (𝕜 := 𝕜)
  exact Units.isOpenEmbedding_val.measurableEmbedding

theorem rng : range (Units.val : 𝕜ˣ → 𝕜) = {0}ᶜ := by
  ext x; constructor
  · rintro ⟨u, rfl⟩; exact u.ne_zero
  · intro h; exact ⟨Units.mk0 x h, rfl⟩

def f (x : 𝕜) : ℝ≥0 := Real.toNNReal (md x)⁻¹
def rho (μ : Measure 𝕜) : Measure 𝕜 := μ.withDensity fun x => (f x : ℝ≥0∞)
def nu (μ : Measure 𝕜) : Measure 𝕜ˣ := (rho μ).comap Units.val

theorem fm (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (f : 𝕜 → ℝ≥0) :=
  hc.measurable.inv.real_toNNReal

theorem rho_map (hc : Continuous (md : 𝕜 → ℝ)) (hm : ∀ x y : 𝕜, md (x * y) = md x * md y)
    (hp : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (μ : Measure 𝕜) (a : 𝕜) (ha : a ≠ 0)
    (hs : μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) : (rho μ).map (a * ·) = rho μ := by
  ext S hS
  have hg : Measurable (a * · : 𝕜 → 𝕜) := measurable_const_mul a
  have hf : Measurable fun x : 𝕜 => (f x : ℝ≥0∞) := (fm hc).coe_nnreal_ennreal
  rw [Measure.map_apply hg hS, rho, withDensity_apply _ (hg hS), withDensity_apply _ hS]
  have h1 := setLIntegral_map (μ := μ) hS hf hg
  rw [hs, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h2 : ∀ x : 𝕜, (f (a * x) : ℝ≥0∞) = ENNReal.ofReal (md a)⁻¹ * f x := by
    intro x
    have h0 : 0 ≤ (md a)⁻¹ := (inv_pos.2 (hp a ha)).le
    simp only [f, hm, mul_inv]
    rw [Real.toNNReal_mul h0, ENNReal.coe_mul]; rfl
  simp only [h2] at h1
  rw [lintegral_const_mul _ hf, smul_eq_mul] at h1
  exact ((ENNReal.mul_right_inj (by simpa using hp a ha) ENNReal.ofReal_ne_top).1 h1).symm

theorem map_nu (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (nu μ).map Units.val = rho μ := by
  rw [nu, me.map_comap, rng]
  apply Measure.restrict_eq_self_of_ae_mem
  apply compl_mem_ae_iff.2
  exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)

def ex (k : 𝕜ˣ → ℂ) (t : 𝕜) : ℂ := if h : t = 0 then 0 else k (Units.mk0 t h)

theorem ex_val (k : 𝕜ˣ → ℂ) : ex k ∘ Units.val = k := by
  funext u; simp [ex]

theorem smul_ex (k : 𝕜ˣ → ℂ) : (fun x : 𝕜 => f x • ex k x) = fun x => ex k x / md x := by
  funext x
  have h0 : 0 ≤ (md x)⁻¹ := by unfold md; positivity
  rw [NNReal.smul_def, f, Real.coe_toNNReal _ h0, Complex.real_smul, div_eq_inv_mul]
  push_cast; rfl

theorem int_iff (hc : Continuous (md : 𝕜 → ℝ)) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (k : 𝕜ˣ → ℂ) :
    IUc μ k ↔ Integrable k (nu μ) := by
  rw [← ex_val k, ← me.integrable_map_iff, map_nu, rho,
    integrable_withDensity_iff_integrable_smul (fm hc), smul_ex, ex_val]
  rfl

theorem int_eq (hc : Continuous (md : 𝕜 → ℝ)) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (k : 𝕜ˣ → ℂ) :
    UnitsIntegral μ k = ∫ t, k t ∂(nu μ) := by
  have h : ∫ t, k t ∂(nu μ) = ∫ t, ex k (Units.val t) ∂(nu μ) := by
    congr 1; exact (ex_val k).symm
  rw [h, ← me.integral_map, map_nu, rho, integral_withDensity_eq_integral_smul (fm hc), smul_ex]
  rfl

theorem haar (hc : Continuous (md : 𝕜 → ℝ)) (hm : ∀ x y : 𝕜, md (x * y) = md x * md y)
    (hp : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (μ : Measure 𝕜) [μ.IsAddHaarMeasure]
    (hs : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ) :
    (nu μ).IsHaarMeasure := by
  have := borel₂ (𝕜 := 𝕜)
  have hf : Measurable fun x : 𝕜 => (f x : ℝ≥0∞) := (fm hc).coe_nnreal_ennreal
  exact
  { lt_top_of_isCompact := by
      intro K hK
      have hK' : IsCompact (Units.val '' K : Set 𝕜) := hK.image Units.continuous_val
      rw [nu, me.comap_apply, rho, withDensity_apply _ hK'.measurableSet]
      apply setLIntegral_lt_top_of_bddAbove hK'.measure_lt_top.ne
      apply hK'.bddAbove_image
      apply continuous_real_toNNReal.comp_continuousOn
      apply hc.continuousOn.inv₀
      rintro _ ⟨u, -, rfl⟩
      exact (hp _ u.ne_zero).ne'
    map_mul_left_eq_self := by
      intro a
      ext s hS
      have hr := congrArg (fun m : Measure 𝕜 => m (Units.val '' s))
        (rho_map hc hm hp μ a.val a.ne_zero (hs _ a.ne_zero))
      rw [Measure.map_apply (measurable_const_mul _) (me.measurableSet_image.2 hS)] at hr
      rw [Measure.map_apply (measurable_const_mul a) hS, nu, me.comap_apply, me.comap_apply, ← hr]
      congr 1
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨a * u, hu, rfl⟩
      · rintro ⟨v, hv, hx⟩
        refine ⟨a⁻¹ * v, by simpa using hv, ?_⟩
        rw [Units.val_mul, hx, ← mul_assoc, ← Units.val_mul]; simp
    open_pos := by
      intro U hU hne
      have hV : IsOpen (Units.val '' U : Set 𝕜) := Units.isOpenEmbedding_val.isOpenMap _ hU
      rw [nu, me.comap_apply, rho, withDensity_apply _ hV.measurableSet]
      apply ne_of_gt
      rw [setLIntegral_pos_iff hf]
      refine lt_of_lt_of_le (hV.measure_pos μ (hne.image _)) (measure_mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, u, hu, rfl⟩
      simp only [Function.mem_support, f, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
      exact inv_pos.2 (hp _ u.ne_zero) }

theorem main : ModulusCharacterKernelRules → St_sc → UnitsIntegralIsHaar := by
  intro h1 h2 𝕜 _ _ _ μ hμ
  obtain ⟨hm, hp, hc, -⟩ := h1 𝕜
  exact ⟨borel₂, nu μ, haar hc hm hp μ (h2 𝕜 μ hμ), fun k => ⟨int_iff hc μ k, int_eq hc μ k⟩⟩

end GeneralLinearForms.Proofs₂.UnitsHaarMeasure
