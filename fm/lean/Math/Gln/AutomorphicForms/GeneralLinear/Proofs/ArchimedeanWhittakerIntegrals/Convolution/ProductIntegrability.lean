import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜]

def ez (k : 𝕜ˣ → ℂ) (t : 𝕜) : ℂ := if h : t = 0 then 0 else k (Units.mk0 t h)

lemma unitsExtendByZero_zero (k : 𝕜ˣ → ℂ) : ez k 0 = 0 := by simp [ez]
lemma unitsExtendByZero_of_ne_zero (k : 𝕜ˣ → ℂ) {t : 𝕜} (h : t ≠ 0) : ez k t = k (Units.mk0 t h) := by simp [ez, h]
lemma unitsExtendByZero_val (k : 𝕜ˣ → ℂ) (u : 𝕜ˣ) : ez k u.val = k u := by
  rw [unitsExtendByZero_of_ne_zero k u.ne_zero]; congr 1; ext; simp

lemma measurable_unitsExtendByZero [MeasurableSpace 𝕜] [BorelSpace 𝕜] {k : 𝕜ˣ → ℂ} (hk : Continuous k) : Measurable (ez k) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton (0 : 𝕜)) ?_ ?_
  · have : ({0} : Set 𝕜).domRestrict (ez k) = fun _ => 0 := by
      funext x
      have hx : x.1 = 0 := x.2
      show ez k x.1 = 0
      rw [hx]; exact unitsExtendByZero_zero k
    rw [this]; exact measurable_const
  · have : (({0} : Set 𝕜)ᶜ).domRestrict (ez k) = fun x => k (Units.mk0 x.1 x.2) := by
      funext x
      exact unitsExtendByZero_of_ne_zero k x.2
    rw [this]
    refine (hk.comp ?_).measurable
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have : (fun x : (({0} : Set 𝕜)ᶜ : Set 𝕜) => (((Units.mk0 x.1 x.2)⁻¹ : 𝕜ˣ) : 𝕜)) = fun x => (x.1)⁻¹ := by
      funext x; rw [Units.val_inv_eq_inv_val]; rfl
    rw [this]
    exact continuous_subtype_val.inv₀ fun x => x.2

lemma modulus_mul_distrib (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; positivity
lemma modulus_nonneg₆ (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
lemma modulus_inv₃ (x : 𝕜) : md x⁻¹ = (md x)⁻¹ := by simp [md]
lemma modulus_continuous₄ : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

lemma prodInt {X : Type} [MeasurableSpace X] (m : Measure X) [SFinite m] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [SFinite μ]
    (f : X → ℂ) (K E : 𝕜 → ℂ) (D : X → 𝕜) (a : 𝕜) (τ C : ℝ) (ha : a ≠ 0) (hE : Measurable E) (hD : Measurable D)
    (hf : Integrable (fun x => f x * ((md (D x) ^ τ : ℝ) : ℂ)) m) (hf0 : ∀ x, D x = 0 → f x = 0)
    (hK : Integrable (fun t => K t * ((md t ^ (-τ) : ℝ) : ℂ)) μ) (hK0 : K 0 = 0)
    (hEb : ∀ z, z ≠ 0 → ‖E z‖ ≤ C * md z ^ τ) :
    Integrable (fun p : X × 𝕜 => f p.1 * (K p.2 * E (a * D p.1 / p.2))) (m.prod μ) := by
  have hmd : Measurable (md : 𝕜 → ℝ) := modulus_continuous₄.measurable
  have f_m : AEStronglyMeasurable f m := by
    have h1 : AEStronglyMeasurable (fun x => (f x * ((md (D x) ^ τ : ℝ) : ℂ)) * ((md (D x) ^ (-τ) : ℝ) : ℂ)) m :=
      hf.1.mul (Complex.measurable_ofReal.comp ((hmd.comp hD).pow_const _)).aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases h : D x = 0
    · simp [hf0 x h]
    · simp only []
      rw [mul_assoc, ← ofReal_mul, ← Real.rpow_add (md_pos h)]; simp
  have K_m : AEStronglyMeasurable K μ := by
    have h1 : AEStronglyMeasurable (fun t => (K t * ((md t ^ (-τ) : ℝ) : ℂ)) * ((md t ^ τ : ℝ) : ℂ)) μ :=
      hK.1.mul (Complex.measurable_ofReal.comp (hmd.pow_const _)).aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun t => ?_)
    by_cases h : t = 0
    · simp [h, hK0]
    · simp only []
      rw [mul_assoc, ← ofReal_mul, ← Real.rpow_add (md_pos h)]; simp
  have hb := ((hf.mul_prod hK).const_mul ((C * md a ^ τ : ℝ) : ℂ))
  refine hb.mono (f_m.comp_fst.mul (K_m.comp_snd.mul ?_)) (Eventually.of_forall fun p => ?_)
  · refine (hE.comp ?_).aestronglyMeasurable
    exact ((measurable_const.mul (hD.comp measurable_fst)).div measurable_snd)
  · obtain ⟨x, t⟩ := p
    simp only []
    by_cases hx : D x = 0
    · simp [hf0 x hx]
    by_cases ht : t = 0
    · simp [ht, hK0]
    have hz : a * D x / t ≠ 0 := div_ne_zero (mul_ne_zero ha hx) ht
    have h1 := hEb _ hz
    have h2 : md (a * D x / t) ^ τ = md a ^ τ * md (D x) ^ τ * md t ^ (-τ) := by
      rw [div_eq_mul_inv, modulus_mul_distrib, modulus_mul_distrib, modulus_inv₃, Real.mul_rpow (by have := modulus_nonneg₆ a; have := modulus_nonneg₆ (D x); positivity) (by have := modulus_nonneg₆ t; positivity),
        Real.mul_rpow (modulus_nonneg₆ _) (modulus_nonneg₆ _), Real.inv_rpow (modulus_nonneg₆ _), Real.rpow_neg (modulus_nonneg₆ _)]
    rw [h2] at h1
    have p1 : 0 ≤ md (D x) ^ τ := Real.rpow_nonneg (modulus_nonneg₆ _) _
    have p2 : 0 ≤ md t ^ (-τ) := Real.rpow_nonneg (modulus_nonneg₆ _) _
    have p3 : 0 ≤ md a ^ τ := Real.rpow_nonneg (modulus_nonneg₆ _) _
    have hC : ‖((C * md a ^ τ : ℝ) : ℂ)‖ ≥ C * md a ^ τ := by rw [Complex.norm_real]; exact le_abs_self _
    simp only [norm_mul] at hC ⊢
    rw [Complex.norm_real, Complex.norm_real (md (D x) ^ τ), Complex.norm_real (md t ^ (-τ)), Real.norm_of_nonneg p1, Real.norm_of_nonneg p2]
    rw [Complex.norm_real] at hC
    calc ‖f x‖ * (‖K t‖ * ‖E (a * D x / t)‖) ≤ ‖f x‖ * (‖K t‖ * (C * (md a ^ τ * md (D x) ^ τ * md t ^ (-τ)))) := by gcongr
      _ = (C * md a ^ τ) * (‖f x‖ * md (D x) ^ τ * (‖K t‖ * md t ^ (-τ))) := by ring
      _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation
