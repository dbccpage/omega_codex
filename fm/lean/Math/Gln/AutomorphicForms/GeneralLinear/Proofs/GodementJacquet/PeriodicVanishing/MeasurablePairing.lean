import Mathlib

open MeasureTheory Complex BoundedContinuousFunction

namespace GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing

theorem integral_mul_comp_eq_zero_of_measurable_bounded {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [HasOuterApproxClosed Y] [BorelSpace Y] (ρ : Measure X) (q : X → Y) (hq : Measurable q)
    (u : X → ℝ) (hum : Measurable u) (hu : Integrable u ρ)
    (h : ∀ f : Y →ᵇ ℝ, ∫ x, u x * f (q x) ∂ρ = 0)
    (ψ : Y → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ y, |ψ y| ≤ C) :
    ∫ x, u x * ψ (q x) ∂ρ = 0 := by
  have : IsFiniteMeasure (ρ.withDensity fun x => ((u x).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal hu.2
  have : IsFiniteMeasure (ρ.withDensity fun x => ((-u x).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal hu.neg.2
  have key : ∀ g : Y → ℝ, Measurable g → (∃ D, ∀ y, |g y| ≤ D) →
      ∫ x, u x * g (q x) ∂ρ = ∫ y, g y ∂(Measure.map q (ρ.withDensity fun x => ((u x).toNNReal : ENNReal)))
        - ∫ y, g y ∂(Measure.map q (ρ.withDensity fun x => ((-u x).toNNReal : ENNReal))) := by
    intro g hg hD
    obtain ⟨D, hD⟩ := hD
    rw [integral_map hq.aemeasurable hg.aestronglyMeasurable,
      integral_map hq.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul (f := fun x => (u x).toNNReal) hum.real_toNNReal,
      integral_withDensity_eq_integral_smul (f := fun x => (-u x).toNNReal) hum.neg.real_toNNReal]
    have hgq : AEStronglyMeasurable (fun x => g (q x)) ρ := (hg.comp hq).aestronglyMeasurable
    have hb : ∀ᵐ x ∂ρ, ‖g (q x)‖ ≤ D := Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hD _
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
    rw [← integral_sub (hu.pos_part.mul_bdd hgq hb) (hu.neg_part.mul_bdd hgq hb)]
    congr 1; ext x
    rw [← sub_mul, max_zero_sub_eq_self]
  have heq : Measure.map q (ρ.withDensity fun x => ((u x).toNNReal : ENNReal))
      = Measure.map q (ρ.withDensity fun x => ((-u x).toNNReal : ENNReal)) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have := key f f.continuous.measurable ⟨‖f‖, fun y => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm y⟩
    rw [h f] at this
    linarith
  rw [key ψ hψ ⟨C, hC⟩, heq, sub_self]

theorem complex_pairing_eq_zero_of_bounded_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [HasOuterApproxClosed Y] [BorelSpace Y] (ρ : Measure X) (q : X → Y) (hq : Measurable q)
    (G : X → ℂ) (hG : Integrable G ρ)
    (h : ∀ f : Y →ᵇ ℝ, ∫ x, G x * (f (q x) : ℂ) ∂ρ = 0)
    (ψ : Y → ℂ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ y, ‖ψ y‖ ≤ C) :
    ∫ x, G x * ψ (q x) ∂ρ = 0 := by
  have hGe : G =ᵐ[ρ] hG.1.mk G := hG.1.ae_eq_mk
  have hm : Measurable (hG.1.mk G) := hG.1.stronglyMeasurable_mk.measurable
  have hi : Integrable (hG.1.mk G) ρ := hG.congr hGe
  have hI : ∀ g : Y → ℂ, Measurable g → ∀ D, (∀ y, ‖g y‖ ≤ D) →
      Integrable (fun x => hG.1.mk G x * g (q x)) ρ := fun g hg D hD =>
    hi.mul_bdd (hg.comp hq).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hD _)
  have e1 : ∀ f : Y →ᵇ ℝ, ∫ x, hG.1.mk G x * (f (q x) : ℂ) ∂ρ = 0 := fun f => by
    rw [← h f]
    apply integral_congr_ae
    filter_upwards [hGe] with x hx
    rw [hx]
  have hIf : ∀ f : Y →ᵇ ℝ, Integrable (fun x => hG.1.mk G x * (f (q x) : ℂ)) ρ := fun f =>
    hI (fun y => (f y : ℂ)) (continuous_ofReal.comp f.continuous).measurable ‖f‖
      (fun y => by rw [norm_real]; exact f.norm_coe_le_norm y)
  have hre : ∀ f : Y →ᵇ ℝ, ∫ x, (hG.1.mk G x).re * f (q x) ∂ρ = 0 := fun f => by
    have h1 := integral_re (hIf f)
    rw [e1 f] at h1
    simpa [Complex.mul_re] using h1
  have him : ∀ f : Y →ᵇ ℝ, ∫ x, (hG.1.mk G x).im * f (q x) ∂ρ = 0 := fun f => by
    have h1 := integral_im (hIf f)
    rw [e1 f] at h1
    simpa [Complex.mul_im] using h1
  have hur : Integrable (fun x => (hG.1.mk G x).re) ρ := hi.re
  have hui : Integrable (fun x => (hG.1.mk G x).im) ρ := hi.im
  have hmr : Measurable (fun x => (hG.1.mk G x).re) := Complex.measurable_re.comp hm
  have hmi : Measurable (fun x => (hG.1.mk G x).im) := Complex.measurable_im.comp hm
  have hψr : Measurable (fun y => (ψ y).re) := Complex.measurable_re.comp hψ
  have hψi : Measurable (fun y => (ψ y).im) := Complex.measurable_im.comp hψ
  have bR : ∀ y, |(ψ y).re| ≤ C := fun y => (Complex.abs_re_le_norm _).trans (hC y)
  have bI : ∀ y, |(ψ y).im| ≤ C := fun y => (Complex.abs_im_le_norm _).trans (hC y)
  have A1 : ∫ x, (hG.1.mk G x).re * (ψ (q x)).re ∂ρ = 0 := integral_mul_comp_eq_zero_of_measurable_bounded ρ q hq _ hmr hur hre _ hψr C bR
  have A2 : ∫ x, (hG.1.mk G x).im * (ψ (q x)).im ∂ρ = 0 := integral_mul_comp_eq_zero_of_measurable_bounded ρ q hq _ hmi hui him _ hψi C bI
  have A3 : ∫ x, (hG.1.mk G x).re * (ψ (q x)).im ∂ρ = 0 := integral_mul_comp_eq_zero_of_measurable_bounded ρ q hq _ hmr hur hre _ hψi C bI
  have A4 : ∫ x, (hG.1.mk G x).im * (ψ (q x)).re ∂ρ = 0 := integral_mul_comp_eq_zero_of_measurable_bounded ρ q hq _ hmi hui him _ hψr C bR
  have ib : ∀ (a : X → ℝ) (b : Y → ℝ), Integrable a ρ → Measurable b → (∀ y, |b y| ≤ C) →
      Integrable (fun x => a x * b (q x)) ρ := fun a b ha hb hbC =>
    ha.mul_bdd (hb.comp hq).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbC _)
  have hI2 : Integrable (fun x => hG.1.mk G x * ψ (q x)) ρ :=
    hi.mul_bdd (hψ.comp hq).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC _)
  have hce : (fun x => G x * ψ (q x)) =ᵐ[ρ] fun x => hG.1.mk G x * ψ (q x) :=
    hGe.mono fun x hx => by simp only [hx]
  rw [integral_congr_ae hce]
  apply Complex.ext
  · have h2 := integral_re hI2
    simp only [RCLike.re_to_complex] at h2
    rw [← h2, Complex.zero_re]
    simp only [Complex.mul_re]
    rw [integral_sub (ib _ _ hur hψr bR) (ib _ _ hui hψi bI), A1, A2, sub_zero]
  · have h2 := integral_im hI2
    simp only [RCLike.im_to_complex] at h2
    rw [← h2, Complex.zero_im]
    simp only [Complex.mul_im]
    rw [integral_add (ib _ _ hur hψi bI) (ib _ _ hui hψr bR), A3, A4, add_zero]

end GeneralLinearForms.GodementJacquet.PeriodicFourierVanishing
