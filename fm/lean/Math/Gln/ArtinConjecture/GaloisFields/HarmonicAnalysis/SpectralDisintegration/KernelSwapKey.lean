import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.JointSpectralRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [SFinite μ]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}

theorem lintegral_fundamentalDomain_swap [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G μ] (hD : IsFundamentalDomain Γ D μ)
    (f : G × G → ℝ≥0∞) (hf : Measurable f)
    (hinv : ∀ (γ : Γ) (g g' : G), f ((γ : G) * g, (γ : G) * g') = f (g, g')) :
    ∫⁻ g in D, ∫⁻ g', f (g, g') ∂μ ∂μ = ∫⁻ g in D, ∫⁻ g', f (g', g) ∂μ ∂μ := by
  have hm1 : ∀ γ : Γ, Measurable fun p : G × G => f (p.1, (γ : G) * p.2) :=
    fun γ => hf.comp (measurable_fst.prodMk (measurable_snd.const_mul _))
  have hm2 : ∀ γ : Γ, Measurable fun p : G × G => f ((γ⁻¹ : Γ) * p.2, p.1) :=
    fun γ => hf.comp ((measurable_snd.const_mul _).prodMk measurable_fst)
  calc ∫⁻ g in D, ∫⁻ g', f (g, g') ∂μ ∂μ
      = ∫⁻ g in D, ∑' γ : Γ, ∫⁻ g' in D, f (g, (γ : G) * g') ∂μ ∂μ := by
        refine lintegral_congr fun g => ?_
        exact hD.lintegral_eq_tsum'' (fun g' => f (g, g'))
    _ = ∑' γ : Γ, ∫⁻ g in D, ∫⁻ g' in D, f (g, (γ : G) * g') ∂μ ∂μ := by
        refine lintegral_tsum fun γ => ?_
        exact ((hm1 γ).lintegral_prod_right').aemeasurable
    _ = ∑' γ : Γ, ∫⁻ g in D, ∫⁻ g' in D, f ((γ⁻¹ : Γ) * g, g') ∂μ ∂μ := by
        refine tsum_congr fun γ => lintegral_congr fun g => lintegral_congr fun g' => ?_
        rw [← hinv γ ((γ⁻¹ : Γ) * g) g']
        simp
    _ = ∑' γ : Γ, ∫⁻ g' in D, ∫⁻ g in D, f ((γ⁻¹ : Γ) * g, g') ∂μ ∂μ := by
        refine tsum_congr fun γ => ?_
        exact lintegral_lintegral_swap ((hf.comp ((measurable_fst.const_mul _).prodMk measurable_snd)).aemeasurable)
    _ = ∫⁻ g' in D, ∑' γ : Γ, ∫⁻ g in D, f ((γ⁻¹ : Γ) * g, g') ∂μ ∂μ := by
        refine (lintegral_tsum fun γ => ?_).symm
        exact ((hm2 γ).lintegral_prod_right').aemeasurable
    _ = ∫⁻ g' in D, ∫⁻ g, f (g, g') ∂μ ∂μ := by
        refine lintegral_congr fun g' => ?_
        exact (hD.lintegral_eq_tsum' (fun g => f (g, g'))).symm

theorem integral_prod_fundamentalDomain_swap_real [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G μ] (hD : IsFundamentalDomain Γ D μ)
    (φ : G × G → ℝ) (hφ : Measurable φ) (hinv : ∀ (γ : Γ) (g g' : G), φ ((γ : G) * g, (γ : G) * g') = φ (g, g'))
    (hI : Integrable φ ((μ.restrict D).prod μ)) (hI' : Integrable (fun p : G × G => φ (p.2, p.1)) ((μ.restrict D).prod μ)) :
    ∫ p, φ p ∂((μ.restrict D).prod μ) = ∫ p, φ (p.2, p.1) ∂((μ.restrict D).prod μ) := by
  have hsw : Measurable fun p : G × G => φ (p.2, p.1) := hφ.comp measurable_swap
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI',
    lintegral_prod (fun a => ENNReal.ofReal (φ a)) (ENNReal.measurable_ofReal.comp hφ).aemeasurable,
    lintegral_prod (fun a => ENNReal.ofReal (φ (a.2, a.1))) (ENNReal.measurable_ofReal.comp hsw).aemeasurable,
    lintegral_prod (fun a => ENNReal.ofReal (-φ a)) (ENNReal.measurable_ofReal.comp hφ.neg).aemeasurable,
    lintegral_prod (fun a => ENNReal.ofReal (-φ (a.2, a.1))) (ENNReal.measurable_ofReal.comp hsw.neg).aemeasurable,
    lintegral_fundamentalDomain_swap hD (fun p => ENNReal.ofReal (φ p)) (ENNReal.measurable_ofReal.comp hφ) (fun γ g g' => by simp only [hinv]),
    lintegral_fundamentalDomain_swap hD (fun p => ENNReal.ofReal (-φ p)) (ENNReal.measurable_ofReal.comp hφ.neg) (fun γ g g' => by simp only [hinv])]

theorem integral_fundamentalDomain_swap_complex [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G μ] (hD : IsFundamentalDomain Γ D μ)
    (F : G × G → ℂ) (hF : Measurable F) (hinv : ∀ (γ : Γ) (g g' : G), F ((γ : G) * g, (γ : G) * g') = F (g, g'))
    (hfin : ∫⁻ g in D, ∫⁻ g', ‖F (g, g')‖ₑ ∂μ ∂μ < ∞) :
    ∫ g in D, ∫ g', F (g, g') ∂μ ∂μ = ∫ g in D, ∫ g', F (g', g) ∂μ ∂μ := by
  have hsw : Measurable fun p : G × G => F (p.2, p.1) := hF.comp measurable_swap
  have hfin' : ∫⁻ g in D, ∫⁻ g', ‖F (g', g)‖ₑ ∂μ ∂μ < ∞ := by
    rw [← lintegral_fundamentalDomain_swap hD (fun p => ‖F p‖ₑ) hF.enorm (fun γ g g' => by simp only [hinv])]; exact hfin
  have hI : Integrable F ((μ.restrict D).prod μ) :=
    ⟨hF.aestronglyMeasurable, by rw [HasFiniteIntegral, lintegral_prod _ hF.enorm.aemeasurable]; exact hfin⟩
  have hI' : Integrable (fun p : G × G => F (p.2, p.1)) ((μ.restrict D).prod μ) :=
    ⟨hsw.aestronglyMeasurable, by rw [HasFiniteIntegral, lintegral_prod _ hsw.enorm.aemeasurable]; exact hfin'⟩
  rw [← integral_prod _ hI, ← integral_prod (fun p : G × G => F (p.2, p.1)) hI']
  apply Complex.ext
  · have e1 := integral_re hI
    have e2 := integral_re hI'
    simp only [RCLike.re_to_complex] at e1 e2
    rw [← e1, ← e2]
    exact integral_prod_fundamentalDomain_swap_real hD (fun p => (F p).re) (Complex.measurable_re.comp hF) (fun γ g g' => by simp only [hinv])
      hI.re hI'.re
  · have e1 := integral_im hI
    have e2 := integral_im hI'
    simp only [RCLike.im_to_complex] at e1 e2
    rw [← e1, ← e2]
    exact integral_prod_fundamentalDomain_swap_real hD (fun p => (F p).im) (Complex.measurable_im.comp hF) (fun γ g g' => by simp only [hinv])
      hI.im hI'.im

end ArtinGaloisProofs.SpectralDisintegrationKey
