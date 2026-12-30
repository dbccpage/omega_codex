import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.RealMomentProblemKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

theorem kjMom : MomentsDetermineMeasure := by
  intro X _ P _ ρ _ d G₀ R hd hd1 hG₀ hG₀R hPR hmom f hf
  obtain ⟨hreal, hkey⟩ := kjMom_real P ρ d G₀ R hd hd1 hG₀ hG₀R hPR hmom
  set g1 : X → ℝ := fun x => max (d x).re 0
  set g2 : X → ℝ := fun x => max (-(d x).re) 0
  set g3 : X → ℝ := fun x => max (d x).im 0
  set g4 : X → ℝ := fun x => max (-(d x).im) 0
  have hre : Measurable fun x => (d x).re := Complex.measurable_re.comp hd
  have him : Measurable fun x => (d x).im := Complex.measurable_im.comp hd
  have m1 : Measurable g1 := hre.max measurable_const
  have m2 : Measurable g2 := hre.neg.max measurable_const
  have m3 : Measurable g3 := him.max measurable_const
  have m4 : Measurable g4 := him.neg.max measurable_const
  have hre1 : ∀ x, |(d x).re| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (hd1 x)
  have him1 : ∀ x, |(d x).im| ≤ 1 := fun x => (Complex.abs_im_le_norm _).trans (hd1 x)
  have b1 : ∀ x, |g1 x| ≤ 1 := fun x => by
    simp only [g1]; rw [abs_le]; constructor <;> [linarith [le_max_right (d x).re 0]; exact max_le (abs_le.1 (hre1 x)).2 zero_le_one]
  have b2 : ∀ x, |g2 x| ≤ 1 := fun x => by
    simp only [g2]; rw [abs_le]; constructor <;> [linarith [le_max_right (-(d x).re) 0]; exact max_le (by linarith [(abs_le.1 (hre1 x)).1]) zero_le_one]
  have b3 : ∀ x, |g3 x| ≤ 1 := fun x => by
    simp only [g3]; rw [abs_le]; constructor <;> [linarith [le_max_right (d x).im 0]; exact max_le (abs_le.1 (him1 x)).2 zero_le_one]
  have b4 : ∀ x, |g4 x| ≤ 1 := fun x => by
    simp only [g4]; rw [abs_le]; constructor <;> [linarith [le_max_right (-(d x).im) 0]; exact max_le (by linarith [(abs_le.1 (him1 x)).1]) zero_le_one]
  have p1 : ∀ x, 0 ≤ g1 x := fun x => le_max_right _ _
  have p2 : ∀ x, 0 ≤ g2 x := fun x => le_max_right _ _
  have p3 : ∀ x, 0 ≤ g3 x := fun x => le_max_right _ _
  have p4 : ∀ x, 0 ≤ g4 x := fun x => le_max_right _ _
  haveI := isFiniteMeasure_dm ρ m1 b1 G₀
  haveI := isFiniteMeasure_dm ρ m2 b2 G₀
  haveI := isFiniteMeasure_dm ρ m3 b3 G₀
  haveI := isFiniteMeasure_dm ρ m4 b4 G₀
  set P' : Measure ℝ := P.map Complex.re
  haveI : IsFiniteMeasure P' := Measure.isFiniteMeasure_map _ _
  have hdec : ∀ x, d x = ((g1 x - g2 x : ℝ) : ℂ) + I * ((g3 x - g4 x : ℝ) : ℂ) := by
    intro x
    simp only [g1, g2, g3, g4, max_zero_sub_max_neg_zero_eq_self]
    exact (Complex.re_add_im (d x)).symm.trans (by ring)
  have hsplit : ∀ φ : ℝ → ℂ, Measurable φ → (∃ C, ∀ t, ‖φ t‖ ≤ C) →
      ∫ x, φ (G₀ x) * d x ∂ρ = (∫ t, φ t ∂(dm ρ g1 G₀) - ∫ t, φ t ∂(dm ρ g2 G₀)) +
        I * (∫ t, φ t ∂(dm ρ g3 G₀) - ∫ t, φ t ∂(dm ρ g4 G₀)) := by
    intro φ hφ ⟨C, hC⟩
    have hint : ∀ g : X → ℝ, Measurable g → (∀ x, |g x| ≤ 1) → Integrable (fun x => g x • φ (G₀ x)) ρ := by
      intro g hg hb
      refine Integrable.of_bound ((hg.smul (hφ.comp hG₀))).aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      calc |g x| * ‖φ (G₀ x)‖ ≤ 1 * C := mul_le_mul (hb x) (hC _) (norm_nonneg _) zero_le_one
        _ = C := one_mul _
    rw [integral_dm ρ m1 p1 hG₀ hφ.stronglyMeasurable, integral_dm ρ m2 p2 hG₀ hφ.stronglyMeasurable,
      integral_dm ρ m3 p3 hG₀ hφ.stronglyMeasurable, integral_dm ρ m4 p4 hG₀ hφ.stronglyMeasurable,
      ← integral_sub (hint g1 m1 b1) (hint g2 m2 b2), ← integral_sub (hint g3 m3 b3) (hint g4 m4 b4),
      ← integral_const_mul, ← integral_add (f := fun x => g1 x • φ (G₀ x) - g2 x • φ (G₀ x))
        (g := fun x => I * (g3 x • φ (G₀ x) - g4 x • φ (G₀ x))) ((hint g1 m1 b1).sub (hint g2 m2 b2))
        (((hint g3 m3 b3).sub (hint g4 m4 b4)).const_mul I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show φ (G₀ x) * d x = g1 x • φ (G₀ x) - g2 x • φ (G₀ x) + I * (g3 x • φ (G₀ x) - g4 x • φ (G₀ x))
    rw [hdec x]
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring
  have hbc : ∀ h : BoundedContinuousFunction ℝ ℝ, ∫ t, h t ∂P' + ∫ t, h t ∂(dm ρ g2 G₀) = ∫ t, h t ∂(dm ρ g1 G₀) ∧
      ∫ t, h t ∂(dm ρ g3 G₀) = ∫ t, h t ∂(dm ρ g4 G₀) := by
    intro h
    have e := hkey h
    have e2 := hsplit (fun t => (h t : ℂ)) (Complex.measurable_ofReal.comp h.continuous.measurable)
      ⟨‖h‖, fun t => by rw [Complex.norm_real]; exact h.norm_coe_le_norm t⟩
    rw [e2] at e
    simp only [integral_complex_ofReal] at e
    have eP : ∫ t, h t ∂P' = ∫ z, h z.re ∂P :=
      integral_map Complex.measurable_re.aemeasurable h.continuous.measurable.aestronglyMeasurable
    have ere := congrArg Complex.re e
    have eim := congrArg Complex.im e
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at ere eim
    constructor
    · rw [eP]; linarith
    · linarith
  have hP1 : P' + dm ρ g2 G₀ = dm ρ g1 G₀ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [integral_add_measure (h.integrable _) (h.integrable _)]
    exact (hbc h).1
  have hP34 : dm ρ g3 G₀ = dm ρ g4 G₀ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => (hbc h).2
  set φ : ℝ → ℂ := fun t => f (t : ℂ)
  obtain ⟨hfm, C, hC⟩ := hf
  have hφ : Measurable φ := hfm.comp Complex.measurable_ofReal
  have hφb : ∀ t, ‖φ t‖ ≤ C := fun t => hC _
  have hφi : ∀ (μ' : Measure ℝ) [IsFiniteMeasure μ'], Integrable φ μ' := fun μ' _ =>
    Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hφb)
  have eL : ∫ z, f z ∂P = ∫ t, φ t ∂P' := by
    rw [integral_map Complex.measurable_re.aemeasurable hφ.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hreal] with z hz
    simp only [φ]
    conv_lhs => rw [hz]
  have eR := hsplit φ hφ ⟨C, hφb⟩
  have e1 : ∫ t, φ t ∂(dm ρ g1 G₀) = ∫ t, φ t ∂P' + ∫ t, φ t ∂(dm ρ g2 G₀) := by
    rw [← hP1, integral_add_measure (hφi _) (hφi _)]
  rw [eL, show (fun x => f (G₀ x) * d x) = fun x => φ (G₀ x) * d x from rfl, eR, e1, hP34]
  ring

end ArtinGaloisProofs.SpectralDisintegrationKey
