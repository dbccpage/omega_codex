import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.SesquilinearForm
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}

def SupportComplementIndicator (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Dat k → ℂ := {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ.indicator fun _ => (1 : ℂ)

theorem BM_Fo (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}) : IsBoundedMeasurable₃ (SupportComplementIndicator Sg r) :=
  ⟨measurable_const.indicator hX.compl, 1, fun x => by
    unfold SupportComplementIndicator; by_cases h : x ∈ {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ <;> simp [h]⟩

theorem norm_complIndicator_le_one (x : Dat k) : ‖SupportComplementIndicator Sg r x‖ ≤ 1 := by
  unfold SupportComplementIndicator; by_cases h : x ∈ {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ <;> simp [h]

theorem star_Fo (x : Dat k) : star (SupportComplementIndicator Sg r x) = SupportComplementIndicator Sg r x := by
  unfold SupportComplementIndicator; by_cases h : x ∈ {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ <;> simp [h]

theorem Bq_Fo_self_eq_measure_compl (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) {ν : Measure (Dat k)} (hsp : Z.IsSphericalSpectralMeasure Sg u ν) :
    SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u = ((ν {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ).toReal : ℂ) := by
  rw [Bq_self_eq_integral hSp2 hr (BM_Fo hX) hu hsp, SupportComplementIndicator, integral_indicator_const _ hX.compl, measureReal_def]
  simp

theorem re_Bq_Fo_self_nonneg (hSp2 : BilinearSpectralMeasure) (hSpectralMeasureExists : SpectralMeasureExists) (hr : 0 < r) (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) : 0 ≤ (SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u).re := by
  obtain ⟨ν, hsp⟩ := hSpectralMeasureExists k r Z hr Sg u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  rw [Bq_Fo_self_eq_measure_compl hSp2 hr hX hu hsp, Complex.ofReal_re]
  exact ENNReal.toReal_nonneg

theorem Bq_Fo_eq_zero_of_self_eq_zero (hSp2 : BilinearSpectralMeasure) (hSpectralMeasureExists : SpectralMeasureExists) (hr : 0 < r) (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') (h0 : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u = 0) :
    SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u' = 0 := by
  have hF := BM_Fo (r := r) hX
  set c := SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u' with hc
  set b := SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u' u' with hb
  have key : ∀ t : ℝ, 0 ≤ -2 * t * (c.re ^ 2 + c.im ^ 2) + b.re := by
    intro t
    set a : ℂ := -(t : ℂ) * (starRingEnd ℂ) c with ha
    have hL := L2_lin Z Sg a hu hu'
    have hQ := re_Bq_Fo_self_nonneg hSp2 hSpectralMeasureExists hr hX hL
    rw [Bq_smul_add_left hSp2 hr hF a hu hu' hL, Bq_eq_star_swap hSp2 hr hF star_Fo hu hL, Bq_eq_star_swap hSp2 hr hF star_Fo hu' hL,
      Bq_smul_add_left hSp2 hr hF a hu hu' hu, Bq_smul_add_left hSp2 hr hF a hu hu' hu', h0, Bq_eq_star_swap hSp2 hr hF star_Fo hu' hu] at hQ
    rw [← hc, ← hb] at hQ
    have e : (a * star (a * 0 + star c) + star (a * c + b)).re = -2 * t * (c.re ^ 2 + c.im ^ 2) + b.re := by
      simp only [ha, star_star, mul_zero, zero_add, Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal,
        Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
      ring
    rw [e] at hQ; exact hQ
  have hn : c.re ^ 2 + c.im ^ 2 = 0 := by
    by_contra hne
    have hp : 0 < c.re ^ 2 + c.im ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have := key ((|b.re| + 1) / (2 * (c.re ^ 2 + c.im ^ 2)))
    have e2 : -2 * ((|b.re| + 1) / (2 * (c.re ^ 2 + c.im ^ 2))) * (c.re ^ 2 + c.im ^ 2) = -(|b.re| + 1) := by
      field_simp
    rw [e2] at this
    have := le_abs_self b.re
    linarith
  apply Complex.ext
  · simp only [Complex.zero_re]; nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  · simp only [Complex.zero_im]; nlinarith [sq_nonneg c.re, sq_nonneg c.im]

end ArtinGaloisProofs.SpectralSesquilinearForm
