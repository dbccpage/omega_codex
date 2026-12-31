import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma sobolevBound_mono {Z : Fix k r} {j j' : ℕ} {B B' : ℝ} {w : RamanujanSelberg.G k r → ℂ} (h : Z.Sob j B w) (hj : j' ≤ j) (hB : B ≤ B') :
    Z.Sob j' B' w := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := h l (hl.trans hj)
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal hB), fun hl' => h3 (lt_of_lt_of_le hl' hj)⟩

lemma differentiable_order_of_sobolevBound {Z : Fix k r} {j j' : ℕ} {B : ℝ} {w : RamanujanSelberg.G k r → ℂ} (h : Z.Sob j B w) (hj : j' ≤ j) : HasContinuousRightDerivatives j' w :=
  fun l hl => ⟨(h l (hl.trans hj)).1, fun hl' => (h l (hl.trans hj)).2.2 (lt_of_lt_of_le hl' hj)⟩

lemma Cr_of_Smo {j : ℕ} {f : RamanujanSelberg.G k r → ℂ} (h : IsSmoothAtInfinity₃ f) : HasContinuousRightDerivatives j f := fun l _ => ⟨(h l).1, fun _ => (h l).2⟩

lemma continuous_of_Smo {f : RamanujanSelberg.G k r → ℂ} (h : IsSmoothAtInfinity₃ f) : Continuous f := (h []).1

lemma R_lin (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {α φ₁ φ₂ : RamanujanSelberg.G k r → ℂ} (hα : IsAdelicTestFunction₂ Sg α) (h1 : Continuous φ₁)
    (h2 : Continuous φ₂) (c : ℂ) : Z.R α (φ₁ - c • φ₂) = Z.R α φ₁ - c • Z.R α φ₂ := by
  funext g
  haveI := Z.h
  have hc : Continuous α := continuous_of_Smo hα.1
  have hs : HasCompactSupport α := hα.2.2.1
  have i1 : Integrable (fun h => α h * φ₁ (g * h)) Z.μ :=
    (hc.mul (h1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hs.mul_right
  have i2 : Integrable (fun h => α h * φ₂ (g * h)) Z.μ :=
    (hc.mul (h2.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hs.mul_right
  simp only [Fix.R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul c)]
  congr 1; funext h; ring

lemma eq_of_eps {a b : ℂ} (h : ∀ ε > (0 : ℝ), ‖a - b‖ ≤ 2 * ε) : a = b := by
  by_contra hne
  have hp : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := h (‖a - b‖ / 4) (by positivity)
  linarith

end ArtinGaloisProofs.CapelliSmoothing
