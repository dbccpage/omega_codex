import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Multiplier
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

lemma sandwich {X : Type} [MeasurableSpace X] (P₀ P₁ : ℕ → Measure X → (X → ℂ) → Prop) (G₀ G₁ : X → ℂ) (a b : ℂ)
    (h0 : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν c, P₀ i ν c → ‖∫ x, G₀ x * c x ∂ν - a‖ ≤ ε)
    (h1 : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν c, P₁ i ν c → ‖∫ x, G₁ x * c x ∂ν - b‖ ≤ ε)
    (hm : ∀ᶠ i in atTop, ∃ ν₀ c₀ ν₁ c₁, P₀ i ν₀ c₀ ∧ P₁ i ν₁ c₁ ∧ ∫ x, G₀ x * c₀ x ∂ν₀ = ∫ x, G₁ x * c₁ x ∂ν₁) :
    a = b := by
  apply eq_of_eps
  intro ε hε
  obtain ⟨i, hi0, hi1, ν₀, c₀, ν₁, c₁, p0, p1, heq⟩ := ((h0 ε hε).and ((h1 ε hε).and hm)).exists
  have e0 := hi0 ν₀ c₀ p0
  have e1 := hi1 ν₁ c₁ p1
  rw [heq] at e0
  calc ‖a - b‖ = ‖(∫ x, G₁ x * c₁ x ∂ν₁ - b) - (∫ x, G₁ x * c₁ x ∂ν₁ - a)‖ := by congr 1; ring
    _ ≤ ‖∫ x, G₁ x * c₁ x ∂ν₁ - b‖ + ‖∫ x, G₁ x * c₁ x ∂ν₁ - a‖ := norm_sub_le _ _
    _ ≤ 2 * ε := by linarith

lemma L2_of_InH {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w : RamanujanSelberg.G k r → ℂ}
    (h : Z.InPoincareClosure Sg w) : Z.L2 Sg w := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end ArtinGaloisProofs.CapelliSmoothing
