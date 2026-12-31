import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanProductFormula
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L6
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers
def LocalMeanContinuationBound : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → SatakeBoundAndDual → PlAx → CompactGroupMomentBounds → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (n₀ : ℕ) (K₁ : ℝ), ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ i (m m' : ℕ) (π : Fin m → (base T).Form) (ρ : Fin m' → (base T).Form),
    ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    ∃ h : (base T).V → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ,
      (∀ v, DifferentiableOn ℂ (h v) (Uset (th R) m m') ∧
        ∀ z, Reg (th R) 0 z → h v z = LocalFactorMean (W0 T Tw n gc) i v (dz (W0 T Tw n gc) π ρ z)) ∧
      ∀ v σ z, 0 ≤ σ → Reg (th R) σ z → ‖h v z - 1‖ ≤ K₁ * ((base T).q v : ℝ) ^ (-2 - σ)

def LocalMeanFormulaPair : Prop := LocalMeanContinuationBound ∧ LocalMeanContinuation₂
def GroupMomentMeanOfLocalFactors : Prop := MeanFactorsOverPlaces → LocalMeanContinuationBound → PProd → ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentMeanOfWeylIntegration
end ArtinGalois.AutomorphicHeckeAnalysis.L6
