import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ZetaContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Pl
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues
def ResExp2 : Prop := ∀ (m k₀ : ℕ) (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' κ A : ℝ) (Ψ : (Fin m → ℂ) → ℂ),
  Function.Injective p → κ' ≤ κ → (∀ b, κ' < (p b).re ∧ (p b).re < κ) →
  (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U) →
  (∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) →
  ∫ t : Fin m → ℝ, Ψ (fun a => (κ : ℂ) + t a * I) / ∏ a, ∏ b, (if E a b then (κ : ℂ) + t a * I - p b else 1) =
    ∑ μ : Fin m → Option (Fin k₀), if (∀ a b, μ a = some b → E a b) then
      (2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
        ∫ t : {a // μ a = none} → ℝ,
          (fun u : Fin m → ℂ => Ψ u / ∏ a, ∏ b, if E a b ∧ μ a ≠ some b then u a - p b else 1)
            (fun a => if h : μ a = none then (κ' : ℂ) + t ⟨a, h⟩ * I else p ((μ a).get (Option.ne_none_iff_isSome.1 h)))
      else 0

def RestrictedResidueExpansionClaim : Prop := ResExp2
def J4 : Prop := MeanTest2 → ContPsi2 → MultivariableMaximumPrinciple → TestPolynomialLengthBound → ResExp2 → TestPolynomialLowRankTerms
def ExpansionOfRestrictedResidue : Prop := ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → MeanTest2 → ResExp2 → ContPsi2 → MultivariableMaximumPrinciple → TermEqMatchedResidues
def YZero3 : Prop := ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → ResExp2 → ContPsi2 → TestPolynomialRankZeroTerm
def JMain : Prop := TestPolynomialLengthBound → TermEqMatchedResidues → TestPolynomialMainTerm
end ArtinGalois.AutomorphicHeckeAnalysis.Pl
