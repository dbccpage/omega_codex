import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Unitarity
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CompletedLFunctionEquation
open ArtinGalois.InducedOftenGood DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂
def CompletedFunctionalEquation : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ κ : ℝ) (qmax : ℕ),
    IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∃ (Q : ℝ) (μ : Multiset ℂ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ) (W : ℂ) (Λ : ℂ → ℂ) (x₀ : ℝ),
      μ ∈ Gs ∧ 1 ≤ Q ∧ Q ^ 2 ≤ κ * Tw.X e ^ (T.d * Module.finrank ℚ k) ∧ J ≤ J₀ ∧
      (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
        ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      (∀ i, qq i ≤ qmax) ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) ∧ MeromorphicOn Λ Set.univ ∧
      (∀ u : ℂ, x₀ < u.re →
        Λ u = ComplexGammaProduct μ u * (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) * TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u) ∧
      ∀ᶠ u in Filter.codiscrete ℂ, Λ u = W * (Q : ℂ) ^ (-(2 * u)) * (starRingEnd ℂ) (Λ (-(starRingEnd ℂ) u))
def CompletedFEOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.AutomorphicAnalyticInputs.RankinSelbergFunctionalEq → ArtinGalois.DualConjugateEpsilonShape.DualConj → ArtinGalois.DualConjugateEpsilonShape.EpsShape →
  ArtinGalois.InducedOftenGood.EntMatchT → CompletedFunctionalEquation
def CodiscreteFEOfCompletedFE : Prop := CompletedFunctionalEquation → ArtinGalois.CodiscreteFunctionalEquation.FEc
def CodiscreteFEOfCompletedInputs : Prop := CompletedFEOfInputs → ArtinGalois.DualConjugateEpsilonShape.CodiscreteFEOfEpsilonShape
end ArtinGalois.CompletedLFunctionEquation
