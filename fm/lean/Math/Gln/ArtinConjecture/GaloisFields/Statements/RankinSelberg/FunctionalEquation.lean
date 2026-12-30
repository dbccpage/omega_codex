import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EulerProduct
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CodiscreteFunctionalEquation
open ArtinGalois.InducedOftenGood DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂
def FEc : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ κ : ℝ) (qmax : ℕ),
    IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ G : ℂ → ℂ, Differentiable ℂ G → (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u) →
    ∃ (Q : ℝ) (μ : Multiset ℂ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ) (ω : ℂ),
      μ ∈ Gs ∧ 1 ≤ Q ∧ Q ^ 2 ≤ κ * Tw.X e ^ (T.d * Module.finrank ℚ k) ∧ J ≤ J₀ ∧
      (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
        ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      (∀ i, qq i ≤ qmax) ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) ∧ ‖ω‖ = 1 ∧
      ∀ᶠ u in Filter.codiscrete ℂ, Lam Q μ α qq G u = ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u))

def CodiscreteFEOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → FEc
def FEOfCodiscreteFE : Prop := CodiscreteFEOfInputs → ArtinGalois.InducedOftenGood.FunctionalEquationOfInputs
end ArtinGalois.CodiscreteFunctionalEquation
