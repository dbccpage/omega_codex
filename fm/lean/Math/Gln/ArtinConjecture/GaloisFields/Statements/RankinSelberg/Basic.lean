import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OddPrimeRank
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.InducedOftenGood
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂

def Lam (Q : ℝ) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (G : ℂ → ℂ) (u : ℂ) : ℂ :=
  (Q : ℂ) ^ u * ComplexGammaProduct μ u * (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) * G u

def FEs (Q : ℝ) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (G : ℂ → ℂ) (ω : ℂ) : Prop :=
  ∀ u : ℂ, u.re ≤ 0 → G u = ω * (starRingEnd ℂ) (Lam Q μ α qq G (-(starRingEnd ℂ) u)) *
    (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))) * (Q : ℂ) ^ (-u) * (ComplexGammaProduct μ u)⁻¹

def IsAllowedGammaShifts (Gs : Finset (Multiset ℂ)) (N C₀ : ℕ) : Prop :=
  ∀ μ ∈ Gs, (∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) ∧ 2 * μ.card ≤ N * C₀

def IsMemberWithWeakBaseChange {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (Tw : Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) : Prop :=
  t ∈ Tw.Floor e ∧ WeakBCDat (hS.le1.trans hS.le2) t ∧
    ∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t

def Ent : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u

def EulerProductBound : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ A₁ : ℝ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ G : ℂ → ℂ, Differentiable ℂ G →
    (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u) →
    (∀ u : ℂ, 1 ≤ u.re → ‖G u‖ ≤ A₁) ∧
    ∀ a b : ℝ, ∃ (C : ℝ) (n : ℕ), ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖G u‖ ≤ C * (1 + |u.im|) ^ n

def RankinSelbergCompletedFunctionalEq : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ κ : ℝ) (qmax : ℕ),
    IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
    ∀ G : ℂ → ℂ, Differentiable ℂ G → (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t u) →
    ∃ (Q : ℝ) (μ : Multiset ℂ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ) (ω : ℂ),
      μ ∈ Gs ∧ 1 ≤ Q ∧ Q ^ 2 ≤ κ * Tw.X e ^ (T.d * Module.finrank ℚ k) ∧ J ≤ J₀ ∧
      (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
        ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ T.Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      (∀ i, qq i ≤ qmax) ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) ∧ ‖ω‖ = 1 ∧ FEs Q μ α qq G ω

def EntirenessOfAnalyticInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → Ent
def EulerProductBoundOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → EulerProductBound
def FunctionalEquationOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → RankinSelbergCompletedFunctionalEq
def OftenGoodOfEntireBoundedFE : Prop := EntirenessOfAnalyticInputs → EulerProductBoundOfInputs → FunctionalEquationOfInputs → ArtinGalois.SolubleReductionOddPrimeRank.SolubleReductionOfOddPrimeRank
end ArtinGalois.InducedOftenGood
