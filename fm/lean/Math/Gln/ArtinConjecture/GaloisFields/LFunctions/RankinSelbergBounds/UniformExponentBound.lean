import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Statement
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places

def ContinuationOfExponentBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ContinuationAndSummability
def LogDerivLemmaFirstPart : Prop := ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ E : ℝ, ∃ T₀, ∀ T' ≥ T₀, ∀ π π₁ π₂ z₁ z₂, (∀ ρ ∈ [π, π₁, π₂], (base T).rank ρ ≤ c.R ∧ (base T).cond ρ ≤ T' ^ E) →
      (∀ z ∈ [z₁, z₂], |z.im| ≤ T' ^ E ∧ -Real.log T' ^ (-2 : ℝ) ≤ z.re) → W.DD π π₁ z₁ = 0 → W.DD π π₂ z₂ = 0 →
      π₁ = π₂ ∧ z₁ = z₂ ∧ deriv (W.DD π π₁) z₁ ≠ 0
def LogDerivLemmaSecondPart : Prop := ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ E ε : ℝ, 0 < ε → ∃ T₀, ∀ T' ≥ T₀, ∀ π π', (∀ ρ ∈ [π, π'], (base T).rank ρ ≤ c.R ∧ (base T).cond ρ ≤ T' ^ E) →
      ∀ z : ℂ, |z.re| ≤ Real.log T' ^ (-3 : ℝ) → |z.im| ≤ T' ^ E → ∀ m : ℝ,
      ((∃ z₀ : ℂ, |z₀.im| ≤ T' ^ E + 1 ∧ -Real.log T' ^ (-2 : ℝ) ≤ z₀.re ∧ W.DD π π' z₀ = 0 ∧ m = min 1 ‖z - z₀‖) ∨
        (m = 1 ∧ ∀ z₀ : ℂ, |z₀.im| ≤ T' ^ E + 1 → -Real.log T' ^ (-2 : ℝ) ≤ z₀.re → W.DD π π' z₀ ≠ 0)) →
      T' ^ (-ε) * m ≤ ‖W.DD π π' z‖ ∧ ‖W.DD π π' z‖ ≤ T' ^ ε * m
def BrumleyBoundImaginaryAxis : Prop := ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∃ K > (0 : ℝ), ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ t : ℝ,
      K * ((base T).cond π * (base T).cond π' * (1 + |t|)) ^ (-c.C) ≤ ‖W.DD π π' (t * I)‖
def RankinSelbergAssemblyExponent : Prop := RankAndCountingBounds → ContinuationOfExponentBound → RankinSelbergGrowthBounds → MajorantBound → LogDerivLemmaFirstPart → LogDerivLemmaSecondPart → BrumleyBoundImaginaryAxis → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat →
  ArtinGalois.PW.A4true
end ArtinGalois.PW
