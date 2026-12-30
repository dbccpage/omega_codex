import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart02
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places
def UniformLocalLanglandsBridge : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ∀ R : ℕ, ∀ e > (0 : ℝ),
  ∀ (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), ∃ K₀ : ℝ, ∀ π π' : (base T).Form,
    (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ Q : ℂ → ℂ,
    AnalyticOnNhd ℂ Q {z | -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re} ∧
    (∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → ‖Q z‖ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e ∧
      ‖Q z‖⁻¹ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e) ∧
    ∃ η E, ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r π.out.1 π'.out.1 η ∧
      ArtinGalois.AutomorphicAnalyticInputs.IsFin η (fun s => (s - 1) ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1) E ∧
      ∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re →
        (worldOfWeightMass T Tw n gc D).DD π π' z = Q z * E (1 + z) * (if π = π' then (z + 1)⁻¹ else 1)
def FirstEstimateOfUniformBridge : Prop := UniformLocalLanglandsBridge → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ ε > (0 : ℝ), ∃ K, ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
      ‖W.DD π π' z‖ ≤ K * ((base T).cond π * (base T).cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + ε)
def SecondEstimateOfUniformBridge : Prop := FirstEstimateOfUniformBridge → MajorantBound → SecondEstimateOfMajorant
def UniformBridgeOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AsaiFamilyMasses.L1D → UniformLocalLanglandsBridge
def RankinSelbergAssemblyUniformBridge : Prop := RankStarCountOfInput → ContinuationOfExponentData → FirstEstimateOfUniformBridge → SecondEstimateOfMajorant → MajorantOfRankinSelberg → FirstPartOfContinuation → SecondPartOfFirstPart → BrumleyBoundOfComparison → UniformLocalLanglandsBridge → RankinSelbergPolynomialGrowth → L1E → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → MSd →
  SatakeExponentBelowHalf → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
