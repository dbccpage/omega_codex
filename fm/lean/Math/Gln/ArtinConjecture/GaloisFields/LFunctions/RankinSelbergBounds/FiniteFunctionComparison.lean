import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places
def L1E : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ B : ℝ, ∀ Tw n, ∃ K₁ > (0:ℝ), ∀ π π',
  (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ g, IsEntireRankinSelbergExtension (W0 T Tw n gc) π π' g ∧ ∃ a ε r η E, LocalCorrespondence.IsLocalLanglandsData a ε r ∧
    ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r π.out.1 π'.out.1 η ∧ ArtinGalois.AutomorphicAnalyticInputs.IsFin η (fun s => (s - 1) ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1) E ∧
    ∀ t : ℝ, K₁ * ((base T).cond π * (base T).cond π') ^ (-B) * ‖E (1 + t * I)‖ ≤ ‖g (t * I)‖
def BrumleyBoundOfComparison : Prop := L1E → BrumleyBoundOfContinuation

def A4q : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ R : ℕ, ∀ e > (0 : ℝ),
  ∀ (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), ∃ K₀ : ℝ, ∀ π π' : (base T).Form,
    (base T).rank π ≤ R → (base T).rank π' ≤ R → ∃ Q : ℂ → ℂ,
    AnalyticOnNhd ℂ Q {z | -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re} ∧
    (∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re → ‖Q z‖ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e ∧
      ‖Q z‖⁻¹ ≤ K₀ * ((base T).cond π * (base T).cond π') ^ e) ∧
    ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ∃ η E, ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r π.out.1 π'.out.1 η ∧
      ArtinGalois.AutomorphicAnalyticInputs.IsFin η (fun s => (s - 1) ^ ArtinGalois.AutomorphicAnalyticInputs.δ π.out.1 π'.out.1) E ∧
      ∀ z : ℂ, -1 / ((R : ℝ) ^ 2 + 1) ≤ z.re →
        (worldOfWeightMass T Tw n gc D).DD π π' z = Q z * E (1 + z) * (if π = π' then (z + 1)⁻¹ else 1)
def FirstEstimateOfBridge : Prop := A4q → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ ε > (0 : ℝ), ∃ K, ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
      ‖W.DD π π' z‖ ≤ K * ((base T).cond π * (base T).cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + ε)
def SecondEstimateOfMajorant : Prop := FirstEstimateOfBridge → MajorantBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∀ E δ : ℝ, 0 < δ → ∃ T₀, ∀ T' ≥ T₀, ∀ x ≥ Real.log T' ^ (-10 : ℝ), nsq (sh W.φ x) ≤ δ * Real.log T' ∧
      ∀ π, (base T).rank π ≤ c.R → (base T).cond π ≤ T' ^ E → nsq (sh (W.dat π) x) ≤ δ * Real.log T'
def RankinSelbergPolynomialGrowth : Prop := ArtinGalois.Par.AllF fun F _ _ => ∀ f : RamanujanSelberg.Form F, ArtinGalois.Aut.Sph f.φ → ArtinGalois.Pair.Conv (ArtinGalois.Pair.cuspFormDatum f) ∧
  ∃ (C : ℝ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ z : ℂ, 0 < z.re → g z = z * Complex.exp (ArtinGalois.Pair.Z (ArtinGalois.Pair.cuspFormDatum f) (ArtinGalois.Pair.cuspFormDatum f) z)) ∧
  ∃ K₁ : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ K₁ * (2 + ‖z‖) ^ C
def MajorantOfRankinSelberg : Prop := RankinSelbergPolynomialGrowth → MajorantBound
def RankinSelbergGrowthOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → RankinSelbergPolynomialGrowth
def ContinuationComparisonOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AsaiFamilyMasses.L1D → L1E
def LocalBridgeOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AsaiFamilyMasses.L1D → A4q
def RankinSelbergAssemblyBridge : Prop := RankStarCountOfInput → ContinuationOfExponentData → FirstEstimateOfBridge → SecondEstimateOfMajorant → MajorantOfRankinSelberg → FirstPartOfContinuation → SecondPartOfContinuation → BrumleyBoundOfComparison → A4q → RankinSelbergPolynomialGrowth → L1E → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → MSd →
  SatakeExponentBelowHalf → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
