import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places

def RankAndCountingBounds : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    (∀ π, 1 ≤ (base T).rank π ∧ 1 ≤ (base T).cond π) ∧
    (∀ π, (base T).star ((base T).star π) = π ∧ (base T).rank ((base T).star π) = (base T).rank π ∧
      (base T).cond ((base T).star π) = (base T).cond π ∧ (base T).dat ((base T).star π) = st ((base T).dat π)) ∧
    ∃ K, ∀ Q ≥ (1 : ℝ), {π | (base T).rank π ≤ c.R ∧ (base T).cond π ≤ Q}.Finite ∧
      ({π | (base T).rank π ≤ c.R ∧ (base T).cond π ≤ Q}.ncard : ℝ) ≤ K * Q ^ c.C
def ContinuationAndSummability : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    (∃ K, (∀ π, (base T).rank π ≤ c.R → ∀ p, ‖(base T).dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧
      ∀ p, ‖(base T).φ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧
    (∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → AnalyticOnNhd ℂ (W.DD π π') {z | -c.ϑ ≤ z.re}) ∧
    (∀ π, (base T).rank π ≤ c.R → ∀ x > (0 : ℝ), Summable fun p => ‖sh (W.dat π) x p‖ ^ 2) ∧
    ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ z : ℂ, 0 < z.re →
      W.DL π π' z = ArtinGalois.AW.Places.D (sh (W.dat π) z) (st (W.dat π'))
def RankinSelbergGrowthBounds : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    (∀ ε > (0 : ℝ), ∃ K, ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ z : ℂ, -c.ϑ ≤ z.re →
      ‖W.DD π π' z‖ ≤ K * ((base T).cond π * (base T).cond π' * (1 + ‖z‖)) ^ (c.C * max (-z.re) 0 + ε)) ∧
    ∀ E δ : ℝ, 0 < δ → ∃ T₀, ∀ T' ≥ T₀, ∀ x ≥ Real.log T' ^ (-10 : ℝ), nsq (sh W.φ x) ≤ δ * Real.log T' ∧
      ∀ π, (base T).rank π ≤ c.R → (base T).cond π ≤ T' ^ E → nsq (sh (W.dat π) x) ≤ δ * Real.log T'
def MajorantBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    ∃ (b : ℕ → ℝ) (r : ℕ) (G : ℂ → ℂ) (K : ℝ), (r : ℝ) ≤ c.C ∧ (∀ m, ∑ᶠ (p) (_ : nm p = m), ‖W.φ p‖ ^ 2 ≤ b m) ∧
      b 0 = 0 ∧ b 1 = 0 ∧ AnalyticOnNhd ℂ G {z | -c.ϑ ≤ z.re} ∧ (∀ z : ℂ, -c.ϑ ≤ z.re → ‖G z‖ ≤ K * (1 + ‖z‖) ^ c.C) ∧
      ∀ z : ℂ, 0 < z.re → Summable (fun m : ℕ => b m * (m : ℝ) ^ (-z.re)) ∧
        G z = z ^ r * exp (∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-z))
def A4e : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    let W := worldOfWeightMass T Tw n gc D
    let c : Consts := ⟨A, C₁, C⟩
    (∀ E : ℝ, ∃ T₀, ∀ T' ≥ T₀, ∀ π π₁ π₂ z₁ z₂, (∀ ρ ∈ [π, π₁, π₂], (base T).rank ρ ≤ c.R ∧ (base T).cond ρ ≤ T' ^ E) →
      (∀ z ∈ [z₁, z₂], |z.im| ≤ T' ^ E ∧ -Real.log T' ^ (-2 : ℝ) ≤ z.re) → W.DD π π₁ z₁ = 0 → W.DD π π₂ z₂ = 0 →
      π₁ = π₂ ∧ z₁ = z₂ ∧ deriv (W.DD π π₁) z₁ ≠ 0) ∧
    (∀ E ε : ℝ, 0 < ε → ∃ T₀, ∀ T' ≥ T₀, ∀ π π', (∀ ρ ∈ [π, π'], (base T).rank ρ ≤ c.R ∧ (base T).cond ρ ≤ T' ^ E) →
      ∀ z : ℂ, |z.re| ≤ Real.log T' ^ (-3 : ℝ) → |z.im| ≤ T' ^ E → ∀ m : ℝ,
      ((∃ z₀ : ℂ, |z₀.im| ≤ T' ^ E + 1 ∧ -Real.log T' ^ (-2 : ℝ) ≤ z₀.re ∧ W.DD π π' z₀ = 0 ∧ m = min 1 ‖z - z₀‖) ∨
        (m = 1 ∧ ∀ z₀ : ℂ, |z₀.im| ≤ T' ^ E + 1 → -Real.log T' ^ (-2 : ℝ) ≤ z₀.re → W.DD π π' z₀ ≠ 0)) →
      T' ^ (-ε) * m ≤ ‖W.DD π π' z‖ ∧ ‖W.DD π π' z‖ ≤ T' ^ ε * m) ∧
    ∃ K > (0 : ℝ), ∀ π π', (base T).rank π ≤ c.R → (base T).rank π' ≤ c.R → ∀ t : ℝ,
      K * ((base T).cond π * (base T).cond π' * (1 + |t|)) ^ (-c.C) ≤ ‖W.DD π π' (t * I)‖
def A4J : Prop := RankAndCountingBounds → ContinuationAndSummability → RankinSelbergGrowthBounds → MajorantBound → A4e → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound →
  ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
