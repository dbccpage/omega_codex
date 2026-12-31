import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.WeightFunctionalEquation
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def TowerSystemExistence : Prop := ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), ArtinGalois.FieldTowers.BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n + 1 → ∃ g₀ : ℕ, ∀ (Tw : ArtinGalois.FieldTowers.Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants),
    Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → ∃ D : ArtinGalois.PW.WeightMassData T Tw, (ArtinGalois.PW.worldOfWeightMass T Tw n gc D).A5 ⟨A, C₁, C⟩ ∧
      ∃ (c : ℝ) (e₀ : ℕ), 0 < c ∧ ∀ i : ArtinGalois.PW.Fam Tw, e₀ ≤ i.1 → ∀ G : Set (ArtinGalois.PW.Mem Tw i),
        c * (G.ncard * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ))) ^ 2 ≤ ∑ᶠ τ ∈ G, D.mass i τ
def FamilyCountAuxOfFamilyMass : Prop := WeylSU → WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.AsaiFamilyMasses.Ana → ArtinGalois.PW.G1true → (∀ r, ArtinGalois.AsaiFamilyMasses.AsaiGrowthBoundOfRank r) → ArtinGalois.AsaiFamilyMasses.FamilyMassTheoremExplicit → TowerSystemExistence
def JWtE : Prop := WeylSU → WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true → ArtinGalois.AutomorphicAnalyticInputs.Tree → TwEx → FamCount → TowerSystemExistence →
  ArtinGalois.FamilyMoments.WtE
def JoinK : Prop := ArtinGalois.AsaiFamilyMasses.P8zero → ArtinGalois.AsaiFamilyMasses.InductionStepIdentityOfRank → ArtinGalois.AsaiFamilyMasses.S3 → ArtinGalois.AsaiFamilyMasses.S3a → ArtinGalois.AsaiFamilyMasses.S4 → ArtinGalois.AsaiFamilyMasses.ExplicitMassTheoremOfBounds → ArtinGalois.AsaiFamilyMasses.Ana →
  ArtinGalois.AsaiFamilyMasses.FamilyMassTheoremExplicit ∧ ArtinGalois.PW.PrimeRankSupercuspidalTowerBound ∧ ∀ r, ArtinGalois.AsaiFamilyMasses.AsaiGrowthBoundOfRank r
def SpanLoc : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
  (K' : Subgroup (GL (Fin f.n) (w.adicCompletion F))) (θ : GL (Fin f.n) (w.adicCompletion F) → ℂ) (φ' : RamanujanSelberg.G F f.n → ℂ),
  ArtinGalois.Aut.Loc w f.φ σ → φ' ∈ ArtinGalois.Aut.SatakeSpan f.φ → φ' ≠ 0 → IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} →
  (∀ g ∈ K', ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = θ g * φ' h) → ∃ a : σ.V, a ≠ 0 ∧ ∀ g ∈ K', σ.π g a = θ g • a
def JSpanLoc : Prop := In → ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ → LocalCorrespondence.LLC → SpanLoc
def JFamCount : Prop := SpanLoc → HFamCount
def JShape : Prop := SpanLoc → GShape
def FunEqOfLocalSpan : Prop := SpanLoc → FunEqOfFamilyCount
def JWt : Prop := SpanLoc → IWt
def JSysEx : Prop := SpanLoc → GSysEx
end ArtinGalois.BaseChangeLemmaOfInputs
