import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.InductionStep
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AsaiFamilyMasses
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places
def FamilyMassTheoremWith (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ), ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants → WeightMassData T Tw → Prop) : Prop :=
  ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n + 1 → ∃ g₀ : ℕ, ∀ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants),
    Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → ∃ D : WeightMassData T Tw, (worldOfWeightMass T Tw n gc D).A5 ⟨A, C₁, C⟩ ∧
      (∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : Mem Tw i),
        c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ D.mass i t) ∧ P k k' L K hS T Tw n gc D
def FamilyMassTheoremExplicit : Prop := FamilyMassTheoremWith fun k _ _ _ _ _ _ _ _ T Tw n gc D =>
  (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) → Mass T gc (⟨fun i τ => D.mass i τ, fun _ _ _ => 0⟩ : GeometricSideData Tw n)
def FamilyMassCauchySchwarz : Prop := FamilyMassTheoremWith fun k _ _ _ _ _ _ _ _ T Tw n gc D => ∃ (c : ℝ) (e₀ : ℕ), 0 < c ∧ ∀ i : Fam Tw, e₀ ≤ i.1 →
  ∀ G : Set (Mem Tw i), c * (G.ncard * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ))) ^ 2 ≤ ∑ᶠ τ ∈ G, D.mass i τ
def ExplicitMassTheoremOfBounds : Prop := Ana → (∀ R r, r ≤ R → P8 R r) → FamilyMassTheoremExplicit
def FamilyMassCauchySchwarzOfBounds : Prop := Ana → (∀ r, AsaiGrowthBoundOfRank r) → FamilyMassTheoremExplicit → FamilyMassCauchySchwarz
theorem supercuspidalTowerBound_of_familyMassCauchySchwarz (h : FamilyMassCauchySchwarz) : PrimeRankSupercuspidalTowerBound := fun k k' L K _ _ _ _ hS T hb A hA => by
  obtain ⟨C₁, h1, C₀, h0, H⟩ := h k k' L K hS T hb A hA
  refine ⟨C₁, h1, C₀, h0, fun C hC => ?_⟩
  obtain ⟨N₀, H⟩ := H C hC
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨g₀, H⟩ := H n hn
  refine ⟨g₀, fun Tw gc a b => ?_⟩
  obtain ⟨D, x, y, -⟩ := H Tw gc a b
  exact ⟨D, x, y⟩
end ArtinGalois.AsaiFamilyMasses
