import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open LocalHarmonicAnalysis.Lr.D (Adj PD Good AdjacentPairsDisjoint ch)
def IsCasimirProductImage {n : ℕ} (e : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℂ) (D : Set (Adj (n + 1))) (κ : Adj (n + 1) → ℕ)
    (I : Submodule ℂ (GLFunction (n + 1) ℝ)) : Prop := I ≤ PD (eDn e) (lowerLastExponent u) D (kUp κ) ∧ IsGK I ∧
  (∀ N₁ ≤ PD e u D κ, ∀ N₂ ≤ PD e u D κ, IsGK N₁ → IsGK N₂ → N₁ ⊔ N₂ = PD e u D κ → ∀ g ∈ I,
    ∃ g₁ ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), ∃ g₂ ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), g = g₁ + g₂ ∧
      ∀ j, lastRow j * g₁ ∈ N₁ ∧ lastRow j * g₂ ∈ N₂) ∧
  ∃ q ∈ D, u q.b = u (Fin.last n) ∧ HasNonzeroMapToQuotient ⊥ I (PD (Function.update e q.b (e q.b + 1)) (Function.update u q.b (u q.b - 1)) D
    (Function.update κ q (κ q + 1)))
def RepeatedDiscreteSeriesImage : Prop := ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℂ) (D : Set (Adj (n + 1))) κ, Good e u D κ →
  (∀ q ∈ D, 0 < κ q) → (∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) → (∀ a, u a = u (Fin.last n) → ∃ q ∈ D, q.b = a) → ∃ I, IsCasimirProductImage e u D κ I
def RepeatedDiscreteSeriesImplication : Prop := RepeatedDiscreteSeriesImage → PrincipalSeriesMultipliers → UmO → OneBlockAndEqualRealPartSimple → LanglandsLemmaTwoBlocks → SubmoduleCoefficientsNoLeadingTerm → SimpleOfHermitianDualSimple → TemperedIrreducibility fun _ => True
end InducedModule
