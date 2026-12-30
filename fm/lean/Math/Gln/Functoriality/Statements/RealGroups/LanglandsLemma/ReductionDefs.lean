import Gln.Functoriality.Statements.RealGroups.LanglandsLemma.Defs
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
open Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
def LanglandsLemmaAnalyticCore₂ : Prop := AllK fun 𝕜 _ n => ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (j : ℕ)
  (χ : Fin n → 𝕜 → ℂ) ν S (M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)),
  (∀ a b : Fin n, β.blk b < β.blk a ↔ b.val < j ∧ j ≤ a.val) → Adm χ ν (InducedFromLeviSubmodule o (tn M)) S → Brk ν j →
  (∀ i, IsGK (M i)) → (∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) → (∀ u ∈ tn M, ∃ F ∈ InducedFromLeviSubmodule o (tn M), E o F = u) →
  IsSimpleUnderOperators (tn M) {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a} → ∀ N < InducedFromLeviSubmodule o (tn M), IsGK N → ∀ f ∈ N, ∀ f₀ ∈ InducedFromLeviSubmodule o (tn M),
    Tendsto (fun t : ℝ => t ^ (dk 𝕜 * (L.sj j ν - L.sj j fun x : Fin n => (rhoB n x).re)) *
      ‖pr f₀ f (L.at' 𝕜 n j t)⁻¹‖) (𝓝[>] 0) (𝓝 0)
def TwoBlockReduction : Prop := LanglandsLemmaAnalyticCore₂ → EvOn → TensorUniqueMaximalStable → UmO → SubmoduleCoefficientsNoLeadingTerm
end InducedModule.LanglandsLemma
end
