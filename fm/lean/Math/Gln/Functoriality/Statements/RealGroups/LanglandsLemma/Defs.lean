import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsLemma
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
def Core : Prop := AllK fun 𝕜 _ n => ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (j : ℕ)
  (χ : Fin n → 𝕜 → ℂ) ν S (M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)),
  (∀ a b : Fin n, β.blk b < β.blk a ↔ b.val < j ∧ j ≤ a.val) → Adm χ ν (InducedFromLeviSubmodule o (tn M)) S → Brk ν j →
  (∀ i, IsGK (M i)) → (∀ i, M i ≤ PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) → (∀ u ∈ tn M, ∃ F ∈ InducedFromLeviSubmodule o (tn M), E o F = u) →
  HasUniqueMaximalStable (tn M) {b | ∃ i, ∃ a ∈ gkOperators (M i), b = inVar i a} → HasUniqueMaximalSubmodule (InducedFromLeviSubmodule o (tn M))
def Red : Prop := Core → LanglandsLemmaImplication
def Proj : Prop := AllK fun 𝕜 _ n => ∀ (S : Subgroup (GLn n 𝕜)) [CompactSpace S] (W : Submodule ℂ (GLFunction n 𝕜)),
  (∀ f ∈ W, Continuous f ∧ IsRightTranslationFinite (S : Set _) f ∧ ∀ k ∈ S, rt k f ∈ W) → ∀ J : GLFunction n 𝕜, Continuous J → IsRightTranslationFinite (S : Set _) J →
  ∃ w ∈ W, ∀ u ∈ W, ∫ k : S, conj (J k - w k) * u k ∂hm S = 0
end InducedModule.LanglandsLemma
end
