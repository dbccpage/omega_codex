import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.PureChains
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
def T0J : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => ∀ K : Subgroup (MulAut Q), ∃ g : Subgroup Q → Subgroup Q → ℕ, ∀ U ≤ U₀, IsOpen (U : Set Q) → K ≤ HomologyTrivialStabilizer p G U →
  (∀ n m, (HoldsOffThinSet fun ψ : Pt p U => hasPureChain (rs K U) ψ (R2' U (rs K U) ψ) n (ContinuousTwistedCocycles ψ) m) → g U U = m) ∧ ∀ W, U ≤ W → (∀ W', W ≤ W' → g W' U ≤ g W U) ∧
  (g U U ≤ g W U → HoldsOffThinSet fun ψ : Pt p U => ∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → R2' U (rs K U) ψ S' S → R2' W (rs K U) ψ S' S) ∧ ∀ O (h : IsOpenAbelianQuotient O U), K ≤ HomologyTrivialStabilizer p G O → O.relIndex U * g W U ≤ g W O ∧ (g W O ≤ O.relIndex U * g W U →
    ∀ (M' M : Fa p O) (t : Prop), (∀ ψ : Pt p O, Continuous ψ → IsStableCocycleSubmodule (rs K O) ψ (M' ψ) ∧ IsStableCocycleSubmodule (rs K O) ψ (M ψ)) → M' ≤ M → (HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ M ψ, M' ψ ≤ S' → IsSimpleStep₃ (rs K O) ψ S' S → (R2' W (rs K O) ψ S' S ↔ t)) →
    ∃ b : Pt p O → (O → O) →₀ ℂ_[p], (∀ k, (b · k) ∈ BoundedCharacterFunctions p O) ∧ (⋃ ψ, ((b ψ).support : Set (O → O))).Finite ∧ HoldsOffThinSet (fun ψ => b ψ ∈ an (rs K O) (M' ψ) (M ψ)) ∧
      HoldsOffThinSet fun χ : Pt p U => ∀ ψ, ψ = χ.comp (Subgroup.inclusion h.2.1) → ∀ S' S, IsSimpleStep₃ (rs K O) ψ S' S → (R2' W (rs K O) ψ S' S ↔ ¬ t) → b ψ ∉ an (rs K O) S' S)
end ProPGrothendieck.VirtuallySolubleAction
