import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Derivations

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
def ConstituentPartsRise : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₁ => (∀ U ≤ U₁, IsOpen (U : Set Q) → ∀ O (h : IsOpenAbelianQuotient O U) (M' M : Fa p O) (t : Prop), IsRationalStableFamily G M' → IsRationalStableFamily G M → M' ≤ M →
  (HoldsForDeepGroups p G O fun N => HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ M ψ, M' ψ ≤ S' → IsSimpleStep₃ N ψ S' S → (R2' U₁ N ψ S' S ↔ t)) → HoldsForDeepGroups p G O fun N => ∃ b : Pt p O → (O → O) →₀ ℂ_[p], (∀ k, (b · k) ∈ BoundedCharacterFunctions p O) ∧ (⋃ ψ, ((b ψ).support : Set (O → O))).Finite ∧
    HoldsOffThinSet (fun ψ => b ψ ∈ an N (M' ψ) (M ψ)) ∧ HoldsOffThinSet fun χ : Pt p U => ∀ ψ, ψ = χ.comp (Subgroup.inclusion h.2.1) → ∀ S' S, IsSimpleStep₃ N ψ S' S → (R2' U₁ N ψ S' S ↔ ¬ t) → b ψ ∉ an N S' S) →
  ∀ (M C : ∀ U : Subgroup Q, Fa p U) (t : Prop), IsRisingFamily G U₁ M → (∀ U ≤ U₁, IsOpen (U : Set Q) → IsRationalStableFamily G (C U) ∧ C U ≤ M U ∧ HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ =>
    (∀ S', IsSimpleStep₃ N ψ S' (C U ψ) → (R2' U₁ N ψ S' (C U ψ) ↔ t)) ∧ ∀ S', ∀ S ≤ M U ψ, C U ψ ≤ S' → IsSimpleStep₃ N ψ S' S → (R2' U₁ N ψ S' S ↔ ¬ t)) → IsRisingFamily G U₁ C
end ProPGrothendieck.VirtuallySolubleAction
