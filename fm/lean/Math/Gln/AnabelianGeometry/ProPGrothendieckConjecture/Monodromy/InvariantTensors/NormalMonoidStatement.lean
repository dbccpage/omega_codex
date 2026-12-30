import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.Defs

namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix
def S1 : Prop := ForAllNonisotropicChains fun _ R I n _ _ _ _ _ _ φ _ _ ρ d => ∀ (G : Set (RingAut R × GL n R × R × R)) (N : Set (Matrix n n R)), (Fintype.card n - 2) ^ 2 < 2 * (Fintype.card I - 2) ^ 2 → en ρ d 1 ∈ en ρ d '' N →
  (∀ b ∈ N, (∃ u u', PreservesLinesSemilinearly ρ d id b u u') ∧ ∀ b' ∈ N, en ρ d (b * b') ∈ en ρ d '' N) → (∀ g ∈ G, PreservesLinesSemilinearly ρ d g.1 g.2.1.1 g.2.2.1 g.2.2.2 ∧ (fun b => en ρ d (g.2.1.1 * b.map g.1 * g.2.1⁻¹.1)) '' N = en ρ d '' N) →
  (∀ F, IsSaturatedBetween ρ d F → (∀ g ∈ G, ∀ w ∈ F, g.2.1.1 *ᵥ (g.1 ∘ w) ∈ F) → (∀ w ∈ F, wg ρ w = 0) ∨ ∀ w, d ⬝ᵥ w = 0 → w ∈ F) →
  (∀ y δ (f q : R), y = ![true, false, true, false] → f ≠ 0 → q ≠ 0 → IsPrimitiveVector₂ δ → IsSlotTensor ρ d y δ → (∀ g ∈ G, (g.2.2.2 ^ 2 * g.1 f * q) • ac y g.2.1 *ᵥ (g.1 ∘ δ) = (g.2.2.1 ^ 2 * f * g.1 q) • δ) → od φ δ ≤ 4 ∧ (φ f).order = (φ q).order) →
  (∀ b u u', PreservesLinesSemilinearly ρ d id b u u' → ∃ f : R, f ≠ 0 ∧ f • en ρ d b ∈ Submodule.span R (en ρ d '' N)) ∨ ∀ b ∈ N, ∃ f c : R, f ≠ 0 ∧ f • en ρ d b = c • en ρ d 1
end ProPGrothendieck.MonodromyTensorLemmas.K
