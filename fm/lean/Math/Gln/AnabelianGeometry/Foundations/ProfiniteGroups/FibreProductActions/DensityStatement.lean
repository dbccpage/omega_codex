import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.TwoActions

noncomputable section

namespace PadicSections
namespace G
namespace Nf0SL2D

open Nf0SL2A Nf0SL2B

def PowerProductsDenseInFibreProduct : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
  (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ)) (P : G × (π.ker ≃ₜ* π'.ker) × ℕ → E → E' → Prop),
    (∀ t ∈ DD, ∃ (e : E) (e' : E'), π e = t.1 ∧ π' e' = t.1 ∧ P t e e') →
  ∀ G0 : Subgroup G, IsOpen (G0 : Set G) → G0.Normal → GenusZeroNumberField.Den π π' DD G0 →
    closure {y : fib π π' (G0 ⊔ krSubgroup π π') | ∃ t ∈ DD, ∃ k : ℕ, 1 ≤ k ∧ ∃ (e : E) (e' : E'),
      π e = t.1 ∧ π' e' = t.1 ∧ P t e e' ∧ ∃ (a : E) (a' : E'), π a = π' a' ∧ π a ∈ GenusZeroNumberField.CentralisingLiftSet π π' ∧
        (y : E × E') = (e ^ k * a, e' ^ k * a')} = Set.univ

end Nf0SL2D
end G
end PadicSections
