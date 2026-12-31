import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators

def FreeOpenSubgroupsMeet : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F],
    CgProL l F → ∀ (ι : Type) (H : ι → Subgroup F), (∃ i0, H i0 = ⊤) → (∀ j, IsOpen (H j : Set F)) →
    (∀ j, ∃ d : ℕ, 2 ≤ d ∧ ∃ x : Fin d → H j, CgFreeOn l x) →
    (∀ j (ch : H j →* Multiplicative (ZMod l)), Continuous ch →
      ∃ (s : Finset ι) (cf : ι → ZMod l) (chc : ι → (H j →* Multiplicative (ZMod l))),
        (∀ c ∈ s, H c ≤ H j ∧ ∀ x : H j, chc c x = 1 ↔ (x : F) ∈ H c) ∧
        ∀ x : H j, Multiplicative.toAdd (ch x) = ∑ c ∈ s, cf c * Multiplicative.toAdd (chc c x)) →
    (⨅ j, H j) = ⊥

def ProLClosedSubgroupMembership : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F],
    CgProL l F → ∀ (Z : Subgroup F), IsClosed (Z : Set F) → Z ⊓ (commutator F).topologicalClosure = ⊥ →
    ∀ (ι : Type) (H : ι → Subgroup F), (∀ j, IsOpen (H j : Set F)) → (⨅ j, H j) = ⊥ →
    ∀ s : F, (∀ j, ∃ h ∈ H j, ∃ z ∈ Z, s = h * z) →
    (∀ j (b : ℕ) (ch : H j →* Multiplicative (ZMod (l ^ b))), Continuous ch →
      (∀ x : H j, (x : F) ∈ Z → ch x = 1) →
      ∃ (t : Finset ι) (cf : ι → ZMod (l ^ b)) (chc : ι → (H j →* Multiplicative (ZMod (l ^ b)))),
        (∀ c ∈ t, H c ≤ H j ∧ (∀ x : H j, (x : F) ∈ H c → chc c x = 1) ∧
          ∀ x : H j, (x : F) ∈ Z → chc c x = 1) ∧
        ∀ x : H j, Multiplicative.toAdd (ch x) = ∑ c ∈ t, cf c * Multiplicative.toAdd (chc c x)) →
    s ∈ Z

end G
end PadicSections
