import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Group.Basic

namespace PadicSections

def TripodProfiniteGroupLemma : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) (x : Fin n → G),
    PadicSections.G.CgProL l G → PadicSections.G.CgFreeOn l x →
    ∃ D : ℕ → Subgroup G, D 0 = ⊤ ∧ (∀ m, (D m).Normal) ∧ (∀ m, IsClosed (D m : Set G)) ∧
      Antitone D ∧ (∀ g : G, (∀ m, g ∈ D m) → g = 1) ∧
      (∀ m, ⁅D 0, D m⁆ ≤ D (m + 1)) ∧ D 1 = (commutator G).topologicalClosure ∧
      ∀ m, ∃ (N : ℕ) (e : G → Fin N → ℤ_[l]),
        ContinuousOn e (D m : Set G) ∧ (∀ g ∈ D m, ∀ h ∈ D m, e (g * h) = e g + e h) ∧
        (∀ g ∈ D m, e g = 0 ↔ g ∈ D (m + 1)) ∧
        ∀ (a : G ≃* G), Continuous a → (∀ g ∈ D m, a g ∈ D m) ∧
          ∀ Q : ℕ, (∀ i, a (x i) * (x i ^ Q)⁻¹ ∈ D 1) →
          ∀ g ∈ D m, e (a g) = ((Q : ℤ_[l]) ^ (m + 1)) • e g

end PadicSections
