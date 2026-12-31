import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

noncomputable section

namespace PadicSections
namespace G

def ConjugateOfProRBoundedDegree : Prop :=
  ConjugateOfFiniteQuotients →
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (r v : ℕ), r.Prime →
    ∀ (dg : ∀ n : ℕ, P →* Multiplicative (ZMod n)), (∀ n, IsOpen ((dg n).ker : Set P)) →
    ∀ x x' : P,
    (∀ (N : Subgroup P) [N.Normal], IsOpen (N : Set P) →
      ∃ k : ℕ, (QuotientGroup.mk x : P ⧸ N) ^ (r ^ k) = 1) →
    (∀ n, dg n x = dg n x') →
    (∀ j : ℕ, (r ^ j : ℕ) • Multiplicative.toAdd (dg (r ^ (j + v + 1)) x) ≠ 0) →
    (∀ (N : Subgroup P) [N.Normal], IsOpen (N : Set P) →
      ∃ c : P ⧸ N, Subgroup.zpowers (c * (QuotientGroup.mk x) * c⁻¹) =
        Subgroup.zpowers (QuotientGroup.mk x' : P ⧸ N)) →
    IsConj x x'

end G
end PadicSections

end
