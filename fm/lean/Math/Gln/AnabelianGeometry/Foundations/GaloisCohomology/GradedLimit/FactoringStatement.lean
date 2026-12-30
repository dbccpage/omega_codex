import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.PrimaryLevelStatements

namespace PadicSections
namespace G

def InducedFactoringOfGrading : Prop :=
  ∀ (l : ℕ) (D A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (Y : L.I → Type)
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction D (Y a)] (pt : ∀ a, Y a)
    (C : ∀ a, Y a → AddSubgroup (L.X a)),
    (∀ a, DirectSum.IsInternal (C a)) → (∀ a, C a (pt a) = ⊥) →
    (∀ a (g : D) (y : Y a) (m : L.X a), m ∈ C a y → g • m ∈ C a (g • y)) →
    (∀ a (g : D), g • pt a = pt a) →
    (∀ a, ∃ (N : Subgroup D), N.Normal ∧ IsOpen (N : Set D) ∧
      (∀ g ∈ N, ∀ x : L.X a, g • x = x)) →
    (∀ a, ∃ k : ℕ, ∀ x : L.X a, (l ^ k) • x = 0) →
    (∀ a (N'' : Subgroup D), N''.Normal → IsOpen (N'' : Set D) →
      ∃ b, a ≤ b ∧ ∀ y : Y b, y ≠ pt b → MulAction.stabilizer D y ≤ N'') →
    FactorsThroughPrimaryInduced l L

end G
end PadicSections
