import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ContinuityStatements

noncomputable section

namespace PadicSections
namespace G

open HE

def AutDeterminedByConstantLevel : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    ∃ T : Set L, T.Finite ∧ ∀ x : L, ∃ m : ℕ, 1 ≤ m ∧ ∀ g g' : L ≃+* L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) →
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g' z = z) →
      (∀ y : L, y ^ (p ^ m) = y → g y = g' y) → (∀ t ∈ T, g t = g' t) → g x = g' x

end G
end PadicSections

end
