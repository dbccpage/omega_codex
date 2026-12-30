import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G

open Classical in
def RootsInClosureFinset {F : Type} [Field F] (P : F[X]) : Finset (AlgebraicClosure F) :=
  (P.map (algebraMap F (AlgebraicClosure F))).roots.toFinset

def FrobeniusRootPartition : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (R : Type) [AddCommMonoid R] (G : AlgebraicClosure F → R)
    (m : ℕ), 1 ≤ m →
    ∑ x ∈ FrobeniusPowFixedRoots F m, G x =
      ∑ᶠ P ∈ {P : MonicIrreduciblePoly F | P.1.natDegree ∣ m}, ∑ x ∈ RootsInClosureFinset P.1, G x

end G
end PadicSections
