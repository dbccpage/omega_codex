import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def FunctionFieldOverClosureConstants : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    IsAlgClosed (ClosureConstantField (K := K) p) → B.IsFunField (ClosureConstantField (K := K) p) L

end G
end PadicSections

end
