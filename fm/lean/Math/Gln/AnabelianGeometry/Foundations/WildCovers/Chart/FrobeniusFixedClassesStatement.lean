import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace Y

open PadicSections.B

def FrobeniusFixedPicZeroFinite : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (k F : Type) [Field k] [IsAlgClosed k] [CharP k q] [Field F]
    [Algebra k F], IsFunField k F → ∀ (Φ : ConstantPreservingAut₃ k F) (fr : ℕ), 1 ≤ fr →
    (∀ b : k, Φ.σ (algebraMap k F b) = algebraMap k F (b ^ (q ^ fr))) →
    ∀ S : Set F, IntermediateField.adjoin k S = ⊤ → (∀ x ∈ S, Φ.σ x = x) →
    {x : PicardZero k F | PicardZero.push placeDegreeAutInvariant_holds Φ x = x}.Finite

end Y
end PadicSections
