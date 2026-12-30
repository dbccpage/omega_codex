import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def TwistedFixedPicardTorsionBound : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L),
    (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) →
    letI := SubfieldInclusionAlgebra hL
    ∀ r : ℕ, ∀ _ : Fact r.Prime, r ≠ p → ∀ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → σ.σ z = z) →
      ∀ b : ℤ_[r], (∀ n : ℕ, 1 ≤ n → b ^ n ≠ 1) →
        (∀ (c : ℕ) (z : L), z ^ (r ^ c) = 1 → σ.σ z = z ^ (PadicInt.appr b c)) →
        ∃ C : ℕ, ∀ c : ℕ,
          {D : B.PicardZero (ClosureConstantField (K := K) p) L |
            (r ^ c) • D = 0 ∧ B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D}.Finite ∧
          Nat.card {D : B.PicardZero (ClosureConstantField (K := K) p) L //
            (r ^ c) • D = 0 ∧ B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ D = D} ≤ C

def TwistedFixedCharsOfPicard : Prop := KummerPicardCorrespondence → TwistedFixedPicardTorsionBound → TwistedFixedCharsBounded

end G
end PadicSections

end
