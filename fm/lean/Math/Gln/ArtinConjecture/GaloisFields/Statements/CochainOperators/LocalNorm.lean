import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
def LocNorm : Prop := ∀ (B : Base) (D : Datum B) (v : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl D.K), v ∈ D.P → PlaceLiesAbove w v →
  Nonempty (Emb (D := D) v) ∧
  (∀ x : (w.adicCompletionIntegers D.K)ˣ, ∃ y : (v.adicCompletionIntegers D.F)ˣ,
    IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) ((y : v.adicCompletionIntegers D.F) : v.adicCompletion D.F)) ∧
  ∀ k : ℕ, ∃ m : ℕ, ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (v.adicCompletionIntegers D.F)ˣ),
    Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
    IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) ((y : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) →
    Valued.v (((y : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) - 1) ≤ WithZero.exp (-(k : ℤ))
def NormDetHomOfLocalNorm : Prop := LocNorm → LevelSubgroupOpenCompactAllBases → NormDetIsHomomorphism
end ArtinGalois.Fam
