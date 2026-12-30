import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.NebentypusCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
def ResOne : Prop := ∀ (B : Base) (D : Datum B) (j : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q j n) →
  ∀ X : w.adicCompletion D.K, Valued.v X ≤ 1 → ∃ y : 𝓞 D.F, Valued.v (X - baseToCompletion (D := D) w (y : D.F)) < 1
def PositiveOperatorsOfResidueDegreeOne : Prop := EUnif → ResOne → PositiveOperatorsExistAllBases
def LogDetHomOfResidueDegreeOne : Prop := ResOne → LogDetIsHomomorphism
end ArtinGalois.Fam
