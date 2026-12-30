import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false

open ArtinGalois.Data
open DworkFamily.St (Fld Qb Ql)
namespace ArtinGalois.BNodes12

def CrystallineCharacterExistsGeSeven : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Fld) (j : Qb →+* Ql p), 7 ≤ p → LemmaB1_2 E j
def CrystallineCharacterUniqueGeSeven : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Fld) (j : Qb →+* Ql p), 7 ≤ p → LemmaB1_2' E j

end ArtinGalois.BNodes12
