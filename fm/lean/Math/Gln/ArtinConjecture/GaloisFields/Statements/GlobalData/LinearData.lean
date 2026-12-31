import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LinearConditions
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CharacterAtPrimes

set_option autoImplicit false

open ArtinGalois.Data
open DworkFamily.St (Fld Qb Ql)
noncomputable section
namespace ArtinGalois.BNodes8

def LinearEx : Prop := ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4),
  ∃ d6 : I6 d5, ∀ d7 : I7 d6, ∃ d8 : I8 d7, ArtinSoluble.L.Linear d8

end ArtinGalois.BNodes8
