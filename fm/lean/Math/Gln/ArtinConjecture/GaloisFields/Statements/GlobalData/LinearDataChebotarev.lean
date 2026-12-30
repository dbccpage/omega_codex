import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.LinearData

set_option autoImplicit false

open ArtinGalois.Data
open DworkFamily.St (Fld Qb Ql)
noncomputable section
namespace ArtinGalois.BNodes15

def One {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} (d6 : I6 d5) : Prop :=
  ∀ P P', Over d6.l6 P → Over d6.l6 P' → (∃ g ∈ DworkFamily.St.Ine P, d6.c g ≠ 0) → (∃ g ∈ DworkFamily.St.Ine P', d6.c g ≠ 0) →
    LieOverSamePlace d2.kp P P'
def I6LinEx : Prop := ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → CharactersWithLocalConditions.Chebotarev → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1)
  (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4), ∃ d6 : I6 d5, One d6
def I8LinEx : Prop := ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5), One d6 → ∀ d7 : I7 d6, ∃ d8 : I8 d7, ArtinSoluble.L.Linear d8
def LinearEx2 : Prop := ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → CharactersWithLocalConditions.Chebotarev → ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4),
  ∃ d6 : I6 d5, ∀ d7 : I7 d6, ∃ d8 : I8 d7, ArtinSoluble.L.Linear d8
def LinearDataExistenceReduction : Prop := I6LinEx → I8LinEx → LinearEx2

end ArtinGalois.BNodes15
