import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
noncomputable section
namespace ArtinGalois.BNodes5

def Omega2 : Prop := LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2)
  (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), (∀ d9 : I9 d8, d9.Claims ∧ CExists d9) → LemmaB2_2 d8

end ArtinGalois.BNodes5
