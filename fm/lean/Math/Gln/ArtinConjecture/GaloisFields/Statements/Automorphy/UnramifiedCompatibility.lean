import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.WeightBound
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactToClassical

set_option autoImplicit false

open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10
namespace ArtinGalois.BNodes24

def MainExistenceUnramifiedCompatible : Prop := ∀ k0 : ℕ → ℕ, TheoremB0_1k k0 → ArtinGalois.BEx.TheoremB0_2V → ArtinGalois.AutomorphyLiftingGlobalData.FloorFin → DataExist → I3EmbEx →
  ArtinGalois.BNodes2.InfinitelyManyPrimesOfChebotarev → CharactersWithLocalConditions.Chebotarev → ArtinGalois.TopN.SatRec → ArtinGalois.TopN.LocExists →
  (∀ d1 : I1, ∀ d2 : I2 d1, d2.Claims) → ArtinGalois.BEnd.QuadraticCompositumIsBaseField → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.TheoremB0_3'

end ArtinGalois.BNodes24
