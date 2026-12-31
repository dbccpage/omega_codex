import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
namespace ArtinGalois.AutomorphyLiftingGlobalData
def MuIn : Prop := ArtinGalois.BNodes.ForAllGlobalDataTen fun p _ _ _ _ _ _ _ _ _ d9 d10 => ∀ n : ℕ, cyc (p ^ n) ≤ d9.K ⊔ d10.Ω
end ArtinGalois.AutomorphyLiftingGlobalData
