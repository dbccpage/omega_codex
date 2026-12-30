import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false

namespace ArtinGalois.ModelFromMarkedPrimes
open ArtinSoluble.Main

def MarksEx : Prop := ∀ {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c), FamilyTheorems →
  ∀ {S : ArtinSoluble.R.Setting B.p}, G.Fits S → ∀ q : ArtinSoluble.Marked B.p, q.w ∈ S.R → q.IsOver S.K →
    ∃ i w τ Φ, ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ

def ModelSecondHalfOfMarkedPrimes : Prop := MarksEx → ArtinGalois.Fam.AutomorphicInputs → ArtinGalois.J3.F_R_model_Y

end ArtinGalois.ModelFromMarkedPrimes
