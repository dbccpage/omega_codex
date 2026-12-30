import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false

namespace ArtinGalois.J5

def PartnerF_more : Prop := ArtinSoluble.Main.LayerFamilies.AuxiliaryFamilyStatements

def PartnerB2_exists : Prop := ∀ {B : ArtinGalois.Fam.Base} (Δ : ArtinSoluble.Main.Data B), ArtinGalois.Data.CExists Δ.d9 ∧ ArtinGalois.Data.AxisExist Δ.d9

end ArtinGalois.J5
