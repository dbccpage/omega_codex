import Gln.ArtinConjecture.GaloisFields.Families.Patching.Occurrence
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.Z ArtinGalois.ZZ
namespace ArtinGalois.ZZ1
def FormEx : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) n (χ : ArtinGalois.Fam.Arith D) φ, ArtinGalois.Fam.IsForm n χ φ →
  IsOfFinOrder χ.μ → ∃ π : Form, IsOf π φ
def FormExN : Prop := FIn → ArtinGalois.FamilyLevelPatching.FiniteOrderWeightsZero → FormEx
def ScalarOperatorOfFormExistence : Prop := ArtinGalois.FamilyLevelPatching.FiniteOrderWeightsZero → FormEx → ArtinGalois.FamilyLevelPatching.ScalarOperatorAtLevel
end ArtinGalois.ZZ1
