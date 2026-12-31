import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def GalKInv : Prop := ∀ (B : Base) (D : Datum B) (γ : DworkFamily.St.AbsGaloisRat), GalK D γ → GalK D γ⁻¹
def PadicGaloisComparisonOfExtension : Prop := AdUniqEx → PermUniqEx → PadicGaloisComparisonOfOperators
def ComplexGaloisComparisonOfExtension : Prop := AdUniqEx → PermUniqEx → GalVRep → GalKInv → ComplexGaloisComparisonOfHecke
def SgnCmpN2 : Prop := AdUniqEx → PermUniqEx → GalKInv → SgnCmpN
end ArtinGalois.Fam
