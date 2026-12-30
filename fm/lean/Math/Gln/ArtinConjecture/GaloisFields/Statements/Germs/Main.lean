import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalarsWithDescent
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Projector
set_option autoImplicit false

namespace ArtinGalois.ContinuousJetModels₂

def LargeFieldHypothesesOfContinuousJets : Prop := ∀ C : ArtinSoluble.Main.Cond, ArtinSoluble.Main.FamilyTheorems → ArtinGalois.Fam.DescentsExistUnique → ArtinSoluble.Main.Middle C → ArtinGalois.BNodes33.ImpLargeC C

end ArtinGalois.ContinuousJetModels₂
