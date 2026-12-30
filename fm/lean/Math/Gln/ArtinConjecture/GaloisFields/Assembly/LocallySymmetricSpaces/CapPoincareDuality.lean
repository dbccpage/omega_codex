import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.PoincareDuality
import Gln.ArtinConjecture.GaloisFields.Assembly.LocallySymmetricSpaces.CapCycle
import Gln.ArtinConjecture.GaloisFields.Assembly.LocallySymmetricSpaces.CupCone

set_option autoImplicit false

theorem ArtinGalois.Z.capPoincareDuality_holds : ArtinGalois.Z.CapPoincareDuality :=
  ArtinGalois.Z.capPoincareDualityOfCupCone_holds ArtinGalois.Z.capCyc_holds ArtinGalois.Z.cupCone_holds
