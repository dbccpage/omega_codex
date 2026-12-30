import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.CohenNormalization
import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.TensorDomain
set_option autoImplicit false

namespace ArtinGalois.DeformationLinkStatements

theorem cohenNN_holds : ArtinGalois.DeformationLinkStatements.CohenNN := ArtinGaloisProofs.PointRingEvaluation.cohen

theorem n_b55_holds : ArtinGalois.DeformationLinkStatements.N_b55 := ArtinGaloisProofs.PointRingEvaluation.b55

end ArtinGalois.DeformationLinkStatements
