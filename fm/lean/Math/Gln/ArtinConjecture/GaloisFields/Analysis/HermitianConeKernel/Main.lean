import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.Integrability
import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.StokesOnCone
set_option autoImplicit false

theorem ArtinGalois.ConeSegmentHomotopy.kerBdS_holds : ArtinGalois.ConeSegmentHomotopy.KerBdS := ArtinGaloisProofs.z6ker.kerBdS

theorem ArtinGalois.ConeSegmentHomotopy.gIntP_holds : ArtinGalois.ConeSegmentHomotopy.GindikinIntegrableOfGamma := ArtinGaloisProofs.z6ker.gIntP

theorem ArtinGalois.ConeSegmentHomotopy.stokesCP_holds : ArtinGalois.ConeSegmentHomotopy.StokesCP := ArtinGaloisProofs.z6ker.stokesCP
