import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.PairingReduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.TopPairing
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Z.s3N_holds : ArtinGalois.Z.S3N := ArtinGaloisProofs.KernelOperatorEquivariance.s3N

theorem ArtinGalois.Z.fibre_integral_of_analytic_and_shuffle (hI : ArtinGaloisProofs.KernelOperatorEquivariance.FibreIntegralIntegrableAndSmooth) (hS : ArtinGaloisProofs.KernelOperatorEquivariance.ShP) : ArtinGalois.Z.S3a := ArtinGaloisProofs.KernelOperatorEquivariance.fibre_integral_of_integrable_of_shuffle hI hS
