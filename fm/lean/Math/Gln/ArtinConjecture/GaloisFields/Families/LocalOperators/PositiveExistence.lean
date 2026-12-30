import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.InvariantPolynomials
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.OperatorExistence
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.locposex
open ArtinGalois.Fam

theorem core : LocPosEx := by
  unfold LocPosEx
  intro B D n w k _
  exact ArtinGaloisProofs.ConvolutionBiinvariantFunctions.locPos_ex w k

end ArtinGaloisProofs.locposex

theorem ArtinGalois.Fam.locPosEx_holds : ArtinGalois.Fam.LocPosEx := ArtinGaloisProofs.locposex.core
