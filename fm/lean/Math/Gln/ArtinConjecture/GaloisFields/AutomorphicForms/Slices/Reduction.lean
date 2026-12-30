import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SliceCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.PoincareInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.RightInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.ColumnAutomorphism
set_option autoImplicit false
namespace ArtinGaloisProofs.SliceMinorEstimates
theorem j_of (hL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlLvl) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.J
  intro hD hS hSum hI hψ hU
  exact assembleN (slMin_of conjStd) (slUnr_of hψ) hL hI hD hS slCnt hSum

theorem j_of_psi (hP : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Psi) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.J := j_of (slLvl_of (inv_of invM) hP)
end ArtinGaloisProofs.SliceMinorEstimates
