import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.MonomialEpsilon
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.StandardCharacter
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.nLoc_holds : ArtinGalois.ComparisonReductions.LocalConstantsOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.LocalConstantsOfLocalGlobal ArtinGalois.LocalConstantReductions.LocalConstantsOfConductors
  intro hL2 hL _ _
  exact ⟨ArtinGaloisProofs.e_loc.epsPsi_of hL2.auxiliaryHypotheses₃.sch, ArtinGaloisProofs.e_loc.epsMono_of hL2.auxiliaryHypotheses₃.sch hL2.cond,
    ArtinGaloisProofs.e_loc.stdEx_of hL.fn.1.1⟩
