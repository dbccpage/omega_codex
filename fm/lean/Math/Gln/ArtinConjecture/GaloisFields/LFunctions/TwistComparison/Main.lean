import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.Swap
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.FromWeilDeligne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
namespace ArtinGalois.LocalConstantReductions
theorem twist_comparison_of_weilAlgebraFourthReduction (hWDd : ArtinGalois.EL.WeilRepFourthReduction) : NSwap0 := fun hLoc hM hB hO hDeepLevelStatement hFG hFS hSmallParameterNoCommonPole hE22 =>
  ArtinGaloisProofs.e_swap0.main (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc) (ArtinGalois.EL.weilRepSecondReduction_holds hM.llc (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc)) (hWDd hLoc hSmallParameterNoCommonPole)
    (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds hB.tw) ArtinGalois.IdeleNormCharacters.absT_holds hLoc hM hB hO hDeepLevelStatement hFG hFS hSmallParameterNoCommonPole hE22
end ArtinGalois.LocalConstantReductions

theorem ArtinGalois.ConditionalReductions.nSwap0_holds : ArtinGalois.ConditionalReductions.NSwap0 := ArtinGalois.LocalConstantReductions.twist_comparison_of_weilAlgebraFourthReduction
