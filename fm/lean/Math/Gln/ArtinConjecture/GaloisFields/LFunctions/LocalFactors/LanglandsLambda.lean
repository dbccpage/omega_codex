import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessFixedParameters
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.LanglandsLambdaInert
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalLanglandsCorrespondence₃

theorem llc : LocalCorrespondence.LLC := RegularReciprocity.LocalGlobal₂.locSan.1

end ArtinGaloisProofs.LocalLanglandsCorrespondence₃

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.lamEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.LamEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.LamEx
  intro F k _ _ _ _ _ G Q a εf rr _
  exact ArtinGaloisProofs.LocalParameterDataExistence.lam_ex ArtinGaloisProofs.LocalLanglandsCorrespondence₃.llc Q εf
