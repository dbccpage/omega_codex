import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.OfGramEstimate
import Gln.ArtinConjecture.GaloisFields.Analysis.LogarithmicDerivative.GramLinearFactorProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauLemma
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a4e

theorem ge_of_gram (h : ArtinGalois.LandauGramTools.GramEntry) : GramEntryBoundStatement := h

theorem main_of_Landau (hL : ArtinGalois.LandauGramTools.LandauLogDerivative) : ArtinGalois.PW.FirstPartOfContinuation := main_of_GE (ge_of_gram (ArtinGalois.LandauGramTools.gramJ_holds hL))
end ArtinGaloisProofs.a4e
