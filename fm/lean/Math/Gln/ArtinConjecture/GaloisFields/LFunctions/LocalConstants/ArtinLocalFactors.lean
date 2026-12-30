import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
set_option autoImplicit false
noncomputable section
theorem ArtinGalois.WeilDeligneLocalFacts.nLoc3_holds : ArtinGalois.WeilDeligneLocalFacts.WeilDeligneLocalFactsReduction := by
  unfold ArtinGalois.WeilDeligneLocalFacts.WeilDeligneLocalFactsReduction
  exact fun _ hW => ⟨ArtinGaloisProofs.e_loc3.artBdd hW, ArtinGaloisProofs.e_loc3.directSumDetLFactor_holds, ArtinGaloisProofs.e_loc3.inverseLFactorZerosCountable_holds⟩
