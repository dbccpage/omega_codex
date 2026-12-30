import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.BaseChangePart03
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false

theorem ArtinGaloisProofs.e_l2c.abelian_place_comparison_of_local_facts (hWb : ArtinGalois.EL.WDb) (hWc : ArtinGalois.EL.WDc) (hSC : ArtinGalois.AbelianExtensionCharacters.StepChars)
    (hCj : ArtinGalois.AbelianExtensionCharacters.Conj) : ArtinGalois.LocalConstantInductionReductions.AuxiliaryLemmaOfLocalConstants := by
  unfold ArtinGalois.LocalConstantInductionReductions.AuxiliaryLemmaOfLocalConstants
  intro _ hM hB hO hFG hFS h22
  exact ArtinGaloisProofs.e_l2c.main hM hO hFG hFS h22 hSC hCj (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc) hWb hWc
    (ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw) (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc)

theorem ArtinGalois.ConditionalReductions.abelian_place_comparison_reduction_holds : ArtinGalois.ConditionalReductions.AuxiliaryLemmaOfWeilDeligne := ArtinGaloisProofs.e_l2c.abelian_place_comparison_of_local_facts
