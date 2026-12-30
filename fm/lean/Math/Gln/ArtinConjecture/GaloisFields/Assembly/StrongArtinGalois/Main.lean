import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ExactBaseChange
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
open NumberField
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction

theorem ArtinGalois.GaloisBaseChangeReductions.strongArtinGaloisReduction_holds : ArtinGalois.GaloisBaseChangeReductions.StrongArtinGaloisReduction := by
  intro hM hB hO _ hFG hFS h22 hEx h41a h41b h52s h52 hWG hBCG F K _ _ h hF hK
  have hR : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc
  exact ⟨ArtinGaloisProofs.StrongArtinGaloisFamilies.sa_gal hB hWG hBCG h52 h41a F hF,
    ArtinGaloisProofs.StrongArtinGaloisFamilies.exB hM hB hO hFG hFS h22 hEx h41a h41b h52s h52 hWG hBCG hR F K h hF hK,
    ArtinGaloisProofs.StrongArtinGaloisFamilies.exI hM hB hO hFG hFS h22 hEx h41a h41b h52 hWG hBCG hR F K h hF hK⟩
