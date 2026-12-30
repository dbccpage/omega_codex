import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.LocalEquality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinLocalFactors
set_option autoImplicit false

theorem ArtinGalois.LocalConstantReductions.strongArtinReduction_holds : ArtinGalois.LocalConstantReductions.StrongArtinReduction := by
  intro loc M B O MF FG FS hb21 h22 hc
  have ha : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds M.llc
  have hb : ArtinGalois.EL.WDb := ArtinGalois.EL.weilRepSecondReduction_holds M.llc ha
  have hR : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds M.llc
  obtain ⟨art, sum, lz⟩ := ArtinGalois.WeilDeligneLocalFacts.nLoc3_holds M.llc ha
  exact ArtinGaloisProofs.WeilDeligneLocalComparison.strongArtinOfHypothesis_of_local_facts loc M B O MF FG FS hb21 h22 hc ha hb hR art sum lz
