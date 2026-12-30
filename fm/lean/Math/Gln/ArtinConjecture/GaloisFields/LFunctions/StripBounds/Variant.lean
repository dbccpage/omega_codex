import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EulerProductTempered
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.Main
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.InducedOftenGood.boundednessOfTemperedMatch_holds : ArtinGalois.InducedOftenGood.BoundednessOfTemperedMatch := by
  unfold ArtinGalois.InducedOftenGood.BoundednessOfTemperedMatch
  intro hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 htemperedMember hRS hMatch
  exact ArtinGalois.InducedOftenGood.boundednessOfTempered_holds hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 htemperedMember hRS (hMatch htemperedMember)
