import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CountingFamily.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem familyH_holds : FamilyH := by
  exact ArtinAllFieldsProofs.CountingFamily.family_holds

end ArtinAllFieldsProofs.EligibleFormCount.Count
