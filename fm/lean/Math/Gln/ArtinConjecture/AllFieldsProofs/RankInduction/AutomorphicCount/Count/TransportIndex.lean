import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CongruenceIndex.PrimePowerIndex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem congruenceIndexIsPrimePower_holds : CongruenceIndexIsPrimePower := by
  intro k _ w N p _ hp m' hm'
  exact ArtinAllFieldsProofs.CongruenceLevelIndex.congruenceSubgroup_relIndex_eq_prime_pow hp (by omega) hm'

end ArtinAllFieldsProofs.EligibleFormCount.Count
