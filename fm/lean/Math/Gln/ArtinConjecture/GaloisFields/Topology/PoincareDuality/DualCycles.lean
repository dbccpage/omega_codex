import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DualCycles
import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.StokesForDualCycles
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CyclePoincareDualitySplit.pDCycJ_holds : ArtinGalois.CyclePoincareDualitySplit.CyclePoincareDualOfPairing := by
  unfold ArtinGalois.CyclePoincareDualitySplit.CyclePoincareDualOfPairing
  intro hF hN hI hPS
  exact ArtinGaloisProofs.PoincareDualCycleSplit.cyclePoincareDuality_of_pairingInt_pairingStokes hF hN hI hPS
