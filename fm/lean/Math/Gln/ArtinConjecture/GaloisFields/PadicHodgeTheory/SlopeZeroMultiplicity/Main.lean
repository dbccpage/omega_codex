import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.CountBound
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part02
set_option autoImplicit false
theorem ArtinGalois.AutomorphyLiftingGlobalData.j_cnt_holds : ArtinGalois.AutomorphyLiftingGlobalData.J_cnt := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.J_cnt ArtinGalois.AutomorphyLiftingGlobalData.SlCount
  intro hUnr hFS p _ n H W hc hT s hs
  exact ArtinGaloisProofs.SlopeZeroCount.count_le hUnr hFS H W hc hT s hs
