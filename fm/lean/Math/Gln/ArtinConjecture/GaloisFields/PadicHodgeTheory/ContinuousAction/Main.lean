import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Strictness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ContinuousAction.ActionContinuity
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ContinuousAction.MultiplierContinuity
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Filter Topology

theorem ArtinGalois.PadicHodgeTateDualityStatements.contMultC_holds : ArtinGalois.PadicHodgeTateDualityStatements.ContMultC := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.ContMultC ArtinGalois.AnnulusStrictnessInputs.ContMult
  intro q _ hq7 R _ _ _ _ hX
  refine ⟨fun g h y => ArtinGaloisProofs.ContinuousActionOnCompletion.annulusBaseChangeAction_mul R g h y, fun g r => ArtinGaloisProofs.ContinuousActionOnCompletion.annulusBaseChangeAction_ιQ R g r,
    fun y k g₀ => ArtinGaloisProofs.ContinuousActionOnCompletion.act_cont hX y k g₀, fun th hth => ⟨fun g h => ?_, fun k g₀ => ?_⟩⟩
  · exact ArtinGaloisProofs.ContinuousActionOnCompletion.th_mul (by omega) (PolynomialVariableImage q R) hX th hth g h
  · exact ArtinGaloisProofs.ContinuousActionOnCompletion.th_cont (by omega) (PolynomialVariableImage q R) hX th hth k g₀
