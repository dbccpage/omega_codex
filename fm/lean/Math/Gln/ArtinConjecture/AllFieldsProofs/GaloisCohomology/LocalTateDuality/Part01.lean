import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
set_option autoImplicit false

theorem ArtinGalois.PadicHodgeTateDualityStatements.tateWeightUniqueAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.TateWeightUniqueAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.TateWeightUniqueAllPrimes
  intro q hq
  unfold ArtinGalois.TateSenFontaineInputs.TateWeightUnique
  intro H l ho hl s
  exact ⟨_, ArtinSoluble.P.IsHom.hasWt hl ho s, fun b hb => ArtinSoluble.P.HasWt.unique hb (ArtinSoluble.P.IsHom.hasWt hl ho s)⟩
