import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.EqualRatios
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.shintaniCasselmanShalikaFormula_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.ShintaniCasselmanShalikaFormula := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.ShintaniCasselmanShalikaFormula
  intro k _ _ w D N hN ψ t hT e W h0 hS
  exact ArtinGaloisProofs.ShintaniRecursion.main D hN hT h0 hS
