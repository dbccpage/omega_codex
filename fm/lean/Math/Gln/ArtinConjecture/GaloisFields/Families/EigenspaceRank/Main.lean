import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.ScalarLocus
set_option autoImplicit false

theorem ArtinGalois.Fam.simplePointSummandProperty_holds : ArtinGalois.Fam.SimplePointSummandProperty := by
  unfold ArtinGalois.Fam.SimplePointSummandProperty
  intro B D c H C _ R _ σ r K _ ρ y e Ep rD dD f g θ hE hD hS hspan hlow _ hθt L _ yt yb hc hlam
  exact ArtinGaloisProofs.GeneralisedEigenspaceDimension.main C σ r ρ y e Ep rD dD f g θ hE hD hS hspan hlow hθt L yt yb hc hlam
