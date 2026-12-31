import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.FaceIntegrals
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ComparisonHomotopy
set_option autoImplicit false

theorem ArtinGalois.GaussianPrismHomotopy.gaussCobN_holds : ArtinGalois.GaussianPrismHomotopy.GaussCobN := by
  unfold ArtinGalois.GaussianPrismHomotopy.GaussCobN ArtinGalois.GaussianPrismHomotopy.GaussCob
  intro h1 h2 J _ _ _ α hα
  exact ⟨fun H hH => ArtinGaloisProofs.GaussianCocycleRelation.part1 h1 h2 hα H hH, fun g o H hH => ArtinGaloisProofs.GaussianCocycleRelation.part2 h1 h2 hα o H hH⟩
