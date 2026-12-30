import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.NewtonSums
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.ResiduePositivity
set_option autoImplicit false
open NumberField

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.xRes_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.ResidueIdentityAndPositivity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.ResidueIdentityAndPositivity
  intro _ hL1
  refine ⟨ArtinGaloisProofs.SpectralMassNewtonSums.resId hL1, ArtinGaloisProofs.SpectralMassNewtonSums.resPos, ?_⟩
  intro hH k _ _ k' L K _ _ hS T gc hk n Tw _ hN i m m' h
  exact ArtinGaloisProofs.SpectralMassNewtonSums.masses_unique hH.2.2.2.2.2.2.2.2.1 hk T Tw n gc hN i m m' h
