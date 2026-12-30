import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMasses.NewtonSums
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part30
set_option autoImplicit false
open NumberField

theorem ArtinGalois.AutomorphicHeckeAnalysis.Or.massUniqueness_holds : ArtinGalois.AutomorphicHeckeAnalysis.Or.MassUniqueness := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Or.MassUniqueness ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.MassUniq
  intro hH k _ _ k' L K _ _ hS T gc hk n Tw _ hN i m m' h
  exact ArtinGaloisProofs.SpectralMassNewtonSums.masses_unique hH.2.2.2.2.2.2.2.2.1 hk T Tw n gc hN i m m' h
