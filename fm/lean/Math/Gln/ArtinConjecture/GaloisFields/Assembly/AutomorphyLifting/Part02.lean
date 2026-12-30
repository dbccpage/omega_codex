import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.Injectivity
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.Existence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.FiniteOrderElements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.AdjointCohomology
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstruction.CocycleExistence
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstruction.Vanishing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LimitLift
set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.liftingTheoremOfShaDuality_holds : ArtinGalois.AutomorphyLiftingGlobalData.LiftingTheoremOfShaDuality := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.LiftingTheoremOfShaDuality
  intro hInv hSha
  have hT : ArtinGalois.Newton.PTTame :=
    ArtinGalois.Newton.tamePoitouTateOfParts_holds (ArtinGalois.Newton.tameShaPartOfShaTwoDuality_holds hSha) (ArtinGalois.Newton.tameReciprocityPartOfInvariants_holds hInv)
  have hP : ArtinGalois.Lift.ProjFacts := ArtinGalois.Lift.projFacts_holds
  have h72 := ArtinGalois.DeformationLinkStatements.n_b72_holds hP hT (ArtinGalois.DeformationLinkStatements.n_b71_holds hP)
  have h73 := ArtinGalois.DeformationLinkStatements.n_b73_holds hP
    (ArtinGalois.DeformationLinkStatements.iterationStepImplication_holds hP h72 ArtinGalois.DeformationLinkStatements.obstructionCocycleExists_holds₂ ArtinGalois.DeformationLinkStatements.liftOfCoboundaryDefect_holds ArtinGalois.DeformationLinkStatements.liftsDifferByCocycle_holds₂ ArtinGalois.DeformationLinkStatements.locQ_holds)
  exact ⟨h73, ArtinGalois.DeformationLinkStatements.n_b74_holds hP h73⟩
