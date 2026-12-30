import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.SpanFromDistinctCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.DistinctCharacters
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data

theorem ArtinGalois.AutomorphyLiftingGlobalData.c_pre1_holds : ArtinGalois.AutomorphyLiftingGlobalData.AxisLargeFieldPreliminaryStep := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.AxisLargeFieldPreliminaryStep
  intro hC hD hP B41 PF Fm Sd p _ d1 d2 d3 d4 d5 d6 d7 d8 d9
  have h9c : d9.Claims := ((hC.2.2.2.2 p d1 d2 d3 d4 d5 d6 d7 d8).2.2.2.2.2 d9).1
  exact ArtinGaloisProofs.B3pre1.lifts_of d9 hC hD hP B41 PF Fm
    (ArtinGaloisProofs.B3pre1.seedSpan_of d9 Sd h9c (ArtinGaloisProofs.B3pre1.seedDist d9 hC))
