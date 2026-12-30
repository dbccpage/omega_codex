import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentStabilizer.InversionInvariance
set_option autoImplicit false
open NumberField MeasureTheory

theorem ArtinGalois.AutomorphicHeckeAnalysis.OBd.stabUni_holds : ArtinGalois.AutomorphicHeckeAnalysis.OBd.StabUni := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.OBd.StabUni
  intro k _ _ g N s₀ hcs H _ _ ν hH hν
  exact ArtinGaloisProofs.StabiliserUnipotent.stab_inv hcs g s₀.out.1.1 H ν hH hν
